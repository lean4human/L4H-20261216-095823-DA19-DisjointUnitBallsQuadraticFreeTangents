import Target
import General
import FiniteLines
import Parallel

private theorem finiteFree61 {n : ℕ} {c : Fin n → Point61} (hg : general61 c) :
    (free61 c).Finite := by
  let F := fun I : {s : Finset (Fin n) // s.card = 4} =>
    {L | line61 L ∧ ∀ i ∈ I.val, tangent61 (c i) L}
  have hF : (⋃ I, F I).Finite := Set.finite_iUnion fun I => hg.2.1 I.val I.property
  apply hF.subset
  rintro L ⟨hl, I, hI, ht, _⟩
  exact Set.mem_iUnion.mpr ⟨⟨I, hI⟩, hl, ht⟩

private theorem separateBalls61 (n : ℕ) (e : ℝ) :
    Pairwise (fun i j : Fin n => Disjoint (ball61 (C e i.val)) (ball61 (C e j.val))) := by
  have bound {p : Point61} {i : ℕ} (hp : p ∈ ball61 (C e i)) :
      -1 ≤ p.1 - 3 * i ∧ p.1 - 3 * i ≤ 1 := by
    apply abs_le.mp
    apply (sq_le_one_iff_abs_le_one _).mp
    simp only [ball61, Set.mem_ofPred_eq, C] at hp
    linarith [sq_nonneg (p.2.1 - e * (3 * i)^2), sq_nonneg (p.2.2 - 0)]
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hi hj
  obtain ⟨hi₁, hi₂⟩ := bound hi
  obtain ⟨hj₁, hj₂⟩ := bound hj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    linarith
  · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
    linarith

private theorem freeOfFour61 {n a b : ℕ} {e : ℝ} {L : Set Point61}
    (hab : a + 1 < b) (hbn : b + 1 < n) (hL : line61 L)
    (ht : ∀ i : ℕ, i ∈ ({a, a + 1, b, b + 1} : Finset ℕ) → tangent61 (C e i) L)
    (hd : ∀ i : ℕ, i ∉ ({a, a + 1, b, b + 1} : Finset ℕ) → Disjoint L (ball61 (C e i))) :
    L ∈ free61 (fun i : Fin n => C e i.val) := by
  let S : Finset ℕ := {a, a + 1, b, b + 1}
  have hs : ∀ i ∈ S, i < n := by
    intro i hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    omega
  refine ⟨hL, S.attachFin hs, ?_, ?_, ?_⟩
  · rw [Finset.card_attachFin]
    unfold S
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
  · exact fun i hi => ht i.val ((Finset.mem_attachFin hs).mp hi)
  · exact fun i hi => hd i.val (mt (Finset.mem_attachFin hs).mpr hi)

private theorem indexBounds61 {a b : ℕ} {L : Set Point61} {e : ℝ}
    (hab : a + 1 < b)
    (hd : ∀ i : ℕ, i ∉ ({a, a + 1, b, b + 1} : Finset ℕ) → Disjoint L (ball61 (C e i)))
    {i : ℕ} (ht : tangent61 (C e i) L) : a ≤ i ∧ i ≤ b + 1 := by
  obtain ⟨p, ⟨hp, hq⟩, _⟩ := ht
  have hi : i ∈ ({a, a + 1, b, b + 1} : Finset ℕ) := by
    by_contra hn
    exact Set.disjoint_left.mp (hd i hn) hp hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  omega

theorem count61
    (general : ∀ (n : ℕ) (e : ℝ), 0 < e →
      general61 (fun i : Fin n => C e i.val))
    (parallel61 : ∀ {n a b : ℕ} {e : ℝ},
      0 < n → e = 1 / (9 * (n : ℝ)^2) →
      a + 1 < b → b + 1 < n →
      ∃ L, line61 L ∧
        (∀ i : ℕ, i ∈ ({a, a + 1, b, b + 1} : Finset ℕ) →
          tangent61 (C e i) L) ∧
        (∀ i : ℕ, i ∉ ({a, a + 1, b, b + 1} : Finset ℕ) →
          Disjoint L (ball61 (C e i)))) :
    wishpool_target_prop := by
  classical
  refine ⟨1 / 64, by norm_num, 8, ?_⟩
  intro n hn
  have hn₀ : 0 < n := by omega
  let e : ℝ := 1 / (9 * (n : ℝ)^2)
  let c := fun i : Fin n => C e i.val
  have hg : general61 c := general n e (by unfold e; positivity)
  refine ⟨c, hg, separateBalls61 n e, ?_⟩
  let d := n / 4
  let a := fun x : Fin d × Fin d => x.1.val
  let b := fun x : Fin d × Fin d => 2 * d + x.2.val
  have hab (x) : a x + 1 < b x := by unfold a b; omega
  have hbn (x) : b x + 1 < n := by unfold b; omega
  choose L hL ht hd using fun x => parallel61 (e := e) hn₀ rfl (hab x) (hbn x)
  -- A line determines the least and greatest indices of the balls it touches.
  have extremes (x y) (h : L x = L y) : a y ≤ a x ∧ b x ≤ b y := by
    have hmin := ht x (a x) (by simp)
    have hmax := ht x (b x + 1) (by simp)
    rw [h] at hmin hmax
    exact ⟨(indexBounds61 (hab y) (hd y) hmin).1,
      Nat.le_of_succ_le_succ (indexBounds61 (hab y) (hd y) hmax).2⟩
  have hinj : Function.Injective L := by
    intro x y h
    obtain ⟨h₁, h₂⟩ := extremes x y h
    obtain ⟨h₃, h₄⟩ := extremes y x h.symm
    exact Prod.ext (Fin.ext (le_antisymm h₃ h₁))
      (Fin.ext (Nat.add_left_cancel (le_antisymm h₂ h₄)))
  have hr : Set.range L ⊆ free61 c := by
    rintro _ ⟨x, rfl⟩
    exact freeOfFour61 (hab x) (hbn x) (hL x) (ht x) (hd x)
  have hcount : d ^ 2 ≤ (free61 c).ncard := by
    have h := Set.ncard_le_ncard hr (finiteFree61 hg)
    rw [Set.ncard_range_of_injective hinj] at h
    simpa [Nat.card_eq_fintype_card, pow_two] using h
  have hdn : n ≤ 8 * d := by omega
  have hreal : (n : ℝ) ≤ 8 * d := by exact_mod_cast hdn
  calc
    _ ≤ (d : ℝ)^2 := by
      nlinarith [sq_le_sq₀ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
        (show (0 : ℝ) ≤ 8 * d by positivity) |>.mpr hreal]
    _ ≤ _ := by exact_mod_cast hcount

theorem wishpool_solution : wishpool_target_prop :=
  count61 (general61_of_finite Tangent.finite_four) parallel61
