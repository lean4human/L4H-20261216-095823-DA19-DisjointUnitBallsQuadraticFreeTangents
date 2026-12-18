import Mathlib
import Target

noncomputable def C (e : ℝ) (i : ℕ) : Point61 :=
  (3 * i, e * (3 * i)^2, 0)
