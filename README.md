# Quadratically many free tangents to disjoint unit balls

## Original statement

For some $b>0$ and all sufficiently large $n$, there are $n$ pairwise disjoint closed unit balls in general position with at least $bn^2$ free tangents.

## Source or original work

Joseph O’Rourke wrote this TOPP entry. The TOPP entry states a disjoint variant in parentheses without a detailed construction. This is the claim to verify under the same general position hypotheses.

## Definitions and assumptions

A free tangent is an unoriented affine line in real three-space meeting four distinct closed unit balls in one point each and missing all remaining balls. General position means only finitely many common tangent lines for each four balls and no common tangent for any five.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Lines Tangent to Four Unit Balls

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000061

File SHA-256: e86ea495b99d5d6595d41a8bee25a9b41c07e96c3e6174ebcb6a7eb18b489e58

Problem 61, Partial and Related Results, disjoint quadratic lower bound

In~\cite{aaks-laub3-05} it is established that
the number is $O(n^{3 + \epsilon})$ for any $\epsilon > 0$.
The best lower bound is $\Omega(n^2)$, which can be achieved,
for example, as follows.

Place $n/4$ balls separated along a horizontal line $L_1$,
and another $n/4$ along a parallel line $L_2$ below,
with each of the lower balls directly
below an upper ball with their centers $1$ unit apart.
Thus each pair of balls overlap, their surfaces intersecting
in a circle.
Arrange a second set of $n/4$ pairs of intersecting balls
along lines $L_3$ and $L_4$, far from $L_1/L_2$
and with all four lines parallel, and such
that all circles of sphere intersections are coplanar.
Now it is easy to see that a line tangent to two circles of
intersection, one from the $L_1/L_2$ group, one from the
$L_3/L_4$ group, is tangent to four balls.
And there are $\Omega(n^2)$ such lines.
(The same bound can be achieved with disjoint balls with a similar
arrangement, but the analysis is slight more complex.)
