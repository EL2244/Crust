import Mathlib
/-! The recursion over levels (Lemma 5), and the algebra of opening and binding a column (Lemma 8). -/
open Finset
namespace ExtractionCounting

/-- The recursion of Lemma 5, unrolled. The index n counts levels from the top down: u is the cost O of the calls
of Get, q the number of queries at a level, σ the number of needed slots, w the columns of a slot, a the cost of
a node's own races. -/
theorem unroll (u Φ σ w q a : ℕ → ℝ) (hσ : ∀ n, 0 ≤ σ n) (hw : ∀ n, 0 ≤ w n) (hq : ∀ n, 0 ≤ q n)
    (u0 : u 0 = 0) (hu : ∀ n, u (n+1) ≤ σ n * u n + σ n * w n * u n + q n * a n)
    (hΦ : ∀ n, Φ (n+1) = max (σ n * (w n + 1) * Φ n) (a n)) (n : ℕ) :
    u n ≤ (∑ i ∈ range n, q i) * Φ n := by
  induction n with
  | zero => simp [u0]
  | succ n ih =>
    have hs : 0 ≤ ∑ i ∈ range n, q i := sum_nonneg (fun i _ => hq i)
    have a1 : σ n * (w n + 1) * Φ n ≤ Φ (n+1) := by rw [hΦ]; exact le_max_left _ _
    have a2 : a n ≤ Φ (n+1) := by rw [hΦ]; exact le_max_right _ _
    have b1 := mul_le_mul_of_nonneg_left ih (mul_nonneg (hσ n) (by linarith [hw n] : 0 ≤ w n + 1))
    have b2 := mul_le_mul_of_nonneg_left a1 hs
    have b3 := mul_le_mul_of_nonneg_left a2 (hq n)
    rw [sum_range_succ]; linarith [hu n]

section Alg
variable {R V Y ι : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup Y] [Module R Y]
  [Fintype ι]
/-- Open, relaxed form; A is any linear map (commitment, evaluation, or both). -/
theorem open_rel (A : V →ₗ[R] Y) (U : ι → Y) (c c' : ι → R) (j : ι) (z z' : V)
    (hc : ∀ i, i ≠ j → c i = c' i) (hz : A z = ∑ i, c i • U i) (hz' : A z' = ∑ i, c' i • U i) :
    A (z - z') = (c j - c' j) • U j := by
  rw [map_sub, hz, hz', ← sum_sub_distrib, sum_eq_single j]
  · rw [sub_smul]
  · intro i _ hi; rw [hc i hi, sub_self]
  · simp
theorem open_view (A : V →ₗ[R] Y) (U : Y) (cb d : R) (zb : V) (hd : d * cb = 1)
    (h : A zb = cb • U) : A (d • zb) = U := by
  rw [map_smul, h, smul_smul, hd, one_smul]
/-- Bind: different views give a nonzero kernel vector. -/
theorem bind (A : V →ₗ[R] Y) (U : Y) (c1 d1 c2 d2 : R) (z1 z2 : V) (h1 : d1 * c1 = 1) (h2 : d2 * c2 = 1)
    (a1 : A z1 = c1 • U) (a2 : A z2 = c2 • U) (hne : d1 • z1 ≠ d2 • z2) :
    A (c2 • z1 - c1 • z2) = 0 ∧ c2 • z1 - c1 • z2 ≠ 0 := by
  constructor
  · rw [map_sub, map_smul, map_smul, a1, a2, smul_smul, smul_smul, mul_comm, sub_self]
  · intro h; apply hne
    have e : c2 • z1 = c1 • z2 := sub_eq_zero.mp h
    have e2 := congrArg (fun v => (d1 * d2) • v) e
    simp only [smul_smul] at e2
    have p1 : d1 * d2 * c2 = d1 := by rw [mul_assoc, h2, mul_one]
    have p2 : d1 * d2 * c1 = d2 := by rw [mul_comm d1 d2, mul_assoc, h1, mul_one]
    rwa [p1, p2] at e2
end Alg
#print axioms unroll
#print axioms open_rel
#print axioms open_view
#print axioms bind
end ExtractionCounting
