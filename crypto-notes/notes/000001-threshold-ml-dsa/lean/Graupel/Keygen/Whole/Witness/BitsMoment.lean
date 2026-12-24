import Graupel.Proof.NoiseTailHeavy
import Common.Tools.Mean
/-! # Key generation: the second moment of a quadratic form in sparse ternary values -/
noncomputable section
namespace Graupel.Keygen.Whole.BitRate
open Finset Function Common
open Graupel.Proof.Noise.Tail (mean_sparse)
variable {Ω ι : Type} [DecidableEq ι] {p : PMF Ω} {X : Ω → ι → ℤ} {set : ι → ℤ → Ω → Ω}

/-- Each value can be drawn anew. It is symmetric, and its second and fourth moments are 1/16. -/
theorem mean_quadratic (put : ∀ i z ω, X (set i z ω) = update (X ω) i z)
    (redraw : ∀ i g, mean p g = mean sparseTernary fun z => mean p fun ω => g (set i z ω))
    {T : ι → ι → ℝ} (symm : ∀ k l, T k l = T l k) (S : Finset ι) (c : ℝ) (a : ι → ℝ) :
    mean p (fun ω => .ofReal ((c + ∑ k ∈ S, a k * X ω k + ∑ k ∈ S, ∑ l ∈ S, T k l * (X ω k * X ω l)) ^ 2)) =
      .ofReal ((c + (∑ k ∈ S, T k k) / 16) ^ 2 + (∑ k ∈ S, a k ^ 2) / 16 + (∑ k ∈ S, ∑ l ∈ S, T k l ^ 2) / 128 +
        13 / 256 * ∑ k ∈ S, T k k ^ 2) := by
  induction S using Finset.induction_on generalizing c a with
  | empty => simp
  | insert i S hi ih =>
    have step (z : ℤ) (ω : Ω) : c + ∑ k ∈ insert i S, a k * X (set i z ω) k +
        ∑ k ∈ insert i S, ∑ l ∈ insert i S, T k l * (X (set i z ω) k * X (set i z ω) l) = c + a i * z + T i i * z ^ 2 +
        ∑ k ∈ S, (a k + 2 * z * T i k) * X ω k + ∑ k ∈ S, ∑ l ∈ S, T k l * (X ω k * X ω l) := by
      have e (k) (hk : k ∈ S) : update (X ω) i z k = X ω k := update_of_ne (ne_of_mem_of_not_mem hk hi) ..
      have line (f : ι → ℤ → ℝ) : ∑ k ∈ S, f k (update (X ω) i z k) = ∑ k ∈ S, f k (X ω k) :=
        sum_congr rfl fun k hk => by rw [e k hk]
      have two : ∑ k ∈ S, (a k + 2 * z * T i k) * X ω k =
          ∑ k ∈ S, a k * X ω k + ∑ k ∈ S, T i k * (z * X ω k) + ∑ k ∈ S, T k i * (X ω k * z) := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by rw [symm k i]; ring
      simp only [put, sum_insert hi, update_self, sum_add_distrib, two]
      rw [line fun k x => a k * x, line fun k x => T i k * (z * x), line fun k x => T k i * (x * z),
        line fun k x => ∑ l ∈ S, T k l * (x * update (X ω) i z l), sum_congr rfl fun k _ => line fun l x => T k l * (X ω k * x)]
      ring
    have side (z : ℝ) : ∑ k ∈ S, (a k + 2 * z * T i k) ^ 2 =
        ∑ k ∈ S, a k ^ 2 + 4 * z * ∑ k ∈ S, a k * T i k + 4 * z ^ 2 * ∑ k ∈ S, T i k ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [redraw i]
    simp only [step, ih]
    rw [mean_sparse (f := fun z => (c + a i * z + T i i * z ^ 2 + (∑ k ∈ S, T k k) / 16) ^ 2 +
      (∑ k ∈ S, (a k + 2 * z * T i k) ^ 2) / 16 + (∑ k ∈ S, ∑ l ∈ S, T k l ^ 2) / 128 + 13 / 256 * ∑ k ∈ S, T k k ^ 2)
      fun z => by positivity]
    simp only [side, sum_insert hi, sum_add_distrib, symm _ i]
    congr 1
    push_cast
    ring
end Graupel.Keygen.Whole.BitRate
