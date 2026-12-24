import LowerBounds.Copies.Proof.Prob
import LowerBounds.Leak.Proof.Standard
import LowerBounds.Leak.Witness.Fair
/-! # The nonce pieces of the witnesses

The witnesses draw each hidden nonce piece from one distribution with a bound on its size and on the mean square of each
coefficient, as the class `Capped.Short` asks. Discrete Gaussian pieces of the width in the example at 17 of 25 meet both
bounds once they are cut. A bound of 6,000 on the size would leave out pieces of this mean square. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common LowerBounds.Leak Finset
open scoped ENNReal NNReal

/-- Pieces drawn from `d` have size at most `B`, and each coefficient has mean square at most `v`. -/
structure Draws (d : PMF (Vec 6 ℤ)) (v : ℝ≥0) (B : ℕ) : Prop where
  size : ∀ y ∈ d.support, size y ≤ B
  square : ∀ k, mean d (fun y => .ofReal ((y k : ℝ) ^ 2)) ≤ v

namespace Draws
variable {d : PMF (Vec 6 ℤ)} {v : ℝ≥0} {B : ℕ} (h : Draws d v B) {St : Type}
include h

theorem drawn (st : St) (k) :
    mean (d.map fun y => (st, (), some y)) (fun r => r.2.2.elim 0 fun y => .ofReal ((y k : ℝ) ^ 2)) ≤
      v * (d.map fun y => (st, (), some y)).toOuterMeasure {r | r.2.2.isSome} := by
  rw [prob_eq, Copies.mean_map, Copies.mean_map]
  simpa [ind, Copies.mean_const] using h.square k

theorem weighed {w u : ℝ≥0} (hw : w * v ≤ u) (st : St) (k) (a : ℝ≥0) :
    mean (d.map fun y => (st, (), some y))
        (fun r => if w = a then r.2.2.elim 0 fun y => .ofReal (a * (y k : ℝ) ^ 2) else 0) ≤
      u * (d.map fun y => (st, (), some y)).toOuterMeasure {r | w = a ∧ r.2.2.isSome} := by
  rw [prob_eq, Copies.mean_map, Copies.mean_map]
  by_cases ha : w = a
  · subst ha
    simp only [if_true, Option.elim, ENNReal.ofReal_mul w.coe_nonneg, ENNReal.ofReal_coe_nnreal, Copies.mean_mul, ind,
      Set.mem_ofPred_eq, Option.isSome_some, and_self, Copies.mean_const, mul_one]
    exact (mul_le_mul_right (h.square k) _).trans (by exact_mod_cast hw)
  · simp [ha, Copies.mean_const]
end Draws

/-- Discrete Gaussian pieces of width `σ`, with each coefficient cut to `[-B, B]`. -/
def cut (σ : ℝ) (B : ℕ) : PMF (Vec 6 ℤ) := (each _ fun _ => gauss σ).map fun y i => max (-B) (min B (y i))

theorem cut_pieces {σ : ℝ} {v : ℝ≥0} (B : ℕ) (h0 : 0 < σ) (hv : σ ^ 2 ≤ v) : Draws (cut σ B) v B := by
  refine ⟨fun y hy => ?_, fun k => ?_⟩
  · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact Finset.sup_le fun i _ => by beta_reduce; omega
  · rw [cut, Copies.mean_map]
    refine (Copies.mean_mono (g' := fun x => .ofReal ((x k : ℝ) ^ 2)) fun x _ => ENNReal.ofReal_le_ofReal ?_).trans ?_
    · have : |max (-(B : ℤ)) (min B (x k))| ≤ |x k| := by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; omega
      exact_mod_cast sq_le_sq.2 this
    · rw [Gauss.mean_each_coord (fun _ => gauss σ) k fun x => ENNReal.ofReal ((x : ℝ) ^ 2), ← ENNReal.ofReal_coe_nnreal]
      exact (gauss_meanSq h0).trans (ENNReal.ofReal_le_ofReal hv)

/-- **Witness.** Discrete Gaussian pieces of width 5,943, cut at 48,000, meet the premise on pieces at 17 of 25, and so do
pieces of twice this width, cut at 96,000, at four times the mean square. -/
theorem gaussian_pieces : Draws (cut 5943 48000) (6000 ^ 2) 48000 ∧ Draws (cut 11886 96000) (12000 ^ 2) 96000 :=
  ⟨cut_pieces _ (by norm_num) (by norm_num), cut_pieces _ (by norm_num) (by norm_num)⟩

/-- **Control.** Pieces uniform on `[-10391, 10391]` meet the premise at its full mean square: not at `5999²`, and not with
the size 6,000. -/
theorem box_pieces : Draws (boxInt 6 (-10391) 20782) (6000 ^ 2) 48000 ∧ ¬ Draws (boxInt 6 (-10391) 20782) (5999 ^ 2) 48000 ∧
    ¬ ∀ y ∈ (boxInt 6 (-10391) 20782).support, size y ≤ 6000 := by
  have h := boxInt_meanSq 6 (-10391) 20782
  refine ⟨⟨fun y hy => size_boxInt (by norm_num) (by norm_num) hy, fun k => (h k).le.trans ?_⟩, fun x => ?_, fun x => ?_⟩
  · rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  · have := (h 0).ge.trans (x.square 0)
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)] at this
    norm_num at this
  · have h1 := x (fun _ => -10391) ((PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => 0, by simp [unif], by funext i; simp⟩)
    exact absurd ((le_sup (f := fun _ => (-10391 : ℤ).natAbs) (mem_univ (0 : Fin (6 * 256)))).trans h1) (by norm_num)
end LowerBounds.Copies
