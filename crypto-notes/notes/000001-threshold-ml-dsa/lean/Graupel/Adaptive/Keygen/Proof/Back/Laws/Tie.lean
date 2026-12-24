import Graupel.Adaptive.Keygen.Proof.Back.Laws.Turn
import Graupel.Adaptive.Keygen.Proof.Back.Plan
import Graupel.Keygen.Whole.Proof.Laws.Tie
/-! # The way back: the rounding of Γ and its move are merged, and the tie follows them -/
noncomputable section
namespace Graupel.Keygen.Whole.Turn
open Classical Finset Function Common Common.Lattice Matrix Tie
open Graupel.Adaptive.Keygen.Back (loose)
open scoped ENNReal

theorem scale {α : Type} (p : PMF α) {f g : α → ℝ≥0∞} {k : ℝ≥0∞} (h : ∀ a, f a ≤ k * g a) : mean p f ≤ k * mean p g := by
  rw [← mean_mul]; exact mean_mono p fun a _ => h a
theorem merge {B : Matrix (Fin 512) (Fin 128) ℝ}
    (hB : Lattice.Below (precision (fun _ => gammaWidth) (fun _ => tieWidth) B) fun _ => 3.82) (c d : Fin 128 → ℝ)
    (G : Gamma → (Fin 512 → ℤ) → ℝ≥0∞) :
    mean (hinted (fun _ => gammaWidth) (fun _ => tieWidth) B (B *ᵥ d)) (fun t =>
      mean (rest (precision (fun _ => gammaWidth) (fun _ => tieWidth) B) (fun _ => 2) 0) fun t' =>
      mean (each 128 fun k => gauss 2 (c k + (d k + t.2 k - round (d k + t.2 k)))) fun Γ =>
        G (Γ + fun k => round (d k + t.2 k) + t' k) t.1) ≤ .ofReal (Real.exp (2 ^ (-70 : ℝ))) *
    mean (indep fun k => gauss gammaWidth (c k + d k)) fun Γ =>
      mean (indep fun r => gauss tieWidth ((B *ᵥ fun k => Γ k - c k) r)) (G Γ) := by
  have σ1 (_ : Fin 128) : 1 ≤ gammaWidth := le_trans (by norm_num) le_gammaWidth
  have first := (hints (fun k => c k + d k) (B *ᵥ d) σ1 (fun _ => le_trans (by norm_num) le_tieWidth) (fun _ => by norm_num)
    hB).mean_le fun y => G y.1 y.2
  have e (z : Gamma) (r) : (B *ᵥ fun k => z k - (c k + d k)) r + (B *ᵥ d) r = (B *ᵥ fun k => z k - c k) r := by
    rw [← Pi.add_apply, ← mulVec_add]
    exact congrFun (congrArg _ (funext fun k => by rw [Pi.add_apply]; ring)) r
  simp only [mean_bind', mean_pure', e] at first
  refine le_trans ?_ (mul_le_mul_left losses _)
  rw [mul_comm (ENNReal.ofReal _) (ENNReal.ofReal _), mul_assoc]
  refine le_trans (scale _ fun t => ?_) (mul_le_mul_right first _)
  have second := (splits (fun _ => 2) (fun _ => 1.7) (fun _ => 3) ((fun k => c k + d k) + t.2) 0
    ⟨Hint.pd σ1, hB, fun _ => by norm_num⟩ fun _ => by norm_num).mean_le fun z => G z t.1
  simp only [add_zero, conv, mean_bind', mean_pure'] at second
  refine le_of_eq_of_le ?_ second
  have whole (k) : ((fun k => c k + d k) + t.2) k = c k + (d k + t.2 k - round (d k + t.2 k)) + round (d k + t.2 k) := by
    rw [Pi.add_apply]; ring
  simp only [whole]
  rw [Tie.shift (fun _ => two_ne_zero), mean_map, mean_comm, indep_each]
  simp only [add_assoc]
  rfl
section
variable {A B E T N Z W H R : Type}
theorem order'' (pR : PMF R) (pT : PMF T) (pB : PMF B) (pZ : PMF Z) (pN : PMF N) (pA : T → PMF A) (pW : PMF W) (pE : PMF E)
    (pH : PMF H) (f : R → T → B → Z → N → A → W → E → H → ℝ≥0∞) :
    mean pR (fun r => mean pT fun t => mean pB fun b => mean pZ fun z => mean pN fun n => mean (pA t) fun a => mean pW fun w =>
      mean pE fun e => mean pH fun h => f r t b z n a w e h) =
    mean pT fun t => mean pB fun b => mean (pA t) fun a => mean pZ fun z => mean pN fun n => mean pR fun r =>
      mean pH fun h => mean pW fun w => mean pE fun e => f r t b z n a w e h := by
  simpa only [if_true] using order' pR pT pB pZ pN pA pW pE pH (fun _ _ => True) f
end
theorem onTie (P : Public) (x : Place → ℤ) (φ : Tuple → ℝ≥0∞) (hN : Narrow P.bits) :
    mean (loose P x) (fun I => φ I.tuple) ≤ .ofReal (Real.exp (2 ^ (-70 : ℝ))) * mean (staged P x true) φ := by
  have sums := Tie.shift (fun _ : Digit => sums_ne) (fun _ => 0) (sumAt P)
  simp only [zero_add] at sums
  simp only [staged, roundedAt, maskedThird, loose, prepare, mean_bind', mean_pure', mean_bind, mean_map, ↓reduceIte,
    Ideal.tuple, gaussVec, Pi.zero_apply, sums]
  refine scale _ fun o => scale _ fun coin => ?_
  rw [order]
  refine scale _ fun y => scale _ fun m => scale _ fun e => ?_
  rw [order'']
  refine le_of_eq_of_le ?_ (merge (Tie.below hN.2) (bar x) (offset o coin) _)
  simp only [errors, Pi.add_apply, add_assoc (y.1 _)]
  rfl
end Graupel.Keygen.Whole.Turn
