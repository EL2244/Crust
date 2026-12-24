-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.ShapeLin`.
import MoulinHelped.Adaptive.Static.Proof.AlgSpread
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgLin
import MoulinHelped.Adaptive.Static.Proof.Simulation.ShapeDigest
open Common Shared.Gauss Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}

variable {L L' : OutputShares → MoulinMajority.Vals}
theorem Lin.symbols (f e : ℕ) (h : Lin L) : Lin fun o => codeword f (L o) e := h.comp (symbolsL f e)
theorem lin_rowsOn (W : Weights) (h : Lin L) : Lin fun o => rowsOn W (L o) :=
  Lin.cut (21, 21) (L := fun o l => ∑ k, (((W (.ofNat 21 l) k).val : ℤ) - 128) • L o k + L o (1280 + l))
    ⟨fun x y => funext fun l => by simp only [h.1, Pi.add_apply, smul_add, sum_add_distrib]; abel,
      fun c x => funext fun l => by simp only [h.2, Pi.smul_apply, smul_add, smul_sum, smul_comm c]⟩
theorem lin_keyMore (W : Weights) : Lin (keyMore W) := .cat _ (.name _) (lin_rowsOn W lin_moved)
theorem lin_tzPoints (A : Mat) : Lin (publicVectorShares A) := .ofP fun k => .nth (fun _ =>
  ((Half.sum _ fun _ => .ringMul _ (fun _ => .fst _ _) _ _).add (.fst _ _)).add (.mul _ (.fst _ _))) k
theorem lin_signW (A : Mat) (ts : List ℕ) : Lin (signW A ts) :=
  .ofQ fun k => .byTry _ _ (fun _ k => .nth (half_imageOf A fun _ => .snd _ _) k) k
theorem lin_gvPoints (t : Task G) (d : ℕ → Fp) (c : ℕ → Option Chal) (live : List ℕ) : Lin (gvPoints t d c live) :=
  .ofP fun k => .byTry _ _ (fun _ _ => half_gvPoint ..) k
theorem lin_accPoints (t : Task G) (live : List ℕ) (gv : ℕ → Option Fp) : Lin (accPoints t live gv) :=
  .ofP fun k => .byTry _ _ (fun _ _ => .sum _ fun _ => .fst _ _) k
theorem half_signZ (c : ℕ → Option Chal) (τ : ℕ) (k : Fin (5 * 256)) : Half Prod.snd fun o => signZ c o τ k :=
  (Half.snd _ _).add (.ringMul _ (fun _ => .snd _ _) _ _)
end MoulinHelped.Adaptive
