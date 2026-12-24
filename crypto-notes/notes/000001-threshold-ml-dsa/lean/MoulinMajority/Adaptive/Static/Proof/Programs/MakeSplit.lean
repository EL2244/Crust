-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.MakeSplit`.
import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Signer.Whole.FrameMean
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Common
open scoped ENNReal

def restrictP (n : ℕ) (hn : n ≤ 1301) : (Fin 1301 → Fp) →+ (Fin n → Fp) where
  toFun u i := u (Fin.castLE hn i)
  map_zero' := rfl
  map_add' _ _ := rfl
theorem mb_split (g : (ℕ → Twin) → ℝ≥0∞) :
    avg (unif (Fin 1301 → Twin)) (fun u => g (cut (21, 1301) (nth u))) =
      avg (unif (Fin 21 → Fp)) fun u₁ => avg (unif (Fin 1301 → Fq)) fun u₂ => g fun k => (nth u₁ k, nth u₂ k) := by
  rw [← Up.mean_unif_equiv (Equiv.arrowProdEquivProdArrow (Fin 1301) (fun _ => Fp) (fun _ => Fq)).symm, Up.mean_unif_prod]
  rw [← Up.mean_unif_onto (restrictP 21 (by norm_num)) (fun v => ⟨fun i => if h : i.val < 21 then v ⟨i.val, h⟩ else 0,
    funext fun i => by simp [restrictP]⟩)]
  refine congrArg _ (funext fun u₁ => congrArg _ (funext fun u₂ => congrArg g (funext fun k => ?_)))
  simp only [cut, nth, restrictP, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Equiv.arrowProdEquivProdArrow]
  by_cases h1 : k < 21
  · have h2 : k < 1301 := by omega
    simp [h1, h2]
  · by_cases h2 : k < 1301 <;> simp [h1, h2]
end MoulinMajority.Adaptive
