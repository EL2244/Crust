import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Engine.BaseEachLaw
import Moulin.Proof.Engine.EndLaw
import MoulinUnaided.Proof.Majority.Field
open Moulin.Engine.End
noncomputable section
namespace Moulin.Engine.Maj.Com
open Classical Function
open Finset hiding val
open scoped ENNReal
open _root_.Common (each)
open _root_.Common (avg Two Tab laws Leaves)
open Common.Hop (val)
open _root_.Common (odds Layer Nothing)
variable {I Q Q' Z α β γ ι σ τ : Type}
namespace Names

theorem familyP_apply [Fintype ι] (μ : ι → PMF β) (v : ι → β) : familyP μ v = ∏ i, μ i (v i) := by
  let e := Fintype.equivFin ι
  rw [familyP, show (· ∘ e) = ⇑(e.symm.arrowCongr (.refl β)) from rfl, Base.map_apply_equiv, Base.each_apply]
  exact Fintype.prod_equiv e.symm _ _ fun _ => rfl
theorem familyP_map [Fintype ι] (μ : ι → PMF β) (f : β → γ) : (familyP μ).map (fun v i => f (v i)) = familyP fun i => (μ i).map f := by
  rw [familyP, familyP, show (each _ fun i => (μ ((Fintype.equivFin ι).symm i)).map f) = _ from
    Base.each_map (m := PMF) (fun _ => f) _, PMF.map_comp]
  exact (PMF.map_comp (fun (v : Fin _ → β) i => f (v i)) _ (· ∘ Fintype.equivFin ι)).symm

end Names
export Moulin.Engine.Maj.Com.Names (familyP_apply familyP_map)
end Moulin.Engine.Maj.Com
