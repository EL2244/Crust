import Graupel.Proof.Gauss.Text.Facts
import Graupel.Proof.TwoSignSpec
open Common Graupel.Proof.Hops
noncomputable section
namespace Graupel.Proof.Two.Sign
open Function

theorem drawn_moved (T : Rows) (x : T.Sec) (m h : T.R) :
    (T.drawn true x m).map (fun y => (y.1 + h, y.2)) = T.drawn true x (m + h * T.into x) := by
  simp only [Rows.drawn, if_true, PMF.map_bind, PMF.map_comp]
  conv_rhs => rw [← unif_map_equiv (Equiv.addRight h), PMF.bind_map]
  refine congrArg _ (funext fun a => ?_)
  simp only [Rows.body, PMF.map_comp, comp_def, Equiv.coe_addRight]
  refine congrArg (PMF.map · _) (funext fun e => Prod.ext rfl ?_)
  ring
theorem drawn_uniform (T : Rows) (x : T.Sec) (m h : T.R) :
    (T.drawn false x m).map (fun y => (y.1 + h, y.2)) = unif _ :=
  unif_map_equiv ((Equiv.addRight h).prodCongr (Equiv.refl _))
end Graupel.Proof.Two.Sign
