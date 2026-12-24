import Quant.Count.Stmt
/-! A family without uses has one meaning. -/
namespace MlDsa.Quant.Test
open Skel Skel.Q Skel.Dist Classical
open Problems (Sb)
variable {X Y α : Type} {R : Reg X Y}

theorem none_same {k : Nat} {F : Sb → QP R X Y α} (h : Uses k F) (hk : k = 0) (sb sb' : Sb) :
    ∀ h v (σ : Type) (st : Step σ X Y) s g, (((F sb).born h v).run st s).E g = (((F sb').born h v).run st s).E g := by
  induction h with
  | ret x => exact fun _ _ _ _ _ _ => rfl
  | ask x _ ih =>
      intro h v σ st s g
      simp only [QP.born, Prog.run, E_bind]
      exact E_congr _ fun r => ih r.1 hk h v σ st r.2 g
  | coin d _ ih =>
      intro h v σ st s g
      simp only [QP.born, Prog.run, E_bind]
      exact E_congr_supp fun b hb => ih b hb hk h v σ st s g
  | meas I _ ih =>
      intro h v σ st s g
      simp only [QP.born, Prog.run, E_bind]
      exact E_congr _ fun o => ih o hk h _ σ st s g
  | qry u _ ih => exact fun h v σ st s g => ih hk h _ σ st s g
  | read => cases hk
  | call => cases hk
  | same _ l e ih =>
      exact fun h v σ st s g => ((e sb).1 h v σ st s g).trans ((ih (by omega) h v σ st s g).trans ((e sb').1 h v σ st s g).symm)
end MlDsa.Quant.Test
