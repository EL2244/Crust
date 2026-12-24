import Model.AG.Chain
import Model.AB.Stmt
import Model.AR.SimX
/-! The simulators by name. -/
namespace E2E.AG
open Skel E2E E2E.AL

noncomputable def simP (K : RO.Kem1) : SimR K := fun cd U cap np nk cm named _ A => AR.simR K cd U cap np nk cm named A
noncomputable def simB : SimB := fun E j _ T => AB.simA AB.theX E j T
theorem hopsL_of (a : StmtA) (e : StmtEA (AB.engV AB.theX)) (s : StmtSum) (c : AL.StmtC) (b : AB.StmtBA) (bb : AB.StmtBB) (w : AW.StmtWN)
    (t : AW.StTwo) : HopsL (AB.engV AB.theX) simB :=
  ⟨a, e, s, c, b _, fun E j _ T x y h k => ⟨(bb _ E j _ T x y h k).1.mono (by omega), (bb _ E j _ T x y h k).2.mono (by omega)⟩, w, t⟩

end E2E.AG
