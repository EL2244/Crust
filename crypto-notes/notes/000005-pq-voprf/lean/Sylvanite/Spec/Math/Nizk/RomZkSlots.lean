import Sylvanite.Spec.Lemmas.Math.Nizk.RomZkTrace
/-! The prover after `h₀`: it hashes the leaves and then produces the rest of the proof. -/
set_option linter.unusedSectionVars false
namespace Sylvanite
namespace Nizk.Iop
variable {St Wit Coins Msg Part Leaf X D : Type} (P : Iop St Wit Coins Msg Part Leaf X)

variable [Inhabited D] [Inhabited X]

/-- The prover after `h₀`. -/
def body (st : St) (w : Wit) (c : Coins) (h₀ : D) :
    Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) (Option (Proof Msg Part D)) :=
  P.hashLeaves romOracle (P.leaf st w c) >>= fun ds =>
    P.afterLeaves romOracle st w c h₀ (fun x => ds.getD x default)
      fun S => S.map fun i => P.part (P.leaf st w c i)

end Nizk.Iop
end Sylvanite
