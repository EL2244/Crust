import Sylvanite.Spec.Math.Quantum.ZkOne
/-! The prover that is given the challenge of round 1 and programs two points: that challenge and the chain
value that is its seed. On a fake witness it is a simulator (Spec/Math/Uc/QMixTwoDefs.lean). -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Nizk
open Quantum Privacy
variable {St Wit Coins Msg Part Leaf X D : Type} [Inhabited D] [Inhabited X] [Inhabited Msg] [Inhabited Leaf]
  [Fintype D] [Fintype X] [Fintype Coins] [Nonempty Coins] [DecidableEq (Q St Msg Leaf D)]
  {P : Iop St Wit Coins Msg Part Leaf X}
/-- The prover on the witness `w`, with the challenge `x` and a fresh seed for it programmed. -/
noncomputable def Iop.two (P : Iop St Wit Coins Msg Part Leaf X) (st : St) (x : X) (w : Wit) :
    Comp (AP (Ans St Msg Leaf D X)) APR (Option (Proof Msg Part D)) :=
  reads (romOracle.hash (.init st) >>= fun h₀ => Comp.coin (U (Coins × D)) >>= fun ch =>
    (P.body st w ch.1 h₀).sim (pin true ch.2 x) []) >>= fun o => (fun _ => o.1) <$> progAll o.2

end Sylvanite.Nizk
