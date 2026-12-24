import Aggregate.Outer.Proof.Constraints.Rounds
import Aggregate.Outer.Proof.Keccak.Count
import Aggregate.Outer.Proof.Keccak.Top
import Aggregate.Outer.Proof.Verifier.Of
open Aggregate.Iop.Keccak

namespace Aggregate.Iop

theorem core_sound : CoreStmt := core_of layers_sound

theorem core_complete : CoreCompleteStmt := core_complete_of layers_complete

theorem core_pinned : PinnedStmt := pinned_of layers_sound

def frontRuns (ly : Layout) : ℕ := 67 + 6 * ly.fv + ly.lf + (ly.m + 2)

theorem core_front_rounds {K E E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E]
    [Field E4] [Algebra E E4] [Algebra K E] (S : Sys K E E4) :
    Rounds (S.front (step3 S.ly)) (frontRuns S.ly) :=
  Front.rounds_front S (Count.step3_rounds S.ly)

end Aggregate.Iop
