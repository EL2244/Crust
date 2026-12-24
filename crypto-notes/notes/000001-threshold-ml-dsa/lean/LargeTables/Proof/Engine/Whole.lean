import LargeTables.Proof.Engine.Top
import LargeTables.Proof.Engine.Facts.Logged
import LargeTables.Proof.Engine.Facts.Names
import LargeTables.Proof.Engine.Ends.Real
import LargeTables.Proof.Engine.Ends.Ideal
import LargeTables.Proof.Engine.Luck.Clash
import LargeTables.Proof.Engine.Luck.Early
import LargeTables.Proof.Engine.Luck.Lucky
import LargeTables.Proof.Engine.Luck.Drop
import LargeTables.Proof.Engine.Swap.Top
import LargeTables.Proof.Engine.Move.Whole
import LargeTables.Proof.Engine.Move.Stuck
import LargeTables.Proof.Engine.Move.Hits
import LargeTables.Proof.Engine.Tests.KeptProof
import LargeTables.Proof.Engine.Tests.Sound
import LargeTables.Proof.Engine.Tests.Forged
import LargeTables.Proof.Engine.Tests.Last

/-! The theorem on the engine, from all steps. -/
namespace LargeTables.Engine

theorem realizes : Realizes :=
  realizes_of Ends.stepReal (Ends.stepIdeal stepFacts) (Move.stepMove stepFacts) (Swap.stepSwap stepFacts)
    (Tests.stepSound stepFacts (Tests.stepKept stepFacts)) (Move.stepStuck stepFacts) Luck.stepClash Luck.stepEarly (Tests.stepForged stepFacts)
    Luck.stepLucky (Move.stepOpen stepFacts stepNames) (Move.stepBlind stepFacts stepNames) (Tests.stepLast stepFacts stepNames)
    (Move.stepWiden stepFacts) (Luck.stepDrop stepFacts)

end LargeTables.Engine
