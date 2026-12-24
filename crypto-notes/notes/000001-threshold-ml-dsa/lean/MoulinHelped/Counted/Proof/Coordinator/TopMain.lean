import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Counted.Proof.Programs.AlgVals
import MoulinHelped.Counted.Proof.Programs.ByteLeanCut
import MoulinHelped.Counted.Proof.Programs.Plan
import MoulinHelped.Counted.Proof.Programs.SeatTask
import MoulinHelped.Proof.Packed.SizeForms
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
namespace MoulinHelped.Counted.Cheaters
open Classical Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open Common (Layer Nothing)
open scoped ENNReal

structure Above where (hub : Price) (seat search : ℕ) (gate : Prices4) (gateEnd : Price) (a b : ℕ)
abbrev noAt : (Empty ⊕ Empty) ⊕ Empty → ℕ × _root_.Cost.Val := Sum.elim (Sum.elim Empty.elim Empty.elim) Empty.elim
end MoulinHelped.Counted.Cheaters
