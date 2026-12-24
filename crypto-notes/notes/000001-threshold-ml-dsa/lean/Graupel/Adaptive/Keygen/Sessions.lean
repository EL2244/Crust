import Graupel.Adaptive.Keygen.Messages
import Graupel.Adaptive.Keygen.Proof.ManyRounds.Couples
import Graupel.Adaptive.Keygen.Proof.ManyRounds.Figures
import Graupel.Adaptive.Keygen.Proof.ManyRounds.Guess
import Graupel.Adaptive.Keygen.Proof.ManyRounds.Hides
import Graupel.Adaptive.Keygen.Proof.ManyRounds.Join
import Graupel.Adaptive.Keygen.Proof.ManyRounds.Lays
/-! # Many key generations on real messages under adaptive corruption: the theorems -/
namespace Graupel.Adaptive.Keygen.Sessions
theorem split : ManyRounds.Splits := ManyRounds.splits_of ManyRounds.lays ManyRounds.hides ManyRounds.couples
theorem one_session : ManyRounds.Guess := ManyRounds.guess
theorem costs : ManyRounds.Costs := ManyRounds.costs
theorem unforgeable : ManyRounds.Holds Net.plain := ManyRounds.holds_of split one_session Messages.one_cell
theorem from_standard : ManyRounds.FromStandard := ManyRounds.fromStandard_of split one_session Messages.one_cell
theorem reads : ManyRounds.Reads := ManyRounds.reads
theorem figures : ManyRounds.Figures := ManyRounds.figures
end Graupel.Adaptive.Keygen.Sessions
