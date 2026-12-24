import MoulinHelped.Counted.Proof.Programs.Rep
noncomputable section
set_option synthInstance.maxSize 4000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 2100
namespace MoulinHelped.Counted.Programs.Ans
open Classical Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)

abbrev rest : _root_.Cost.Code := .comp .snd .fst

end MoulinHelped.Counted.Programs.Ans
