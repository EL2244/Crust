import Refine.Pingo.Proof.Plays
import Refine.Pingo.Proof.Plays.Oracles
import Refine.Pingo.Proof.Programs
import Refine.Pingo.Proof.Code
/-! # The steps of the tie beside the model's party -/
namespace Refine.Pingo
theorem game : Plays := plays
theorem tableApart : Apart := apart
theorem codePlays : CodePlays := code_plays
theorem atPrograms : AtPrograms := at_programs
end Refine.Pingo
