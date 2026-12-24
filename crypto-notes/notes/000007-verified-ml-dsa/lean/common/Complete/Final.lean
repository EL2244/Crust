import Complete.End
import Complete.Line
import Complete.Attempt
import Complete.Accept
import Complete.Heavy
import Complete.Vanish
import Complete.Uniform
import Complete.Keys
import Complete.Call
import Complete.Made
/-! Completeness. -/
namespace MlDsa.Complete
open Signer Processor OnProgram

theorem accepted : Accept := accept (attempt weights) line margin
theorem good : Made := made (keys uneven vanish uniform heavy) dry
theorem complete : Complete := complete_of accepted (call margin) good
theorem answers (X : Callee Bool Entry) (hX : Plays (signer entry) entry X) : Answers X (unfit (signer entry) entry) :=
  answers_of accepted (call margin) good hX
end MlDsa.Complete
