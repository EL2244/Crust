import CallerProg.Shared
import CallerProg.Files
import CallerProg.Request
import CallerProg.Start
/-! All entries together. -/
namespace Threshold.CCode
open Threshold.Caller

/-- **Each entry of the printed program answers as its test says.** -/
theorem decides : Decides entry
  | .hash => c_hash.answers | .ending => c_ending.answers | .place => c_place.answers | .valid => c_valid.answers | .young => c_young.answers
  | .naming => c_naming.answers | .committee => c_committee.answers | .share => c_share.answers | .start => c_start.answers
  | .request => c_request.answers | .frame => c_frame.answers | .answer => c_answer.answers | .nonce => c_nonce.answers
end Threshold.CCode
