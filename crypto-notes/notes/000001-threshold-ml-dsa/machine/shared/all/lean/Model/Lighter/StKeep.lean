import Model.Lighter.StKeep5
/-! The values of a nonce are drawn at Sample. -/
namespace Lighter.Layer
open Skel Sig E2E Classical
variable {K : Layer} {sb : Ball} {A : Mat} {k : Key}
theorem hop_keep (ζ : Int) (T : Prog CallS AnsS Sol) : K.winP sb A k true ζ T = K.winK sb A k none ζ T := StK.keep K sb A k ζ T
end Lighter.Layer
