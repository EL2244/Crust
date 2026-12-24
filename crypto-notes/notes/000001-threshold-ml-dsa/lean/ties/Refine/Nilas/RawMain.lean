import Refine.Nilas.Main
import Refine.Nilas.Proof.Raw
/-! # The bound on the code, against an adversary that reads the bytes of the hash -/
namespace Refine.Nilas
theorem rawCarried : Raw.Carried := Raw.carried_of carried
theorem rawSecure : Raw.Secure := Raw.secure_of rawCarried _root_.Nilas.bound _root_.Nilas.boundRules ShortLived.rowsFit
theorem rawPlays : Raw.Plays := Raw.plays
theorem rawReal : Raw.Real := Raw.real
end Refine.Nilas
