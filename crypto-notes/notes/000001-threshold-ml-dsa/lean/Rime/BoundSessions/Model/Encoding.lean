import Rime.BoundSessions.Model.HashBytes
import Rime.BoundSessions.Model.SessionEncoding
/-! # Bound sessions: the code on bytes

The token has three more parts, the set, the joined handles and the fresh bytes, and the session identifier one more,
the joined handles. The suite byte is a field of the wire. The option of fewer attempts joins this one through the row
and the wire. The option of wanted attempts does not. Inputs are parsed by a choice over a code that is one to one.
The real encodings parse by head and length. -/
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Wire reach)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Whole

end Rime.BoundSessions.Whole
noncomputable section
namespace Rime.BoundSessions.Whole
open Finset Shared.Games Rime.BoundSessions.Encoding
variable {ρ : Row} {W : World ρ.n}
/-- The inputs and answers of the hash for this option, on the wire w. -/
def codeMasked (w : Wire (Masked.setting ρ W)) : Whole.Coding (Masked.signer ρ W) :=
  ⟨w, inputMasked w.pre, SizedMasked, readMasked, packMasked, reach (Masked.setting ρ W) ρ.K⟩
end Rime.BoundSessions.Whole
