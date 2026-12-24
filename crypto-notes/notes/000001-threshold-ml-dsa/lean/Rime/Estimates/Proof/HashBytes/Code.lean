import Rime.Estimates.Model.Signing
import Rime.Proof.Encoding.OneBase
/-! # Suites 7 and 11: how answers in sessions are read from a stream -/
noncomputable section
namespace Rime.Estimates.Encoding
open Finset Shared.Games
export Rime.Encoding (le16 le64 setNo frame padded Wire digs wide paramsBytes idsBytes publicBytes boxBytes nameParts dealParts Stream readName readDeal wraps members)
variable {G : Setting}
/-- The length of a stream. No input reads more bytes than this. -/
def reach (G : Setting) (K : ℕ) : ℕ := 256 + 4416 * (pieceSets G).length + 32 * G.width + 1920 * K
variable {ρ : Row} {W : World ρ.n}
/-- The answer at an input of a session: a digest and K pads of 1,920 bytes for a commitment, and 64 bytes otherwise. -/
def readFlags (o : Stream) : (x : Masked.Point ρ W) → x.Ans
  | .commit .. => (o.cut 0 64, fun k => o.wrap 1 (64 + 1920 * k))
  | .handle _ | .token .. | .nonce .. | .coin .. | .mask .. | .session .. | .challenges .. | .estimate _ => o.cut 0 64
end Rime.Estimates.Encoding
