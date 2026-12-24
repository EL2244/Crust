import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.BoundSessions.Model.Signing
import Rime.Proof.Encoding.OneBase
/-! # Bound sessions: the inputs of the hash on bytes -/
open Common Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Whole
open Finset Shared.Games Rime.Encoding
variable {ρ : Row} {W : World ρ.n}
/-- The input of SHAKE256 for a use of the hash in a session, under the prefix pre. -/
def inputMasked (pre : String) : Masked.Point ρ W → Bytes
  | .handle r => frame (pre ++ "handle") [r.bytes]
  | .token gid i u z => frame (pre ++ "token")
      [gid.bytes, le16 (number i), u.bytes, z.1.salt.bytes, le16 (setNo z.1.S.1), members z.1.S.1 z.1.hds, z.2.bytes]
  | .nonce tau k => frame (pre ++ "nonce") [tau.bytes, le16 k]
  | .coin tau X k => frame (pre ++ "coin") [tau.bytes, X.bytes, le16 k]
  | .mask X k => frame (pre ++ "mask") [X.bytes, le16 k]
  | .commit gid i sd => frame (pre ++ "commit") [gid.bytes, le16 (number i), sd.bytes]
  | .session gid mu S cms sealed hds => frame (pre ++ "session")
      [gid.bytes, mu, le16 (setNo S.1), members S.1 cms, wraps sealed, members S.1 hds]
  | .challenges ct cts => frame (pre ++ "challenges") [ct.bytes, (List.ofFn cts).flatten]
/-- The answer at a use of the hash, read from the stream. -/
def readMasked (o : Encoding.Stream) : (x : Masked.Point ρ W) → x.Ans
  | .commit .. => (o.cut 0 64, fun k => o.wrap 1 (64 + 192 * bits 1 * k))
  | .handle _ | .token .. | .nonce .. | .coin .. | .mask .. | .session .. | .challenges .. => o.cut 0 64
/-- The sizes that the specification fixes: each commitment hash has 48 bytes. -/
def SizedMasked : Masked.Point ρ W → Prop | .challenges _ cts => ∀ k, (cts k).length = 48 | _ => True
/-- The bytes that give an answer. -/
def packMasked : (x : Masked.Point ρ W) → x.Ans → Bytes
  | .commit .., a => a.1.bytes ++ wraps a.2
  | .handle _, a | .token .., a | .nonce .., a | .coin .., a | .mask .., a | .session .., a | .challenges .., a => a.bytes
end Rime.BoundSessions.Whole
