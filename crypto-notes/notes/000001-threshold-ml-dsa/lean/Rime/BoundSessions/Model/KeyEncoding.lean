import Rime.BoundSessions.Model.Protocol
import Rime.BoundSessions.Model.Signing
import Rime.Model.Encoding
/-! # Bound sessions: the inputs of the hash in key generation

Those of Rime.Model.Encoding, with the head rime/keygen/open for locks and the joined strings as the entry of round 4. -/
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Stream Wire boxBytes dealParts digs frame idsBytes le16 nameParts paramsBytes publicBytes readDeal readName setNo wide)
end Rime.BoundSessions.Encoding
noncomputable section
namespace Rime.BoundSessions.Encoding
open Finset Shared.Games
variable {G : Setting}

variable (w : Wire G)
/-- The bytes of an entry of a round. -/
def entryBytes : Entry G → Common.Bytes
  | .one e => e.nonce.bytes ++ e.coin.bytes ++ digs e.deals
  | .two e => w.ek e.ek ++ e.coin.bytes
  | .three e => digs e.tags ++ idsBytes w e.rootId e.pairIds e.sessionKey ++ e.images.elim [] fun x => x.1.bytes ++ x.2.flatMap wide
  | .four l => l.flatMap B.bytes
/-- The input of SHAKE256 for a use of the hash in key generation. -/
def input : Point G → Common.Bytes
  | .identity seed => frame "rime/keygen/identity" [seed.bytes]
  | .description p => frame "rime/keygen/description" [paramsBytes w p]
  | .other x => x
  | .run seed V r => frame "rime/keygen/run" [seed.bytes, V.bytes, r.bytes]
  | .draw sigma V x => frame "rime/keygen/draw" (sigma.bytes :: V.bytes :: nameParts w x)
  | .entry e => frame "rime/keygen/entry" [entryBytes w e]
  | .round V k j e => frame "rime/keygen/round" [V.bytes, le16 k, le16 j, e.bytes]
  | .view V k es common => frame "rime/keygen/view" [V.bytes, le16 k, digs es, common]
  | .pair key V i j ct => frame "rime/keygen/pair" [key.bytes, V.bytes, le16 i, le16 j, w.ct ct]
  | .pad p => frame "rime/keygen/pad" [p.bytes]
  | .tag p x => frame "rime/keygen/tag" [p.bytes, flat x]
  | .give p => frame "rime/keygen/give" [p.bytes]
  | .group pid V pub => frame "rime/keygen/group" [pid.bytes, V.bytes, pub.bytes]
  | .publicValues P => frame "rime/keygen/public" [publicBytes w P]
  | .mac seed gid i secret => frame "rime/keygen/mac" [seed.bytes, gid.bytes, le16 i, secret]
  | .box seed mac => frame "rime/keygen/box" [seed.bytes, mac.bytes]
  | .certify gid j b => frame "rime/keygen/certify" [gid.bytes, le16 j, boxBytes b]
  | .id sid => frame (w.pre ++ "id") [sid.bytes]
  | .piece sid C r => frame (w.pre ++ "piece") [sid.bytes, le16 (setNo C.1), [.ofNat 256 r]]
  | .pieceKey seed sid C => frame (w.pre ++ "piece/key") [seed.bytes, sid.bytes, le16 (setNo C.1)]
  | .dealDraw rs x => frame (w.pre ++ "dkg/draw") (rs.bytes :: dealParts x)
  | .rootKey root => frame (w.pre ++ "root/key") [root.bytes]
  | .coin pid i c => frame (w.pre ++ "dkg/coin") [pid.bytes, le16 (number i), c.bytes]
  | .dealDigest pid i j x => frame (w.pre ++ "dkg/deal") [pid.bytes, le16 (number i), le16 (number j), flat x]
  | .rho V coins => frame (w.pre ++ "dkg/rho") [V.bytes, flat (List.ofFn coins)]
  | .pairKey p => frame (w.pre ++ "dkg/pairkey") [p.bytes]
  | .image V i si => frame (w.pre ++ "dkg/image") [V.bytes, le16 (number i), si.bytes]
  | .lock p V => frame "rime/keygen/open" [p.bytes, V.bytes]
/-- The answer at a use of the hash, read from the stream. -/
def read (o : Stream) : (x : Point G) → x.Ans
  | .identity _ | .pieceKey .. | .pairKey _ => o.cut 0 32
  | .draw _ _ x => readName o x
  | .dealDraw _ x => readDeal o x
  | .pad _ => fun k => o.cut (32 * k) 32
  | .box .. => o.cut 0 _
  | .rootKey _ => (o.cut 0 32, o.cut 32 32)
  | .rho .. => (o.cut 0 32, o.cut 32 64)
  | .lock .. => o.cut 0 48
  | .image .. => (o.cut 0 64, fun k => o.wide (64 + 4416 * k))
  | .description _ | .other _ | .run .. | .entry _ | .round .. | .view .. | .pair .. | .tag .. | .give _ | .group .. | .publicValues _
  | .mac .. | .certify .. | .id _ | .piece .. | .coin .. | .dealDigest .. => o.cut 0 64

end Rime.BoundSessions.Encoding
