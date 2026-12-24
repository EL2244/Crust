import Rime.Estimates.Proof.HashBytes.Code
import Rime.Estimates.Repair.Model.Protocol
/-! # Suites 7 and 11: the bytes that SHAKE256 reads, and how its answers are read

input and inputFlags write the typed inputs of H as the specification frames them: a prefix padded to 64 bytes, then
the parts, each after its length. The one exception is an input other x, which is the string x itself. read and
readFlags take the answer from the stream. The games on bytes read H through these functions, so they are part of the
model. OneFlags of Repair.Proof.HashBytes.OneSpec states that different inputs whose fields fit their encoding have
different bytes. Keys and ciphertexts enter by the encodings of the wire w. -/
open Common
noncomputable section
namespace Rime.Estimates.Repair.Encoding
open Rime.Estimates.Encoding
open Finset Shared.Games
export Rime.Encoding (le16 le64 setNo frame padded Wire digs wide paramsBytes boxBytes nameParts dealParts Stream readName readDeal wraps members)
variable {G : Setting} (w : Wire G)
/-- The bytes of an entry, with no mark of its round. -/
def entryBytes : Entry G → Bytes
  | .one e => e.nonce.bytes ++ e.coin.bytes ++ digs e.deals
  | .two e => w.ek e.ek ++ e.coin.bytes
  | .third e => digs e.tags ++ digs e.pairIds ++ e.images.elim [] fun x => x.1.bytes ++ x.2.flatMap wide
  | .four si => si.elim [] B.bytes
/-- The public values as bytes: ρ, sid, the identifiers that each party lists, in the order of the parties, and the images
of all sets. -/
def publicBytes (P : Public G) : Bytes :=
  P.rho.bytes ++ P.sid.bytes ++ ((parties G).flatMap fun j => digs (P.ids j)) ++ (pieceSets G).flatMap fun C => wide (Wide.of (P.img C))
/-- The parts of an input of Coins after the seed and the group identifier: the helper, the repaired party and the key ek.
The input for the key pair of a Request has the number 0 for the helper and an empty part for the key. -/
def mendParts : Mend G → List Bytes
  | .kem p => [le16 0, le16 p, []]
  | .coin i p ek => [le16 i, le16 p, w.ek ek]
/-- The input of SHAKE256 at a typed input of key generation, recovery or repair. An input other x stands for the string x
itself. -/
def input : Point G → Bytes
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
  | .publicValues P => frame "rime/keygen/public" [publicBytes P]
  | .mac seed gid i secret => frame "rime/keygen/mac" [seed.bytes, gid.bytes, le16 i, secret]
  | .box seed mac => frame "rime/keygen/box" [seed.bytes, mac.bytes]
  | .certify gid j b => frame "rime/keygen/certify" [gid.bytes, le16 j, boxBytes b]
  | .mend seed gid x => frame "rime/keygen/repair" (seed.bytes :: gid.bytes :: mendParts w x)
  | .wrap key gid i p ct => frame "rime/keygen/wrap" [key.bytes, gid.bytes, le16 i, le16 p, w.ct ct]
  | .piece sid C r => frame (w.pre ++ "piece") [sid.bytes, le16 (setNo C.1), [.ofNat 256 r]]
  | .pieceKey seed sid C => frame (w.pre ++ "piece/key") [seed.bytes, sid.bytes, le16 (setNo C.1)]
  | .dealDraw rs x => frame (w.pre ++ "dkg/draw") (rs.bytes :: dealParts x)
  | .coin pid i c => frame (w.pre ++ "dkg/coin") [pid.bytes, le16 (number i), c.bytes]
  | .dealDigest pid i j x => frame (w.pre ++ "dkg/deal") [pid.bytes, le16 (number i), le16 (number j), flat x]
  | .rho V coins => frame (w.pre ++ "dkg/rho") [V.bytes, flat (List.ofFn coins)]
  | .partyKey sid S seeds => frame (w.pre ++ "pair") (sid.bytes :: le16 (setNo S) :: seeds.map B.bytes)
  | .image V i si => frame (w.pre ++ "dkg/image") [V.bytes, le16 (number i), si.bytes]
/-- The answer at a typed input, cut from the start of the stream. Under piece/key the first 32 bytes are the key of the
piece and the next 64 the identifier of its seed. -/
def read (o : Stream) : (x : Point G) → x.Ans
  | .identity _ | .partyKey .. => o.cut 0 32
  | .pieceKey .. => (o.cut 0 32, o.cut 32 64)
  | .draw _ _ x => readName o x
  | .dealDraw _ x => readDeal o x
  | .mend _ _ (.kem _) => o.cut 0 64
  | .mend _ _ (.coin ..) => o.cut 0 32
  | .pad _ => fun k => o.cut (32 * k) 32
  | .box .. => o.cut 0 _
  | .rho .. => (o.cut 0 32, o.cut 32 64)
  | .coin .. => o.cut 0 96
  | .image .. => (o.cut 0 64, fun k => o.wide (64 + 4416 * k))
  | .description _ | .other _ | .run .. | .entry _ | .round .. | .view .. | .pair .. | .tag .. | .give _ | .group .. | .publicValues _
  | .mac .. | .certify .. | .wrap .. | .piece .. | .dealDigest .. => o.cut 0 64
export Rime.Estimates.Encoding (reach)
variable {ρ : Row} {W : World ρ.n}
/-- The input of SHAKE256 at a typed input of a session, or at the label of estimates. -/
def inputFlags : Masked.Point ρ W → Bytes
  | .handle r => frame "rime/flags-65/handle" [r.bytes]
  | .token gid i u salt => frame "rime/flags-65/token" [gid.bytes, le16 (number i), u.bytes, salt.bytes]
  | .nonce tau k => frame "rime/flags-65/nonce" [tau.bytes, le16 k]
  | .coin tau X k => frame "rime/flags-65/coin" [tau.bytes, X.bytes, le16 k]
  | .mask X k => frame "rime/flags-65/mask" [X.bytes, le16 k]
  | .commit gid i sd => frame "rime/flags-65/commit" [gid.bytes, le16 (number i), sd.bytes]
  | .session gid mu S cms sealed => frame "rime/flags-65/session" [gid.bytes, mu, le16 (setNo S.1), members S.1 cms, wraps sealed]
  | .challenges ct cts => frame "rime/flags-65/challenges" [ct.bytes, (List.ofFn cts).flatten]
  | .estimate sid => frame "rime/flags-65/estimate" [sid.bytes]
export Rime.Estimates.Encoding (readFlags)
/-- The 35 prefixes of these inputs, under a wire whose prefix is rime/flags-65/. -/
def heads : List String :=
  (["identity", "description", "run", "draw", "entry", "round", "view", "pair", "pad", "tag", "give", "group", "public", "mac", "box",
    "certify", "repair", "wrap"].map ("rime/keygen/" ++ ·)) ++ ["piece", "piece/key", "dkg/draw", "dkg/coin", "dkg/deal",
    "dkg/rho", "pair", "dkg/image", "handle", "token", "nonce", "coin", "mask", "commit", "session", "challenges", "estimate"].map ("rime/flags-65/" ++ ·)
def head (k : ℕ) : String := heads.getD k ""
end Rime.Estimates.Repair.Encoding
