import Rime.Mldsa87.Model.Protocol
/-! # Rime at ML-DSA-87: the bytes of the hash's inputs in key generation

This module says how each input of HK and H in key generation is written as bytes (input), and how its answer is read
from the output of SHAKE256 (read). An input is the head of its tag padded with zeros to 64 bytes, then each part with
its length in 8 bytes, as framed of the specification. It follows the part of Rime.Model.Encoding on key generation,
with images of 5,888 bytes and at most eight parties. A wire fixes the suite's byte, the prefix of the heads of H, the
encodings of identity keys and of ML-KEM's keys and ciphertexts, and the number of attempts if the description carries
it. The outputs under the tags pad and box are read to a length that covers each payload, where the specification
reads the length at hand. -/
open Common
noncomputable section
namespace Rime.Mldsa87.Encoding
open Finset Function Shared.Games
variable {G : Setting}

/-- A number in two bytes, least significant first. -/
def le16 (x : ℕ) : Bytes := [.ofNat 256 x, .ofNat 256 (x / 256)]
/-- A number in eight bytes, least significant first. -/
def le64 (x : ℕ) : Bytes := (List.range 8).map fun j => .ofNat 256 (x / 256 ^ j)
/-- A set of parties as an integer, with one bit for each party. -/
def setNo {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, 2 ^ i.val
/-- A head padded with zeros to 64 bytes. -/
def padded (s : String) : Bytes := ascii s ++ List.replicate (64 - s.length) 0
/-- The input of framed in the specification: the head padded with zeros to 64 bytes, then each part after its length in 8
bytes. -/
def frame (head : String) (parts : List Bytes) : Bytes :=
  ascii head ++ List.replicate (64 - head.length) 0 ++ parts.flatMap fun x => le64 x.length ++ x
/-- The suite's byte, the prefix of the heads of H, the byte encodings of identity keys, encapsulation keys and
ciphertexts, and the number of attempts if the description carries it. -/
structure Wire (G : Setting) where
  (suite : Fin 256) (pre : String) (vk : G.W.identity.VK → Bytes) (ek : G.W.kem.EK → Bytes) (ct : G.W.kem.CT → Bytes) (attempts : Option ℕ)
variable (w : Wire G)
/-- The number of attempts in two bytes under the option of fewer attempts, and else nothing. -/
def Wire.attemptBytes : Bytes := w.attempts.elim [] le16
def digs (l : List Dig) : Bytes := l.flatMap B.bytes
/-- Eight polynomials at 23 bits a coefficient, in 5,888 bytes. -/
def wide (x : Wide) : Bytes := bitPack 23 fun i => (x i).val
/-- The group description as bytes: version 1, the suite, T, N and the length of the name in one byte each, then the
number of attempts under the option of fewer attempts, the name and the identity keys. -/
def paramsBytes (p : Description G) : Bytes := [1, w.suite, .ofNat 256 G.t, .ofNat 256 G.n] ++
  .ofNat 256 p.name.length :: (w.attemptBytes ++ p.name) ++ (parties G).flatMap fun j => w.vk (p.keys j)
/-- A party's key identifiers as bytes: that of its root key, those of its pair keys, and its session key if it has one. -/
def idsBytes (kid : Dig) (ids : List Dig) (vs : Option G.W.identity.VK) : Bytes := kid.bytes ++ digs ids ++ vs.elim [] w.vk
/-- The entry of a party in one of the four rounds, as bytes. -/
def entryBytes : Entry G → Bytes
  | .one e => e.nonce.bytes ++ e.coin.bytes ++ digs e.deals
  | .two e => w.ek e.ek ++ e.coin.bytes
  | .three e => digs e.tags ++ idsBytes w e.rootId e.pairIds e.sessionKey ++ e.images.elim [] fun x => x.1.bytes ++ x.2.flatMap wide
  | .four si => si.elim [] B.bytes
/-- The public values as bytes: ρ, the run's label, each party's key identifiers and the image of each piece. -/
def publicBytes (P : Public G) : Bytes := P.rho.bytes ++ P.sid.bytes ++
  ((parties G).flatMap fun j => idsBytes w (P.ids j).1 (P.ids j).2.1 (P.ids j).2.2) ++ (pieceSets G).flatMap fun C => wide (Wide.of (P.img C))
/-- A box as bytes: the padded secret values, then their 64-byte mac. -/
def boxBytes (b : Box) : Bytes := b.1 ++ b.2.bytes
/-- The parts that name a draw from a run's secret. -/
def nameParts : DrawName G → List Bytes
  | .nonce => [ascii "nonce"] | .role => [ascii "role"] | .kem => [ascii "kem"] | .sig => [ascii "sig"]
  | .m j ek => [ascii "m", le16 j, w.ek ek]
/-- The parts that name a draw of a coin, a root, a seed of a piece or an opening. -/
def dealParts : Deal G → List Bytes
  | .coin => [ascii "coin", le16 0] | .root => [ascii "root", le16 0] | .seed C => [ascii "seed", le16 (setNo C.1)]
  | .opening V => [ascii "opening", V.bytes]
/-- The input of SHAKE256 at a point of key generation. Sixteen tags stand under the prefix rime/keygen/ and ten under the
wire's prefix. The point other x stands for the input x itself. -/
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

/-- The output of SHAKE256, byte by byte. -/
abbrev Stream := ℕ → Fin 256
/-- The m bytes from byte a on. -/
def Stream.cut (o : Stream) (a m : ℕ) : B m := fun i => o (a + i)
/-- Value number i among values of b bits that are packed from byte a on. It reads four bytes, so it serves b up to 25. -/
def Stream.field (o : Stream) (a b i : ℕ) : ℕ := let p := a + b * i / 8
  ((o p).val + 256 * (o (p + 1)).val + 256 ^ 2 * (o (p + 2)).val + 256 ^ 3 * (o (p + 3)).val) / 2 ^ (b * i % 8) % 2 ^ b
/-- Eight polynomials at 23 bits a coefficient, read from byte a on. -/
def Stream.wide (o : Stream) (a : ℕ) : Wide := fun i => .ofNat _ (o.field a 23 i)
def readName (o : Stream) : (x : DrawName G) → x.Ans | .role | .kem => o.cut 0 64 | .nonce | .sig | .m .. => o.cut 0 32
def readDeal (o : Stream) : (x : Deal G) → x.Ans | .opening _ => o.cut 0 48 | .coin | .root | .seed _ => o.cut 0 32
/-- The answer at a point of key generation, read from the start of the stream. -/
def read (o : Stream) : (x : Point G) → x.Ans
  | .identity _ | .pieceKey .. | .pairKey _ => o.cut 0 32
  | .draw _ _ x => readName o x
  | .dealDraw _ x => readDeal o x
  | .pad _ => fun k => o.cut (32 * k) 32
  | .box .. => o.cut 0 _
  | .rootKey _ => (o.cut 0 32, o.cut 32 32)
  | .rho .. => (o.cut 0 32, o.cut 32 64)
  | .image .. => (o.cut 0 64, fun k => o.wide (64 + 5888 * k))
  | .description _ | .other _ | .run .. | .entry _ | .round .. | .view .. | .pair .. | .tag .. | .give _ | .group .. | .publicValues _
  | .mac .. | .certify .. | .id _ | .piece .. | .coin .. | .dealDigest .. => o.cut 0 64
/-- The length of a stream, for a form whose sessions read at most 1,000 + more bytes at one point. It covers the longest
answer of key generation too. -/
def reach (G : Setting) (more : ℕ) : ℕ := 1000 + 5888 * (pieceSets G).length + 32 * G.width + more
/-- The digests of the members of S, in increasing order of the parties. -/
def members {n : ℕ} (S : Finset (Fin n)) (d : S → Dig) : Bytes :=
  (List.finRange n).flatMap fun j => if h : j ∈ S then (d ⟨j, h⟩).bytes else []

/-- Identity keys, encapsulation keys and ciphertexts have one encoding each. An identity key has 2,592 bytes, as in
ML-DSA-87, and an encapsulation key 1,568, as in ML-KEM-1024. -/
structure Wire.Fits (w : Wire G) : Prop where
  (vk : Injective w.vk) (ek : Injective w.ek) (ct : Injective w.ct)
  (vkLen : ∀ x, (w.vk x).length = 2592) (ekLen : ∀ x, (w.ek x).length = 1568)
/-- Tests on the lengths of an entry: under eight digests of deals or tags, one identifier of a pair key for each tag or
else a session key, and at least one image in a hidden string. Each entry of exact length in a group of at most eight
parties passes them. The number of images has no cap. -/
def SizedEntry : Entry G → Prop
  | .one e => e.deals.length < 8
  | .three e => e.tags.length < 8 ∧ e.pairIds.length = (if G.pairs then e.tags.length else 0) ∧ (e.sessionKey.isSome ↔ ¬ G.pairs) ∧
      ∀ x ∈ e.images, x.2 ≠ []
  | _ => True
/-- The points whose fields fit their encoding: the group's name has under 256 bytes, entries and lists of identifiers
have their lengths, and numbers fit two bytes. A point other x is not among them. -/
def Sized : Point G → Prop
  | .other _ => False
  | .description p => p.name.length < 256
  | .entry e => SizedEntry e
  | .publicValues P => ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2
  | .draw _ _ (.m j _) | .mac _ _ j _ | .certify _ j _ | .view _ j _ _ => j < 2 ^ 16
  | .round _ i j _ | .pair _ _ i j _ => i < 2 ^ 16 ∧ j < 2 ^ 16
  | _ => True

/-- The 71 heads: 16 of HK, then those of H in key generation and in sessions for the stamped form, the masked form and
accept bits first. -/
def heads : List String := ["rime/keygen/identity", "rime/keygen/description", "rime/keygen/run", "rime/keygen/draw",
  "rime/keygen/entry", "rime/keygen/round", "rime/keygen/view", "rime/keygen/pair",
  "rime/keygen/pad", "rime/keygen/tag", "rime/keygen/give", "rime/keygen/group",
  "rime/keygen/public", "rime/keygen/mac", "rime/keygen/box", "rime/keygen/certify",
  "rime/stamped-87/" ++ "id", "rime/stamped-87/" ++ "piece", "rime/stamped-87/" ++ "piece/key", "rime/stamped-87/" ++ "dkg/draw",
  "rime/stamped-87/" ++ "root/key", "rime/stamped-87/" ++ "dkg/coin", "rime/stamped-87/" ++ "dkg/deal", "rime/stamped-87/" ++ "dkg/rho",
  "rime/stamped-87/" ++ "dkg/pairkey", "rime/stamped-87/" ++ "dkg/image", "rime/masked-87/" ++ "id", "rime/masked-87/" ++ "piece",
  "rime/masked-87/" ++ "piece/key", "rime/masked-87/" ++ "dkg/draw", "rime/masked-87/" ++ "root/key", "rime/masked-87/" ++ "dkg/coin",
  "rime/masked-87/" ++ "dkg/deal", "rime/masked-87/" ++ "dkg/rho", "rime/masked-87/" ++ "dkg/pairkey", "rime/masked-87/" ++ "dkg/image",
  "rime/stamped-87/handle", "rime/stamped-87/token", "rime/stamped-87/nonce", "rime/stamped-87/commit",
  "rime/stamped-87/batch", "rime/stamped-87/content", "rime/stamped-87/challenges", "rime/stamped-87/coin",
  "rime/stamped-87/mask",
  "rime/masked-87/" ++ "handle", "rime/masked-87/" ++ "token", "rime/masked-87/" ++ "nonce", "rime/masked-87/" ++ "coin",
  "rime/masked-87/" ++ "mask", "rime/masked-87/" ++ "commit", "rime/masked-87/" ++ "session", "rime/masked-87/" ++ "challenges",
  "rime/flags-87/" ++ "id", "rime/flags-87/" ++ "piece", "rime/flags-87/" ++ "piece/key", "rime/flags-87/" ++ "dkg/draw",
  "rime/flags-87/" ++ "root/key", "rime/flags-87/" ++ "dkg/coin", "rime/flags-87/" ++ "dkg/deal", "rime/flags-87/" ++ "dkg/rho",
  "rime/flags-87/" ++ "dkg/pairkey", "rime/flags-87/" ++ "dkg/image",
  "rime/flags-87/" ++ "handle", "rime/flags-87/" ++ "token", "rime/flags-87/" ++ "nonce", "rime/flags-87/" ++ "coin",
  "rime/flags-87/" ++ "mask", "rime/flags-87/" ++ "commit", "rime/flags-87/" ++ "session", "rime/flags-87/" ++ "challenges"]
def head (k : ℕ) : String := heads.getD k ""
/-- The prefixes of the two forms with masked responses: responses in Sign, and accept bits first. -/
def MaskedForm (pre : String) : Prop := pre = "rime/masked-87/" ∨ pre = "rime/flags-87/"
/-- The place in heads of the first of the ten heads of H in key generation, for such a prefix. -/
def role (pre : String) : ℕ := if pre = "rime/flags-87/" then 53 else 26
/-- The place in heads of the first of the eight heads of H in sessions, for such a prefix. -/
def sess (pre : String) : ℕ := if pre = "rime/flags-87/" then 63 else 45
end Rime.Mldsa87.Encoding
