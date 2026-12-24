import Rime.Model.OpenForm
import Rime.Model.Signing
/-! # Rime: the bytes of the hash's inputs

How each input of H is written as bytes: the head of its tag padded with zeros to 64 bytes, then each part with its
length in 8 bytes, as framed of the specification. The group description is written as version 1, the suite, T, N, the
length of the name, the number of attempts in two bytes under the option of fewer attempts, the name and the identity
keys. A wire fixes the suite's byte, the prefix of the heads, that number if the description carries it, and the
encodings of identity keys and of ML-KEM's keys and ciphertexts. -/
open Common Rime.Masked Rime.Open
noncomputable section
namespace Rime.Encoding
open Finset Shared.Games
variable {G : Setting}

def le16 (x : ℕ) : Bytes := [.ofNat 256 x, .ofNat 256 (x / 256)]
def le64 (x : ℕ) : Bytes := (List.range 8).map fun j => .ofNat 256 (x / 256 ^ j)
def setNo {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, 2 ^ i.val
/-- framed of the specification: the head padded with zeros to 64 bytes, then each part after its length in 8 bytes. -/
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
def wide (x : Wide) : Bytes := bitPack 23 fun i => (x i).val
/-- The group description as bytes: version 1, the suite, T, N and the length of the name in one byte each, then the
number of attempts under the option of fewer attempts, the name and the identity keys. -/
def paramsBytes (p : Description G) : Bytes := [1, w.suite, .ofNat 256 G.t, .ofNat 256 G.n] ++
  .ofNat 256 p.name.length :: (w.attemptBytes ++ p.name) ++ (parties G).flatMap fun j => w.vk (p.keys j)
def idsBytes (kid : Dig) (ids : List Dig) (vs : Option G.W.identity.VK) : Bytes := kid.bytes ++ digs ids ++ vs.elim [] w.vk
def entryBytes : Entry G → Bytes
  | .one e => e.nonce.bytes ++ e.coin.bytes ++ digs e.deals
  | .two e => w.ek e.ek ++ e.coin.bytes
  | .three e => digs e.tags ++ idsBytes w e.rootId e.pairIds e.sessionKey ++ e.images.elim [] fun x => x.1.bytes ++ x.2.flatMap wide
  | .four si => si.elim [] B.bytes
def publicBytes (P : Public G) : Bytes := P.rho.bytes ++ P.sid.bytes ++
  ((parties G).flatMap fun j => idsBytes w (P.ids j).1 (P.ids j).2.1 (P.ids j).2.2) ++ (pieceSets G).flatMap fun C => wide (Wide.of (P.img C))
def boxBytes (b : Box) : Bytes := b.1 ++ b.2.bytes
def nameParts : DrawName G → List Bytes
  | .nonce => [ascii "nonce"] | .role => [ascii "role"] | .kem => [ascii "kem"] | .sig => [ascii "sig"]
  | .m j ek => [ascii "m", le16 j, w.ek ek]
def dealParts : Deal G → List Bytes
  | .coin => [ascii "coin", le16 0] | .root => [ascii "root", le16 0] | .seed C => [ascii "seed", le16 (setNo C.1)]
  | .opening V => [ascii "opening", V.bytes]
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
abbrev Stream := ℕ → Fin 256
def Stream.cut (o : Stream) (a m : ℕ) : B m := fun i => o (a + i)
def Stream.field (o : Stream) (a b i : ℕ) : ℕ := let p := a + b * i / 8
  ((o p).val + 256 * (o (p + 1)).val + 256 ^ 2 * (o (p + 2)).val + 256 ^ 3 * (o (p + 3)).val) / 2 ^ (b * i % 8) % 2 ^ b
def Stream.wide (o : Stream) (a : ℕ) : Wide := fun i => .ofNat _ (o.field a 23 i)
def Stream.wrap (o : Stream) (t a : ℕ) : Wrap t := fun i => (o.field a (bits t) i : ℕ)
def readName (o : Stream) : (x : DrawName G) → x.Ans | .role | .kem => o.cut 0 64 | .nonce | .sig | .m .. => o.cut 0 32
def readDeal (o : Stream) : (x : Deal G) → x.Ans | .opening _ => o.cut 0 48 | .coin | .root | .seed _ => o.cut 0 32
def read (o : Stream) : (x : Point G) → x.Ans
  | .identity _ | .pieceKey .. | .pairKey _ => o.cut 0 32
  | .draw _ _ x => readName o x
  | .dealDraw _ x => readDeal o x
  | .pad _ => fun k => o.cut (32 * k) 32
  | .box .. => o.cut 0 _
  | .rootKey _ => (o.cut 0 32, o.cut 32 32)
  | .rho .. => (o.cut 0 32, o.cut 32 64)
  | .image .. => (o.cut 0 64, fun k => o.wide (64 + 4416 * k))
  | .description _ | .other _ | .run .. | .entry _ | .round .. | .view .. | .pair .. | .tag .. | .give _ | .group .. | .publicValues _
  | .mac .. | .certify .. | .id _ | .piece .. | .coin .. | .dealDigest .. => o.cut 0 64
def reach (G : Setting) (K : ℕ) : ℕ := 100 + 4416 * (pieceSets G).length + 32 * G.width + 192 * bits G.t * (K + 4)

def wrapBytes {t : ℕ} (x : Wrap t) : Bytes := bitPack (bits t) fun i => (x i).val
def wraps {t k : ℕ} (x : Fin k → Wrap t) : Bytes := (List.ofFn x).flatMap wrapBytes
def members {n : ℕ} (S : Finset (Fin n)) (d : S → Dig) : Bytes :=
  (List.finRange n).flatMap fun j => if h : j ∈ S then (d ⟨j, h⟩).bytes else []
def listBytes {ℓ : Line} (l : Open.Digests ℓ) : Bytes := (List.ofFn l).flatMap fun x => x.1.bytes ++ x.2.bytes
variable {ℓ : Line} {W : World ℓ.n} {ρ : Row} {W' : World ρ.n}
def inputOpen : Open.Point ℓ W → Bytes
  | .offer gid i f => frame "rime/open-65/offer" [gid.bytes, le16 (number i), f.bytes]
  | .ns gid i k x => frame "rime/open-65/nonce-seed" [gid.bytes, le16 (number i), le16 k, x.bytes]
  | .cs gid i k x => frame "rime/open-65/coin-seed" [gid.bytes, le16 (number i), le16 k, x.bytes]
  | .handle l => frame "rime/open-65/handle" [listBytes l]
  | .tau gid i u salt S => frame "rime/open-65/token" [gid.bytes, le16 (number i), u.bytes, salt.bytes, le16 (setNo S.1)]
  | .nonce tau k => frame "rime/open-65/nonce" [tau.bytes, le16 k]
  | .cm gid i S sd => frame "rime/open-65/commit" [gid.bytes, le16 (number i), le16 (setNo S.1), sd.bytes]
  | .ct gid mu S pick cms sealed => frame "rime/open-65/session" [gid.bytes, mu, le16 (setNo S.1), pick.bytes, members S.1 cms, wraps sealed]
  | .floor ct i k => frame "rime/open-65/excuse" [ct.bytes, le16 (number i), le16 k]
def readOpen (o : Stream) : (x : Open.Point ℓ W) → x.Ans
  | .ns .. => (o.cut 0 64, o.cut 64 32, o.cut 96 64)
  | .cs .. => (o.cut 0 64, o.cut 64 8)
  | .nonce .. => (o.cut 0 32, o.cut 32 64)
  | .cm .. => (o.cut 0 64, fun k => o.wrap ℓ.t (64 + 192 * bits ℓ.t * k))
  | .floor .. => o.cut 0 8
  | .offer .. | .handle _ | .tau .. | .ct .. => o.cut 0 64
def inputMasked (pre : String) : Masked.Point ρ W' → Bytes
  | .handle r => frame (pre ++ "handle") [r.bytes]
  | .token gid i u salt => frame (pre ++ "token") [gid.bytes, le16 (number i), u.bytes, salt.bytes]
  | .nonce tau k => frame (pre ++ "nonce") [tau.bytes, le16 k]
  | .coin tau X k => frame (pre ++ "coin") [tau.bytes, X.bytes, le16 k]
  | .mask X k => frame (pre ++ "mask") [X.bytes, le16 k]
  | .commit gid i sd => frame (pre ++ "commit") [gid.bytes, le16 (number i), sd.bytes]
  | .session gid mu S cms sealed => frame (pre ++ "session") [gid.bytes, mu, le16 (setNo S.1), members S.1 cms, wraps sealed]
  | .challenges ct cts => frame (pre ++ "challenges") [ct.bytes, (List.ofFn cts).flatten]
def readMasked (o : Stream) : (x : Masked.Point ρ W') → x.Ans
  | .commit .. => (o.cut 0 64, fun k => o.wrap 1 (64 + 192 * bits 1 * k))
  | .handle _ | .token .. | .nonce .. | .coin .. | .mask .. | .session .. | .challenges .. => o.cut 0 64
end Rime.Encoding
