import Moulin.Proof.Gauss.Game
open Common
noncomputable section
namespace Shared.Gauss.Copy
open Finset
variable {G : Setting}

def le16 (x : ℕ) : Bytes := [.ofNat 256 x, .ofNat 256 (x / 256)]
def le64 (x : ℕ) : Bytes := (List.range 8).map fun j => .ofNat 256 (x / 256 ^ j)
def setNo {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, 2 ^ i.val
def frame (head : String) (parts : List Bytes) : Bytes :=
  ascii head ++ List.replicate (64 - head.length) 0 ++ parts.flatMap fun x => le64 x.length ++ x
structure Wire (G : Setting) where
  (suite : Fin 256) (pre : String) (vk : G.W.L.VK → Bytes) (ek : G.W.K.EK → Bytes) (ct : G.W.K.CT → Bytes)
variable (w : Wire G)
def digs (l : List Dig) : Bytes := l.flatMap B.bytes
def wide (x : Wide) : Bytes := bitPack 23 fun i => (x i).val
def paramsBytes (p : Params G) : Bytes := 1 :: le16 1 ++ le16 G.n ++ le16 G.t ++ [1, w.suite] ++
  .ofNat 256 p.label.length :: p.label ++ (seats G).flatMap fun j => w.vk (p.vk j)
def idsBytes (kid : Dig) (ids : List Dig) (vs : Option G.W.L.VK) : Bytes := kid.bytes ++ digs ids ++ vs.elim [] w.vk
def entryBytes : Entry G → Bytes
  | .one e => e.nonce.bytes ++ e.coin.bytes ++ digs e.deals
  | .two e => w.ek e.ek ++ e.coin.bytes
  | .three e => digs e.tags ++ idsBytes w e.kid e.ids e.vs ++ e.img.elim [] fun x => x.1.bytes ++ x.2.flatMap wide
  | .four si => si.elim [] B.bytes
def publicBytes (P : Public G) : Bytes := P.rho.bytes ++ P.sid.bytes ++
  ((seats G).flatMap fun j => idsBytes w (P.ids j).1 (P.ids j).2.1 (P.ids j).2.2) ++ (parts G).flatMap fun C => wide (Wide.of (P.img C))
def boxBytes (b : Box) : Bytes := b.1 ++ b.2.bytes
def nameParts : Name G → List Bytes
  | .nonce => [ascii "nonce"] | .role => [ascii "role"] | .kem => [ascii "kem"] | .sig => [ascii "sig"]
  | .m j ek => [ascii "m", le16 j, w.ek ek]
def dealParts : Deal G → List Bytes
  | .coin => [ascii "coin", le16 0] | .root => [ascii "root", le16 0] | .seed C => [ascii "seed", le16 (setNo C.1)]
  | .si V => [ascii "seal", V.bytes]
def input : Pt G → Bytes
  | .host seed => frame "keysetup/1/host" [seed.bytes]
  | .params p => frame "keysetup/1/params" [paramsBytes w p]
  | .other x => x
  | .run seed V r => frame "keysetup/1/run" [seed.bytes, V.bytes, r.bytes]
  | .draw sigma V x => frame "keysetup/1/draw" (sigma.bytes :: V.bytes :: nameParts w x)
  | .entry e => frame "keysetup/1/entry" [entryBytes w e]
  | .flight V k j e => frame "keysetup/1/flight" [V.bytes, le16 k, le16 j, e.bytes]
  | .view V k es common => frame "keysetup/1/view" [V.bytes, le16 k, digs es, common]
  | .pair key V i j ct => frame "keysetup/1/pair" [key.bytes, V.bytes, le16 i, le16 j, w.ct ct]
  | .pad p => frame "keysetup/1/pad" [p.bytes]
  | .tag p x => frame "keysetup/1/tag" [p.bytes, flat x]
  | .give p => frame "keysetup/1/give" [p.bytes]
  | .group pid V pub => frame "keysetup/1/group" [pid.bytes, V.bytes, pub.bytes]
  | .pub P => frame "keysetup/1/public" [publicBytes w P]
  | .mac seed gid i secret => frame "keysetup/1/mac" [seed.bytes, gid.bytes, le16 i, secret]
  | .box seed mac => frame "keysetup/1/box" [seed.bytes, mac.bytes]
  | .sealed gid j b => frame "keysetup/1/seal" [gid.bytes, le16 j, boxBytes b]
  | .id sid => frame (w.pre ++ "id") [sid.bytes]
  | .piece sid C r => frame (w.pre ++ "piece") [sid.bytes, le16 (setNo C.1), [.ofNat 256 r]]
  | .pieceKey seed sid C => frame (w.pre ++ "piece/key") [seed.bytes, sid.bytes, le16 (setNo C.1)]
  | .deal rs x => frame (w.pre ++ "dkg/draw") (rs.bytes :: dealParts x)
  | .rootKey root => frame (w.pre ++ "root/key") [root.bytes]
  | .coin pid i c => frame (w.pre ++ "dkg/coin") [pid.bytes, le16 (num i), c.bytes]
  | .dealt pid i j x => frame (w.pre ++ "dkg/deal") [pid.bytes, le16 (num i), le16 (num j), flat x]
  | .rho V coins => frame (w.pre ++ "dkg/rho") [V.bytes, flat (List.ofFn coins)]
  | .pairKey p => frame (w.pre ++ "dkg/pairkey") [p.bytes]
  | .image V i si => frame (w.pre ++ "dkg/image") [V.bytes, le16 (num i), si.bytes]
abbrev Stream := ℕ → Fin 256

end Shared.Gauss.Copy
