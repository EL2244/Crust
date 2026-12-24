import Refine.RimeOpen.Proof.LoadModel
import Refine.Rime.Proof.GroupAbs
/-! # Descriptions, groups and shares of the crate as the model's, in the open form -/
noncomputable section
namespace Rime.Tie.OpenTie
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Encoding
open Common hiding fixed
open Rime.Tie (IsVq IsPair IsParty IsMat IsTable ArePieces TrialsAre key dig first)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n}

/-- The code's description holds the model's. -/
structure IsDesc (O : Oracles φ κ) (d : describe.Description) (p : Description (G φ κ)) : Prop where
  (row : IsLine d.row ℓ) (names : Names p) (bytes : bytes d.bytes.val = paramsBytes (wire φ κ) p)
  (keys : owned d.keys.val = (parties _).map fun j => B.bytes (n := 2592) (p.keys j)) (pid : dig d.pid = pid O p)
/-- The shape of a piece, of a nonce at a place, and of the blur. -/
def PieceShape (s : gauss.Shape) (ℓ : Line) : Prop :=
  Refine.Gauss.IsShape s (Refine.Gauss.pieceWidths ℓ.dist).1 (Refine.Gauss.pieceWidths ℓ.dist).2 5 6
def NonceShape (s : gauss.Shape) (P : Place) : Prop := Refine.Gauss.IsShape s (32 * P.V, 1) (P.V, 1) 5 6
def BlurShape (s : gauss.Shape) : Prop := Refine.Gauss.IsShape s (2 ^ 32 - 16, 1) (2 ^ 28, 1) 5 6

/-- The part of the code's group that sessions read. -/
structure IsGroup (O : Oracles φ κ) (p : Description (G φ κ)) (x : group.Group) (g : Group (G φ κ)) : Prop where
  row : IsLine x.row ℓ
  pid : dig x.pid = pid O p
  gid : dig x.gid = g.gid
  a : IsMat x.a g.A
  images : List.Forall₂ (fun v C => IsVq 6 v.val (g.img C)) x.images.val (pieceSets _)
  pk : bytes x.pk.val = g.pk.encode
  set : x.set = .MlDsa65
  expanded : ∃ k, x.«public» = some k ∧ k.set = .MlDsa65 ∧ ∃ tr, Refine.Mldsa.IsPublicOn k g.pk.encode (hat g.A) tr
  tr : bytes x.tr.val = first (O.shake256 g.pk.encode) 64
  steer : IsTable x.steer g.A g.key
  piece : PieceShape x.piece ℓ
  nonce : List.Forall₂ NonceShape x.nonce.val ℓ.places
  trials : List.Forall₂ (fun t P => TrialsAre t P.Z) x.trials.val ℓ.places
  blur : ∃ s, x.blur.val = [s] ∧ BlurShape s
  vs : ∀ j : Fin ℓ.n, ∃ (e : alloc.vec.Vec U8) (v : B 2592), x.ids.val[j.val]? = some e ∧ g.vs j = some v ∧
    64 ≤ e.val.length ∧ (bytes e.val).drop 64 = v.bytes
/-- The code's group holds the public values P under the name gid. -/
structure HoldsKey (O : Oracles φ κ) (p : Description (G φ κ)) (x : group.Group) (gid : Dig) (P : Public (G φ κ)) : Prop where
  group : IsGroup O p x (groupOf O gid P)
  sid : dig x.sid = P.sid
  listed : ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2
  ids : owned x.ids.val = (parties _).map fun j => (P.ids j).1.bytes ++ ((P.ids j).2.2.elim [] fun vk => B.bytes (n := 2592) vk)
theorem HoldsKey.gid {O : Oracles φ κ} {p x gid P} (h : HoldsKey O p x gid P) : dig x.gid = gid := h.group.gid

/-- The code's share holds the model's, which passed the key check at its place in each signer set. -/
structure IsShare (x : share.Share) (a : Held (G φ κ)) : Prop where
  i : IsParty x.i a.i
  root : key x.key = a.rootKey
  session : key x.session = a.ks
  pairs : x.pairs.val = []
  held : ArePieces x.held.val (held a.i)
  pieces : List.Forall₂ (fun e C => IsPair (2 ^ 21) e (a.E C)) x.pieces.val (Rime.held a.i)
  estimates : x.estimates.val = []
  short : ∀ S : SignerSet (G φ κ), a.i ∈ S.1 → (G φ κ).check a.i S.1 (shareOf a.E a.i S) = true
/-- A signer with its group and share. -/
def IsSigner (O : Oracles φ κ) (p : Description (G φ κ)) (x : session.Signer) (g : Group (G φ κ)) (a : Held (G φ κ)) : Prop :=
  IsGroup O p x.g g ∧ IsShare x.share a
end Rime.Tie.OpenTie
