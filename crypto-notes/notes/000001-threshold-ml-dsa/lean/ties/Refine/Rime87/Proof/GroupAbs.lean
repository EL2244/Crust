import Refine.Rime87.Statement.Calls
import Refine.Rime87.Proof.Arith
import Refine.Rime87.Proof.LoadModel
import Refine.Rime87.Proof.Sets
import Refine.Rime87.Proof.SteerBase
import Refine.Rime87.Proof.Keycheck.Base
import Refine.Rime87.Proof.Gauss
/-! # Descriptions, groups and shares of the crate as the model's -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Result Rust rime Rime.Mldsa87.Encoding
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n}

/-- The code's description holds the model's. -/
structure IsDesc (O : Oracles φ κ) (d : describe.Description) (p : Description (G φ κ)) : Prop where
  (row : IsRow d.row ρ) (names : Names p) (bytes : bytes d.bytes.val = paramsBytes (wire φ κ) p)
  (keys : owned d.keys.val = (parties _).map fun j => B.bytes (n := 2592) (p.keys j)) (pid : dig d.pid = pid O p)
/-- The shape of a piece, and that of a nonce. -/
def PieceShape (s : gauss.Shape) (ρ : Row) : Prop :=
  Refine.Gauss.IsShape s (pieceWidths ρ.dist).1 (pieceWidths ρ.dist).2 7 8
def NonceShape (s : gauss.Shape) (ρ : Row) : Prop := Refine.Gauss.IsShape s (32 * ρ.V, 1) (ρ.V, 1) 7 8

/-- The part of the code's group that sessions read. -/
structure IsGroup (O : Oracles φ κ) (p : Description (G φ κ)) (x : group.Group) (g : Group (G φ κ)) : Prop where
  row : IsRow x.row ρ
  pid : dig x.pid = pid O p
  gid : dig x.gid = g.gid
  a : IsMat x.a g.A
  images : List.Forall₂ (fun v C => IsVq 8 v.val (g.img C)) x.images.val (pieceSets _)
  pk : bytes x.pk.val = g.pk.encode
  set : x.set = .MlDsa87
  expanded : ∃ k, x.«public» = some k ∧ k.set = .MlDsa87 ∧ ∃ tr, Refine.Mldsa.IsPublicOn k g.pk.encode (hat g.A) tr
  tr : bytes x.tr.val = first (O.shake256 g.pk.encode) 64
  steer : IsTable x.steer g.A g.key
  piece : PieceShape x.piece ρ
  nonce : ∃ s, x.nonce.val = [s] ∧ NonceShape s ρ
  trials : ∃ t, x.trials.val = [t] ∧ TrialsAre t ρ.Z
/-- The code's group holds the public values P under the name gid. -/
structure HoldsKey (O : Oracles φ κ) (p : Description (G φ κ)) (x : group.Group) (gid : Dig) (P : Public (G φ κ)) : Prop where
  group : IsGroup O p x (groupOf O gid P)
  sid : dig x.sid = P.sid
  listed : ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2
  ids : owned x.ids.val = (parties _).map fun j => (P.ids j).1.bytes ++ digs (P.ids j).2.1
theorem HoldsKey.gid {O : Oracles φ κ} {p x gid P} (h : HoldsKey O p x gid P) : dig x.gid = gid := h.group.gid

/-- The code's share holds the model's, which passed the key check in each signer set. -/
structure IsShare (x : share.Share) (a : Held (G φ κ)) : Prop where
  i : IsParty x.i a.i
  root : key x.key = a.rootKey
  pairs : x.pairs.val.map (fun y => (y.1.val, key y.2)) = (others a.i).map fun j => (number j, a.pairKeys j)
  held : ArePieces x.held.val (held a.i)
  pieces : List.Forall₂ (fun e C => IsPair (2 ^ 12) e (a.E C)) x.pieces.val (Mldsa87.held a.i)
  estimates : x.estimates.val = []
  short : ∀ S : SignerSet (G φ κ), a.i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (shareOf a.E a.i S) = true
/-- A signer with its group and share. -/
def IsSigner (O : Oracles φ κ) (p : Description (G φ κ)) (x : session.Signer) (g : Group (G φ κ)) (a : Held (G φ κ)) : Prop :=
  IsGroup O p x.g g ∧ IsShare x.share a
end Rime.Mldsa87.MaskedForm.Tie
