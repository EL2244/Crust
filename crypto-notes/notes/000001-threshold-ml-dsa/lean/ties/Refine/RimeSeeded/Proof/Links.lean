import Refine.RimeSeeded.Proof.Eval
import Refine.Rime.Proof.Arith
import Refine.Rime.Proof.Sets
import Refine.Rime.Proof.SteerBase
import Refine.Rime.Proof.Keycheck.Base
import Refine.Rime.Proof.Accept.Tables
import Refine.Rime.Proof.Frame
import Refine.Gauss.Proof.Shape
/-! # Descriptions, groups and shares of the crate as the model's -/
noncomputable section
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime
open Common hiding fixed
open Rime.Encoding hiding entryBytes publicBytes
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n}

@[step] theorem h_frame [rime.Ext] (nm : String) {row : params.Row} (hr : IsRow row ρ) (tag : Slice U8) (h : bytes tag.val = ascii nm)
    (hl : nm.length ≤ 40) : frame.h row tag ⦃ f => IsFrame f ("rime/flags-65/" ++ nm) [] ∧ f.input.val.length = 64 ⦄ := by
  have hs : params.Suite.set row.suite = ok 65#u8 := by rw [hr.suite, suiteName]; split_ifs <;> rfl
  unfold frame.h
  simp only [hr.form, hs, hr.shaped, Bool.false_eq_true, if_false, bind_tc_ok]
  refine Eq.mpr (congrArg (fun x => x ⦃ _ ⦄) (bind_tc_ok _ _))
    (new_frame "rime/flags-65/" nm _ tag ?_ h (by have : "rime/flags-65/".length = 14 := rfl; omega))
  rw [Array.val_to_slice]; decide
/-- The code's description holds the model's. -/
structure IsDesc (O : Oracles (ρ := ρ.toRow) φ κ) (d : describe.Description) (p : Description (G φ κ)) : Prop where
  (row : IsRow d.row ρ) (names : Names p) (bytes : bytes d.bytes.val = paramsBytes (wire φ κ) p)
  (keys : owned d.keys.val = (parties _).map fun j => B.bytes (n := 2592) (p.keys j)) (pid : dig d.pid = pid O p)
/-- The shape of a piece, and that of a nonce. -/
def PieceShape (s : gauss.Shape) (ρ : Estimates.Row) : Prop :=
  Refine.Gauss.IsShape s (Refine.Gauss.pieceWidths ρ.dist).1 (Refine.Gauss.pieceWidths ρ.dist).2 5 6
def NonceShape (s : gauss.Shape) (ρ : Estimates.Row) : Prop := Refine.Gauss.IsShape s (32 * ρ.V, 1) (ρ.V, 1) 5 6
/-- The group that Check gives. -/
def groupOf (O : Oracles (ρ := ρ.toRow) φ κ) (gid : Dig) (P : Public (G φ κ)) : Group (G φ κ) :=
  ⟨⟨gid, P.rho, O.matrix P.rho, P.img, fun _ => none⟩, P.sid⟩
/-- The part of the code's group that sessions read. -/
structure IsGroup (O : Oracles (ρ := ρ.toRow) φ κ) (p : Description (G φ κ)) (x : group.Group) (g : Group (G φ κ)) : Prop where
  row : IsRow x.row ρ
  pid : dig x.pid = pid O p
  gid : dig x.gid = g.gid
  sid : dig x.sid = g.sid
  a : IsMat x.a g.A
  images : List.Forall₂ (fun v C => IsVq 6 v.val (g.img C)) x.images.val (pieceSets _)
  pk : bytes x.pk.val = g.pk.encode
  set : x.set = .MlDsa65
  expanded : ∃ k, x.«public» = some k ∧ k.set = .MlDsa65 ∧ ∃ tr, Refine.Mldsa.IsPublicOn k g.pk.encode (hat g.A) tr
  tr : bytes x.tr.val = first (O.shake256 g.pk.encode) 64
  steer : IsTable x.steer g.A g.key
  piece : PieceShape x.piece ρ
  nonce : ∃ s, x.nonce.val = [s] ∧ NonceShape s ρ
  trials : ∃ t, x.trials.val = [t] ∧ TrialsAre t ρ.Z
/-- The code's group holds the public values P under the name gid. -/
structure HoldsKey (O : Oracles (ρ := ρ.toRow) φ κ) (p : Description (G φ κ)) (x : group.Group) (gid : Dig) (P : Public (G φ κ)) : Prop where
  group : IsGroup O p x (groupOf O gid P)
  listed : ∀ j, Listed j (P.ids j)
  ids : owned x.ids.val = (parties _).map fun j => digs (P.ids j)
/-- The strings from which a signer draws the noise of its estimates. -/
def noiseAt (O : Oracles (ρ := ρ.toRow) φ κ) (sid : Dig) (a : Held (G φ κ)) (j : Fin ρ.n) : Strings :=
  φ.F.estimating.use (if j = a.i then a.rootKey else a.pairKeys j) (.dither (hs O (.estimate sid)))
/-- What the steps of a session and of a helper read of a share. -/
structure IsShare (O : Oracles (ρ := ρ.toRow) φ κ) (row : params.Row) (sid : Dig) (x : share.Share) (a : Held (G φ κ)) : Prop where
  i : IsParty x.i a.i
  root : key x.key = a.rootKey
  held : ArePieces x.held.val (held a.i)
  seeds : bytes x.seeds.val = flat ((Rime.held a.i).map a.seed)
  pair : ∀ (j : Fin ρ.n) (b : U16), IsParty b j → j ≠ a.i → share.Share.pair x b ⦃ k => key k = a.pairKeys j ⦄
  scaled : ∀ (S : SignerSet (G φ κ)) (s : U16), IsSet s S.1 → a.i ∈ S.1 →
    share.Share.scaled x row s ⦃ y => IsPair (2 ^ 21) y (shareOf a.E a.i S) ⦄
  rest : ∀ (S : SignerSet (G φ κ)) (s : U16), IsSet s S.1 → a.i ∈ S.1 →
    share.Share.rest x row s ⦃ y => IsPair (2 ^ ρ.nb) y (Estimates.Masked.rest a.i a.E (noiseAt O sid a) S) ∧
      keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (Estimates.Masked.rest a.i a.E (noiseAt O sid a) S) = true ⦄
/-- A signer with its group and share. -/
def IsSigner (O : Oracles (ρ := ρ.toRow) φ κ) (p : Description (G φ κ)) (x : session.Signer) (g : Group (G φ κ)) (a : Held (G φ κ)) : Prop :=
  IsGroup O p x.g g ∧ IsShare O x.g.row g.sid x.share a
end Rime.Tie.Seeded
