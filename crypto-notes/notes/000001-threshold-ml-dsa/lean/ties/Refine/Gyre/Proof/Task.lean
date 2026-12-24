import Gyre.Party.Statement.Stored
import Refine.Gyre.Proof.Defs
import Refine.Gyre.Proof.Wire
import Refine.Gyre.Proof.Poly
import Refine.Gyre.Proof.Extension
import Refine.Gyre.Proof.Parts
import Refine.Gyre.Proof.Keys
import Refine.Mldsa.Proof.Verify
import Refine.Mldsa.Proof.Sign
import Refine.Mldsa.Proof.Keys
import Rust.Gyre.Funs.Task
/-! # task.rs: records, tasks, stored shares and identity keys -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre Classical
set_option linter.unusedSectionVars false

variable [X : Ext] {O : Party.Oracles}

/-- The number of a kind, as its discriminant. -/
def kindIdx : task.Kind → ℕ | .Keygen => 0 | .Sign => 1 | .Reshare => 2
theorem kind_eq (a b : task.Kind) : task.Kind.Insts.CoreCmpPartialEqKind.eq a b = .ok (decide (kindIdx a = kindIdx b)) := by
  cases a <;> cases b <;> simp [task.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, task.Kind.read_discriminant, kindIdx]
theorem kind_ne (a b : task.Kind) : core.cmp.PartialEq.ne.trait_default task.Kind.Insts.CoreCmpPartialEqKind a b =
    .ok (!decide (kindIdx a = kindIdx b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, kind_eq]

/-! ## The calls of hash.rs and ext.rs, by their answers -/
section Calls
variable (hA : Answers O)
include hA
@[step] theorem digest_spec (k : U8) (b : Slice U8) : hash.digest k b ⦃ r => bytes r.val = O.digest k.val (bytes b.val) ⦄ :=
  hA.digest k b
@[step] theorem sign_coins_spec (k : Array U8 32#usize) (d : Array U8 64#usize) (f y : Array U8 64#usize) :
    hash.sign_coins k d f y ⦃ r => bytes r.val = O.signCoins (bytes k.val) (bytes d.val) (bytes f.val) (bytes y.val) ⦄ :=
  hA.signCoins k d f y
@[step] theorem kem_bytes_spec : ext.KEM_BYTES ⦃ n => n.val = 1568 ⦄ := by
  show X.ext_KEM_BYTES ⦃ n => n.val = 1568 ⦄; rw [hA.kemBytes]; simp
@[step] theorem view_spec (v : Array U8 64#usize) (k : U8) (b : Slice U8) :
    hash.view v k b ⦃ r => bytes r.val = O.view (bytes v.val) k.val (bytes b.val) ⦄ := hA.view v k b
@[step] theorem hash_challenge_spec (v : Array U8 64#usize) : hash.challenge v ⦃ r => ExtIs r (O.challenge (bytes v.val)) ⦄ :=
  hA.challenge v
@[step] theorem link_kem_seed_spec (l : Array U8 64#usize) :
    hash.link_kem_seed l ⦃ r => bytes r.val = O.linkKemSeed (bytes l.val) ⦄ := hA.linkKemSeed l
@[step] theorem link_coins_spec (l d : Array U8 64#usize) :
    hash.link_coins l d ⦃ r => bytes r.val = O.linkCoins (bytes l.val) (bytes d.val) ⦄ := hA.linkCoins l d
@[step] theorem dealt_key_spec (k : Array U8 32#usize) (s : Array U8 64#usize) (i l : U32) :
    hash.dealt_key k s i l ⦃ r => bytes r.val = O.dealtKey (bytes k.val) (bytes s.val) i.val l.val ⦄ := hA.dealtKey k s i l
@[step] theorem key_name_hash_spec (k : Array U8 32#usize) (s : Array U8 64#usize) (i l : U32) :
    hash.key_name k s i l ⦃ r => bytes r.val = O.keyName (bytes k.val) (bytes s.val) i.val l.val ⦄ := hA.keyName k s i l
@[step] theorem spare_coins_spec (k : Array U8 32#usize) (s : Array U8 64#usize) (i l : U32) :
    hash.spare_coins k s i l ⦃ r => bytes r.val = O.spareCoins (bytes k.val) (bytes s.val) i.val l.val ⦄ := hA.spareCoins k s i l
@[step] theorem pad_half_spec (k : Array U8 32#usize) (s : Array U8 64#usize) (i l : U32) :
    hash.pad_half k s i l ⦃ r => bytes r.val = O.padHalf (bytes k.val) (bytes s.val) i.val l.val ⦄ := hA.padHalf k s i l
@[step] theorem tag_key_spec (k : Array U8 32#usize) (s : Array U8 64#usize) (i l : U32) :
    hash.tag_key k s i l ⦃ r => bytes r.val = O.tagKey (bytes k.val) (bytes s.val) i.val l.val ⦄ := hA.tagKey k s i l
@[step] theorem key_mask_spec (k : Array U8 32#usize) (c : Slice U8) (s : Array U8 64#usize) (i l : U32) (n : Array U8 64#usize) :
    hash.key_mask k c s i l n ⦃ r =>
      bytes r.val = O.keyMask false (bytes k.val) (bytes s.val) i.val l.val (bytes n.val) (bytes c.val) ⦄ := hA.keyMask k c s i l n
@[step] theorem spare_mask_spec (k : Array U8 32#usize) (c : Slice U8) (s : Array U8 64#usize) (i l : U32) (n : Array U8 64#usize) :
    hash.spare_mask k c s i l n ⦃ r =>
      bytes r.val = O.keyMask true (bytes k.val) (bytes s.val) i.val l.val (bytes n.val) (bytes c.val) ⦄ := hA.spareMask k c s i l n
@[step] theorem tag_spec (k : Array U8 32#usize) (s : Array U8 64#usize) (i l : U32) (y : Array U8 64#usize) :
    hash.tag k s i l y ⦃ r => bytes r.val = O.tag (bytes k.val) (bytes s.val) i.val l.val (bytes y.val) ⦄ := hA.tag k s i l y
@[step] theorem points_spec (k : Array U8 32#usize) (s : Array U8 64#usize) (i l : U32) (n : Usize) (hn : n.val ≤ 2 ^ 25) :
    hash.points k s i l n ⦃ r => Streams r n.val (O.points (bytes k.val) (bytes s.val) i.val l.val) ⦄ := hA.points k s i l n hn
@[step] theorem pads_spec (k : Array U8 32#usize) (s : Array U8 64#usize) (i l : U32) (y : Array U8 64#usize) (b : U32) (n : Usize)
    (hn : n.val ≤ 2 ^ 25) :
    hash.pads k s i l y b n ⦃ r => Streams r n.val (O.pads (bytes k.val) (bytes s.val) i.val l.val (bytes y.val) b.val) ⦄ :=
  hA.pads k s i l y b n hn
@[step] theorem kem_key_spec (s : Array U8 64#usize) :
    ext.kem_key s ⦃ r => bytes r.val = O.kemKey (bytes s.val) ∧ r.val.length = 1568 ⦄ := hA.kemKey s
@[step] theorem valid_key_spec (k : Slice U8) : ext.valid_key k ⦃ r => r = true ↔ O.validKey (bytes k.val) ⦄ := hA.validKey k
@[step] theorem encapsulate_spec (k : Slice U8) (c : Array U8 32#usize) :
    ext.encapsulate k c ⦃ r => r.map (fun a => (bytes a.1.val, bytes a.2.val)) = O.encapsulate (bytes k.val) (bytes c.val) ∧
      ∀ a ∈ r, a.1.val.length = 1568 ⦄ := hA.encapsulate k c
@[step] theorem decapsulate_spec (s : Array U8 64#usize) (c : Slice U8) :
    ext.decapsulate s c ⦃ r => r.map (bytes ·.val) = O.decapsulate (bytes s.val) (bytes c.val) ⦄ := hA.decapsulate s c
end Calls

/-! ## The constant strings -/
theorem hello_bytes : bytes message.HELLO.val = Party.text "gyre/hello" := by unfold message.HELLO; rfl
theorem link_bytes : bytes message.LINK.val = Party.text "gyre/link" := by unfold message.LINK; rfl
theorem objection_bytes : bytes message.OBJECTION.val = Party.text "gyre/objection" := by unfold message.OBJECTION; rfl
theorem header_bytes : bytes message.HEADER.val = Party.text "gyre/header" := by unfold message.HEADER; rfl
theorem given_bytes : bytes message.GIVEN.val = Party.text "gyre/given" := by unfold message.GIVEN; rfl
theorem approval_bytes : bytes message.APPROVAL.val = Party.text "gyre/approval" := by unfold message.APPROVAL; rfl
theorem certificate_bytes : bytes message.CERTIFICATE.val = Party.text "gyre/certificate" := by unfold message.CERTIFICATE; rfl
theorem statement_bytes : bytes message.STATEMENT.val = Party.text "gyre/statement" := by unfold message.STATEMENT; rfl
theorem stored_bytes : bytes message.STORED.val = Party.text "gyre/stored" := by unfold message.STORED; rfl

/-! ## The kinds of digests -/
@[simp] theorem of_dealing_val : message.OF_DEALING.val = 15 := by unfold message.OF_DEALING; rfl
@[simp] theorem of_parcel_val : message.OF_PARCEL.val = 16 := by unfold message.OF_PARCEL; rfl
@[simp] theorem of_statement_val : message.OF_STATEMENT.val = 17 := by unfold message.OF_STATEMENT; rfl
@[simp] theorem of_group_val : message.OF_GROUP.val = 18 := by unfold message.OF_GROUP; rfl
@[simp] theorem of_body_val : message.OF_BODY.val = 19 := by unfold message.OF_BODY; rfl
@[simp] theorem of_purpose_val : message.OF_PURPOSE.val = 1 := by unfold message.OF_PURPOSE; rfl
@[simp] theorem of_record_val : message.OF_RECORD.val = 2 := by unfold message.OF_RECORD; rfl
@[simp] theorem of_link_val : message.OF_LINK.val = 3 := by unfold message.OF_LINK; rfl
@[simp] theorem of_key_val : message.OF_KEY.val = 4 := by unfold message.OF_KEY; rfl
@[simp] theorem of_sharing_val : message.OF_SHARING.val = 5 := by unfold message.OF_SHARING; rfl
@[simp] theorem of_certificate_val : message.OF_CERTIFICATE.val = 6 := by unfold message.OF_CERTIFICATE; rfl
@[simp] theorem of_stored_val : message.OF_STORED.val = 26 := by unfold message.OF_STORED; rfl
@[simp] theorem of_task_val : message.OF_TASK.val = 7 := by unfold message.OF_TASK; rfl
@[simp] theorem of_matrix_val : message.OF_MATRIX.val = 8 := by unfold message.OF_MATRIX; rfl
@[simp] theorem of_link_key_val : message.OF_LINK_KEY.val = 9 := by unfold message.OF_LINK_KEY; rfl
@[simp] theorem of_identity_val : message.OF_IDENTITY.val = 10 := by unfold message.OF_IDENTITY; rfl
@[simp] theorem of_objection_val : message.OF_OBJECTION.val = 11 := by unfold message.OF_OBJECTION; rfl
@[simp] theorem of_hello_val : message.OF_HELLO.val = 12 := by unfold message.OF_HELLO; rfl
@[simp] theorem of_batch_val : message.OF_BATCH.val = 13 := by unfold message.OF_BATCH; rfl
@[simp] theorem of_header_val : message.OF_HEADER.val = 14 := by unfold message.OF_HEADER; rfl
@[simp] theorem of_request_val : message.OF_REQUEST.val = 20 := by unfold message.OF_REQUEST; rfl
@[simp] theorem of_approval_val : message.OF_APPROVAL.val = 21 := by unfold message.OF_APPROVAL; rfl
@[simp] theorem of_given_val : message.OF_GIVEN.val = 22 := by unfold message.OF_GIVEN; rfl
@[simp] theorem of_gift_val : message.OF_GIFT.val = 23 := by unfold message.OF_GIFT; rfl
@[simp] theorem of_reply_val : message.OF_REPLY.val = 24 := by unfold message.OF_REPLY; rfl

/-! ## Lists of bytes -/
/-- A loop that appends the bytes `g k` at the turn `k`. -/
theorem append_loop (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (g : ℕ → Bytes) (c : ℕ) (n : Usize) (s : alloc.vec.Vec U8) (hc : ∀ k < n.val, (g k).length ≤ c)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec U8), i.val < n.val → nextOf it = .ok (some i, it') →
      x.val.length ≤ s.val.length + i.val * c → body (it, x) ⦃ r => ∃ x', r = .cont (it', x') ∧ bytes x'.val = bytes x.val ++ g i.val ⦄)
    (hd : ∀ it it' x, nextOf it = .ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => bytes r.val = bytes s.val ++ (List.range n.val).flatMap g ∧
      r.val.length ≤ s.val.length + n.val * c ⦄ := by
  refine index_loop body (fun k x => bytes x.val = bytes s.val ++ (List.range k).flatMap g ∧ x.val.length ≤ s.val.length + k * c)
    _ _ _ s (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' x hi e h2) ?_
    rintro _ ⟨x', rfl, h⟩
    refine ⟨_, rfl, by rw [h, h1, List.range_succ, List.flatMap_append, List.append_assoc]; simp, ?_⟩
    have := congrArg List.length h
    have := hc _ hi
    simp only [bytes_length, List.length_append] at *
    rw [Nat.succ_mul]; omega
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ e => ⟨x, e, h⟩
theorem flatMap_getD {α β : Type} (l : List α) (d : α) (f : α → List β) :
    (List.range l.length).flatMap (fun k => f (l.getD k d)) = l.flatMap f := by
  have : (List.range l.length).map (l.getD · d) = l :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getD_eq_getElem?_getD, h2]
  conv_rhs => rw [← this, List.flatMap_map]
theorem cast8 {ty : UScalarTy} (x : UScalar ty) : byte (UScalar.cast .U8 x) = Party.byte x.val :=
  Fin.ext (by simp [byte, Party.byte, UScalar.cast_val_eq])
theorem strings_getD (l : alloc.vec.Vec (alloc.vec.Vec U8)) {k : ℕ} (hk : k < l.val.length) :
    (strings l).getD k [] = bytes (l.val[k]).val := by
  simp [strings, List.getD_eq_getElem?_getD, hk]
theorem vec_eq (a b : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = .ok (decide (a.val = b.val)) :=
  Eq.trans (b := core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.deref b.deref)
    (by simp [alloc.vec.partial_eq.PartialEqVec.eq, core.slice.cmp.PartialEqSlice.eq, UScalar.eq_equiv]) (by simpa using slice_eq a.deref b.deref)
theorem cut_slice (l : List U8) (i n : ℕ) : bytes (List.slice i (i + n) l) = Party.cut (bytes l) i n := by
  simp [List.slice, Party.cut, bytes, List.map_take, List.map_drop]
theorem nodup_iff {α : Type} (l : List α) (d : α) : l.Nodup ↔ ∀ i < l.length, ∀ j < i, l.getD i d ≠ l.getD j d := by
  rw [List.nodup_iff_injective_getElem]
  refine ⟨fun h i hi j hj e => ?_, fun h i j e => ?_⟩
  · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hj.trans hi)] at e
    have := congrArg Fin.val (@h ⟨i, hi⟩ ⟨j, hj.trans hi⟩ e)
    simp at this; omega
  · rcases lt_trichotomy i.val j.val with c | c | c
    · exact absurd (by rw [List.getD_eq_getElem _ _ j.2, List.getD_eq_getElem _ _ i.2]; exact e.symm) (h j j.2 i c)
    · exact Fin.ext c
    · exact absurd (by rw [List.getD_eq_getElem _ _ j.2, List.getD_eq_getElem _ _ i.2]; exact e) (h i i.2 j c)
theorem array_bytes {N : Usize} {a b : Array U8 N} : bytes a.val = bytes b.val ↔ a = b :=
  ⟨fun h => Aeneas.Std.Array.ext _ _ (bytes_inj.1 h), fun h => by rw [h]⟩
theorem hcast8 {x : Isize} {k : ℕ} (h : x.val = k) : byte (IScalar.hcast .U8 x) = Party.byte k :=
  Fin.ext (by simp only [byte, Party.byte, IScalar.hcast_val_eq, h, Fin.val_ofNat, UScalarTy.numBits]; omega)

/-! ## Records -/
/-- Entry `i` of the record exists. -/
def Entry (c : task.Committee) (i : ℕ) : Prop := 1 ≤ i ∧ i ≤ c.keys.val.length
/-- The counts are in range and the entries have their lengths, as in a valid record. -/
structure Keyed (c : task.Committee) : Prop where
  (size : c.links.val.length = c.keys.val.length) (few : c.keys.val.length ≤ 128)
  (keys : ∀ k ∈ c.keys.val, k.val.length = 2592) (links : ∀ l ∈ c.links.val, l.val.length = 6195)
  (range : 1 ≤ c.f.val ∧ 2 * c.f.val + 1 ≤ c.t.val ∧ c.t.val ≤ c.keys.val.length)

@[step] theorem committee_signed_spec (c : task.Committee) (party : U32) (purpose : Slice U8) (what : Array U8 64#usize)
    (sig : Slice U8) (hi : Entry c party.val) (hA : Answers O) :
    task.Committee.signed c party purpose what sig ⦃ b => b = true ↔
      O.verify ((strings c.keys).getD (party.val - 1) []) (bytes purpose.val) (bytes what.val) (bytes sig.val) ⦄ := by
  obtain ⟨h1, h2⟩ := hi
  unfold task.Committee.signed
  step*
  have e : i1.val = party.val - 1 := by rw [i1_post, i_post]; simp
  rw [b_post, hA.verify, s1_post, v_post]
  simp only [strings, List.getD_eq_getElem?_getD, List.getElem?_map, ← e, alloc.vec.Vec.deref]
  rw [List.getElem?_eq_getElem (by omega)]
  simp only [Slice.from_val, Option.map_some, Option.getD_some, to_slice_val]
  rfl
@[step] theorem link_bytes_spec (hA : Answers O) : transport.LINK_BYTES ⦃ n => n.val = 6195 ⦄ := by
  unfold transport.LINK_BYTES
  have sb : task.ID_SIG_BYTES.val = 4627 := by unfold task.ID_SIG_BYTES; rfl
  step*
theorem has_link_spec (c : task.Committee) (party : U32) (hA : Answers O) : task.Committee.has_link c party ⦃ b =>
    b = true ↔ 1 ≤ party.val ∧ ((committee c).links.getD (party.val - 1) []).length = 6195 ⦄ := by
  unfold task.Committee.has_link
  step as ⟨i, hi⟩
  have ei : i.val = party.val := by rw [hi]; simp
  split <;> rename_i h1
  swap
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd h.1 (by scalar_tac)⟩
  split <;> rename_i h2
  swap
  · refine (spec_ok _).2 ⟨nofun, fun h => ?_⟩
    rw [List.getD_eq_default _ _ (by simp only [committee, strings, List.length_map]; scalar_tac)] at h
    exact absurd h.2 (by decide)
  step as ⟨j, hj⟩
  have ej : j.val = party.val - 1 := by omega
  have hl : party.val - 1 < c.links.val.length := by scalar_tac
  step as ⟨v, hv⟩
  have ev : v = c.links.val[party.val - 1] := by simp only [hv, ej]
  refine spec_bind (link_bytes_spec hA) fun n en => (spec_ok _).2 ?_
  rw [show (committee c).links.getD (party.val - 1) [] = _ from strings_getD _ hl, bytes_length, ← ev]
  exact ⟨fun h => ⟨by scalar_tac, by scalar_tac⟩, fun h => by scalar_tac⟩
theorem link_key_total (c : task.Committee) (party : U32) (hA : Answers O) : task.Committee.link_key c party ⦃ s => bytes s.val =
    if 1 ≤ party.val ∧ ((committee c).links.getD (party.val - 1) []).length = 6195 then (committee c).linkKey party.val else [] ⦄ := by
  unfold task.Committee.link_key
  refine spec_bind (has_link_spec c party hA) fun b eb => ?_
  split <;> rename_i h
  swap
  · rw [if_neg fun g => h (eb.2 g)]
    step as ⟨s, hs⟩
    simp [hs, bytes, List.slice]
  obtain ⟨h1, h2⟩ := eb.1 h
  rw [if_pos ⟨h1, h2⟩]
  have hl : party.val - 1 < c.links.val.length := by
    by_contra g
    rw [List.getD_eq_default _ _ (by simp only [committee, strings, List.length_map]; omega)] at h2
    exact absurd h2 (by decide)
  rw [show (committee c).links.getD (party.val - 1) [] = _ from strings_getD _ hl, bytes_length] at h2
  step as ⟨i, hi⟩
  have ei : i.val = party.val := by rw [hi]; simp
  step as ⟨j, hj⟩
  have ej : j.val = party.val - 1 := by omega
  step as ⟨v, hv⟩
  step as ⟨n, hn⟩
  have ev : v = c.links.val[party.val - 1] := by simp only [hv, ej]
  step as ⟨s, hs, hs1⟩
  simp only [committee, Party.Committee.linkKey, strings]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some, ← ev, hs, hn,
    List.slice, List.drop_zero, Nat.sub_zero, bytes_take]
theorem link_key_at (c : task.Committee) (party : U32) (h1 : 1 ≤ party.val) (hl : party.val - 1 < c.links.val.length)
    (hk : (c.links.val[party.val - 1]).val.length = 6195) (hA : Answers O) :
    task.Committee.link_key c party ⦃ s => bytes s.val = (committee c).linkKey party.val ∧ s.val.length = 1568 ⦄ := by
  have e : ((committee c).links.getD (party.val - 1) []).length = 6195 := by
    rw [show (committee c).links.getD (party.val - 1) [] = _ from strings_getD _ hl, bytes_length, hk]
  refine spec_mono (link_key_total c party hA) fun s hs => ?_
  rw [if_pos ⟨h1, e⟩] at hs
  exact ⟨hs, by rw [← bytes_length, hs, Party.Committee.linkKey, List.length_take, e]; rfl⟩
@[step] theorem committee_link_key_spec (c : task.Committee) (party : U32) (hi : Entry c party.val) (hk : Keyed c) (hA : Answers O) :
    task.Committee.link_key c party ⦃ s => bytes s.val = (committee c).linkKey party.val ∧ s.val.length = 1568 ⦄ :=
  have hl : party.val - 1 < c.links.val.length := by have := hi.1; have := hi.2; have := hk.size; omega
  link_key_at c party hi.1 hl (hk.links _ (List.getElem_mem hl)) hA
@[step] theorem committee_parties_spec (c : task.Committee) (hs : Small c) :
    task.Committee.parties c ⦃ l => nats l.val = (committee c).all ⦄ := by
  unfold task.Committee.parties
  have := hs.1
  step*
  rw [l_post]; simp [committee, Party.Committee.all, strings]
@[step] theorem committee_joined_spec (c : task.Committee) (hs : Small c) (hA : Answers O) :
    task.Committee.joined c ⦃ d => bytes d.val = (committee c).purpose O ⦄ := by
  unfold task.Committee.joined
  have big := @usize_big
  step as ⟨s, es⟩; step as ⟨b0, e0⟩; step as ⟨s1, es1⟩
  step as ⟨b1, e1⟩
  have l0 : b1.val.length = 96 := by rw [e1, e0, es, es1]; simp
  step as ⟨sp, esp⟩; step as ⟨bp, ep⟩
  step as ⟨i, ei⟩; step as ⟨i1, ei1⟩; step as ⟨i3, ei3⟩; step as ⟨s2, es2⟩
  have l1 : bp.val.length = 160 := by rw [ep, esp, e1, e0, es, es1]; simp
  have l2 : s2.val = [i, i1, i3] := by rw [es2]; rfl
  step as ⟨b2, e2⟩
  have key : task.Committee.joined_loop ⟨0#usize, c.keys.len⟩ c.keys b2 ⦃ r => bytes r.val = bytes b2.val ++ (strings c.keys).flatten ⦄ := by
    unfold task.Committee.joined_loop
    refine index_loop _ (fun k (x : alloc.vec.Vec U8) => bytes x.val = bytes b2.val ++ ((strings c.keys).take k).flatten) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · intro k it it' x hk e h
      have hk : k.val < c.keys.val.length := by simpa using hk
      have hk' : k.val < (strings c.keys).length := by simpa [strings] using hk
      have nx : ((strings c.keys).take (k.val + 1)).flatten = ((strings c.keys).take k.val).flatten ++ bytes (c.keys.val[k.val]).val := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk']; simp [strings]
      have le : ((strings c.keys).take (k.val + 1)).flatten.length ≤ (strings c.keys).flatten.length :=
        ((List.take_sublist _ _).flatten).length_le
      have lx := congrArg List.length h
      have := hs.2
      rw [nx] at le
      simp only [List.length_append, bytes_length, e2, l1, l2, List.length_cons, List.length_nil] at lx le
      simp only [task.Committee.joined_loop.body, e, bind_tc_ok]
      step as ⟨v, ev⟩
      step as ⟨y, ey⟩
      · rw [deref_val, ev]; omega
      exact ⟨_, rfl, by rw [ey, bytes_append, h, deref_val, ev, nx, List.append_assoc]⟩
    · intro it it' x e h
      simp only [task.Committee.joined_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [h, List.take_of_length_le (by simp [strings])]⟩
  refine spec_bind key fun b3 e3 => ?_
  step as ⟨d, ed⟩
  rw [ed, deref_val, e3, e2, ep, esp, e1, e0, es, es1, l2, ei, ei1, ei3, of_purpose_val]
  simp [Party.Committee.purpose, committee, cast8, strings]
@[step] theorem committee_all_signed_spec (c : task.Committee) (l : Slice U32) (purpose : Slice U8) (what : Array U8 64#usize)
    (b : Slice U8) (i : Usize) (hl : ∀ j ∈ l.val, Entry c j.val) (hb : i.val + l.val.length * 4627 ≤ b.val.length)
    (hA : Answers O) :
    task.Committee.all_signed c l purpose what b i ⦃ r => r = true ↔ ∀ k < l.val.length,
      O.verify ((strings c.keys).getD ((nats l.val).getD k 0 - 1) []) (bytes purpose.val) (bytes what.val)
        (Party.cut (bytes b.val) (i.val + k * 4627) 4627) ⦄ := by
  unfold task.Committee.all_signed task.Committee.all_signed_loop
  have sb : task.ID_SIG_BYTES.val = 4627 := by unfold task.ID_SIG_BYTES; rfl
  have hm := b.property
  refine spec_mono (all_loop _ (fun k => O.verify ((strings c.keys).getD ((nats l.val).getD k 0 - 1) []) (bytes purpose.val)
    (bytes what.val) (Party.cut (bytes b.val) (i.val + k * 4627) 4627)) _ _ _ (by simp) ?_ ?_) fun r h => by simpa using h
  · intro k it it' x _ hk e
    have hk : k.val < l.val.length := by simpa using hk
    have : (k.val + 1) * 4627 ≤ l.val.length * 4627 := Nat.mul_le_mul_right _ hk
    simp only [task.Committee.all_signed_loop.body, e, bind_tc_ok]
    step as ⟨p, ep⟩; step as ⟨a1, e1⟩; step as ⟨a2, e2⟩; step as ⟨a3, e3⟩; step as ⟨a4, e4⟩; step as ⟨a5, e5⟩
    step as ⟨s, es⟩
    refine spec_bind (committee_signed_spec c p purpose what s (ep ▸ hl _ (List.getElem_mem hk)) hA) fun r er => ?_
    have e6 : a5.val = a2.val + 4627 := by rw [e5, e4, e3, e2, e1, sb]; ring
    have ek : (nats l.val).getD k.val 0 = p.val := by simp [nats, List.getD_eq_getElem?_getD, hk, ep]
    rw [es, e6, cut_slice, e2, e1, sb, ← ek] at er
    split <;> rename_i hr
    · exact (spec_ok _).2 ⟨_, rfl, ⟨fun h => ⟨h, er.1 hr⟩, fun h => h.1⟩⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff]; exact fun h => hr (er.2 h.2)⟩
  · intro it it' x e
    simp [task.Committee.all_signed_loop.body, e]
@[step] theorem link_statement_spec (purpose : Array U8 64#usize) (key : Slice U8) (hk : key.val.length ≤ 2 ^ 31) (hA : Answers O) :
    transport.link_statement purpose key ⦃ d => bytes d.val = O.digest 3 (bytes purpose.val ++ bytes key.val) ⦄ := by
  unfold transport.link_statement
  have big := @usize_big
  step as ⟨s, es⟩; step as ⟨b0, e0⟩; step as ⟨b1, e1⟩; step as ⟨d, ed⟩
  rw [ed, deref_val, e1, e0, es, of_link_val]; simp
/-- What the record must show of its entry number `k + 1`. -/
def EntryHolds (O : Party.Oracles) (c : Party.Committee) (i : ℕ) : Prop :=
  (c.keys.getD (i - 1) []).length = 2592 ∧ (c.links.getD (i - 1) []).length = 1568 + 4627 ∧ O.validKey (c.linkKey i) ∧
    c.signed O i "gyre/link" (O.digest 3 (c.purpose O ++ c.linkKey i)) ((c.links.getD (i - 1) []).drop 1568)
theorem entry_holds_spec (c : task.Committee) (p : Array U8 64#usize) (hp : bytes p.val = (committee c).purpose O) (i : Usize)
    (hi : i.val < c.keys.val.length) (hl : c.links.val.length = c.keys.val.length) (hs : Small c) (hA : Answers O) :
    task.Committee.entry_holds c p i ⦃ b => b = true ↔ EntryHolds O (committee c) (i.val + 1) ⦄ := by
  unfold task.Committee.entry_holds
  have ib : task.ID_BYTES.val = 2592 := by unfold task.ID_BYTES; rfl
  have := hs.1
  have ek : (committee c).keys.getD (i.val + 1 - 1) [] = bytes (c.keys.val[i.val]).val := strings_getD _ hi
  have el : (committee c).links.getD (i.val + 1 - 1) [] = bytes (c.links.val[i.val]).val := strings_getD _ (by omega)
  unfold EntryHolds
  rw [ek, el, bytes_length, bytes_length]
  step as ⟨v, ev⟩
  split <;> rename_i h1
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd h.1 (by rw [← ev]; scalar_tac)⟩
  step as ⟨v1, ev1⟩
  refine spec_bind (link_bytes_spec hA) fun n en => ?_
  split <;> rename_i h2
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd h.2.1 (by rw [← ev1]; scalar_tac)⟩
  have h1 : (c.keys.val[i.val]).val.length = 2592 := by rw [← ev]; scalar_tac
  have h2 : (c.links.val[i.val]).val.length = 6195 := by rw [← ev1]; scalar_tac
  step as ⟨j, ej⟩
  have ej : j.val = i.val := by rw [ej, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨j1, ej1⟩
  have ej1 : j1.val = i.val + 1 := by omega
  refine spec_bind (link_key_at c j1 (by omega) (by omega) (by simp only [ej1, Nat.add_sub_cancel]; omega) hA) fun key ekey => ?_
  step as ⟨b, eb⟩
  rw [ekey.1, ej1] at eb
  split <;> rename_i h3
  swap
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd (eb.2 h.2.2.1) h3⟩
  step as ⟨k, ek'⟩
  have ek' : k.val = i.val := by rw [ek', UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  step as ⟨k1, ek1⟩
  have ek1 : k1.val = i.val + 1 := by omega
  refine spec_bind (link_statement_spec p key (by omega) hA) fun a ea => ?_
  step as ⟨v2, ev2⟩; step as ⟨n2, en2⟩
  step as ⟨s, es⟩
  refine spec_mono (committee_signed_spec c k1 _ a s ⟨by omega, by omega⟩ hA) fun r er => ?_
  rw [er, ea, hp, ekey.1, ej1, ek1, link_bytes, es, ev2, en2]
  refine ⟨fun h => ⟨h1, h2, eb.1 h3, ?_⟩, fun h => ?_⟩
  · simpa [Party.Committee.signed, committee, bytes, List.map_drop] using h
  · simpa [Party.Committee.signed, committee, bytes, List.map_drop] using h.2.2.2
theorem same_link_spec (c : task.Committee) (i j : Usize) (hi : i.val < c.links.val.length) (hj : j.val < c.links.val.length)
    (hA : Answers O) : task.Committee.same_link c i j ⦃ b => b = true ↔ (c.links.val[i.val]).val.length = 6195 ∧
      (c.links.val[j.val]).val.length = 6195 ∧ (committee c).linkKey (i.val + 1) = (committee c).linkKey (j.val + 1) ⦄ := by
  unfold task.Committee.same_link
  step as ⟨v, ev⟩
  refine spec_bind (link_bytes_spec hA) fun n en => ?_
  split <;> rename_i h1
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd h.1 (by rw [← ev]; scalar_tac)⟩
  step as ⟨v1, ev1⟩
  refine spec_bind (link_bytes_spec hA) fun n1 en1 => ?_
  split <;> rename_i h2
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd h.2.1 (by rw [← ev1]; scalar_tac)⟩
  have h1 : (c.links.val[i.val]).val.length = 6195 := by rw [← ev]; scalar_tac
  have h2 : (c.links.val[j.val]).val.length = 6195 := by rw [← ev1]; scalar_tac
  step as ⟨v2, ev2⟩; step as ⟨a, ea⟩; step as ⟨s, es⟩; step as ⟨v3, ev3⟩; step as ⟨a1, ea1⟩; step as ⟨s1, es1⟩
  rw [slice_eq]
  refine (spec_ok _).2 ?_
  simp only [Party.Committee.linkKey, committee, Nat.add_sub_cancel, strings_getD _ hi, strings_getD _ hj, ← bytes_take, bytes_inj]
  simp [h1, h2, es, es1, ev2, ev3, ea, ea1, List.slice]
theorem valid_iff (c : Party.Committee) : c.Valid O ↔ (1 ≤ c.f ∧ 2 * c.f + 1 ≤ c.T ∧ c.T ≤ c.keys.length ∧ c.keys.length ≤ 128) ∧
    c.links.length = c.keys.length ∧ ∀ i < c.keys.length, EntryHolds O c (i + 1) ∧
      ∀ j < i, c.keys.getD i [] ≠ c.keys.getD j [] ∧ c.linkKey (i + 1) ≠ c.linkKey (j + 1) := by
  have e : ∀ i < c.keys.length, (c.all.map c.linkKey).getD i [] = c.linkKey (i + 1) := fun i hi => by
    simp [Party.Committee.all, Party.upTo, List.getD_eq_getElem?_getD, hi, Nat.add_comm]
  have l : (c.all.map c.linkKey).length = c.keys.length := by simp [Party.Committee.all, Party.upTo]
  have m : ∀ P : ℕ → Prop, (∀ i ∈ c.all, P i) ↔ ∀ i < c.keys.length, P (i + 1) := fun P => by
    simp only [Party.Committee.all, Party.upTo, List.mem_range'_1]
    exact ⟨fun h i hi => h _ (by omega), fun h i hi => by have := h (i - 1) (by omega); rwa [show i - 1 + 1 = i by omega] at this⟩
  unfold Party.Committee.Valid
  rw [nodup_iff _ [], nodup_iff _ [], l, m]
  refine ⟨fun ⟨a, b, c', d, f, g, h, k⟩ => ⟨⟨a, b, c', d⟩, f, fun i hi => ⟨k i hi, fun j hj => ⟨g i hi j hj, ?_⟩⟩⟩,
    fun ⟨⟨a, b, c', d⟩, f, k⟩ => ⟨a, b, c', d, f, fun i hi j hj => ((k i hi).2 j hj).1, fun i hi j hj => ?_, fun i hi => (k i hi).1⟩⟩
  · rw [← e i hi, ← e j (hj.trans hi)]; exact h i hi j hj
  · rw [e i hi, e j (hj.trans hi)]; exact ((k i hi).2 j hj).2
omit X in
theorem in_range_spec (c : task.Committee) : task.Committee.in_range c ⦃ b => b = true ↔ 1 ≤ c.f.val ∧ 2 * c.f.val + 1 ≤ c.t.val ∧
    c.t.val ≤ c.keys.val.length ∧ c.keys.val.length ≤ 128 ⦄ := by
  unfold task.Committee.in_range
  dsimp only
  split; swap
  · exact (spec_ok _).2 ⟨nofun, fun h => by scalar_tac⟩
  split; swap
  · exact (spec_ok _).2 ⟨nofun, fun h => by scalar_tac⟩
  step as ⟨i, ei⟩
  split; swap
  · exact (spec_ok _).2 ⟨nofun, fun h => by scalar_tac⟩
  split; swap
  · exact (spec_ok _).2 ⟨nofun, fun h => by scalar_tac⟩
  exact (spec_ok _).2 ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩
omit X in
theorem small_of_sized {c : task.Committee} (few : c.keys.val.length ≤ 128) (h : ∀ k ∈ strings c.keys, k.length = 2592) : Small c := by
  refine ⟨by omega, ?_⟩
  have : (strings c.keys).flatten.length ≤ (strings c.keys).length * 2592 := by
    rw [List.length_flatten]
    refine (List.sum_le_card_nsmul _ 2592 fun x hx => ?_).trans (by simp)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact (h k hk).le
  simp only [strings, List.length_map] at this ⊢
  omega
theorem committee_sized_spec (c : task.Committee) (hA : Answers O) : task.Committee.sized c ⦃ r =>
    (r.isSome ↔ 1 ≤ c.f.val ∧ 2 * c.f.val + 1 ≤ c.t.val ∧ c.t.val ≤ (strings c.keys).length ∧ (strings c.keys).length ≤ 128 ∧
      ∀ k ∈ strings c.keys, k.length = 2592) ∧ ∀ d ∈ r, bytes d.val = (committee c).purpose O ⦄ := by
  unfold task.Committee.sized task.Committee.sized_loop
  have ib : task.ID_BYTES.val = 2592 := by unfold task.ID_BYTES; rfl
  refine spec_bind (in_range_spec c) fun ok1 e1 => ?_
  refine spec_bind (all_loop _ (fun i => ((strings c.keys).getD i []).length = 2592) _ _ _ (by simp) ?_ ?_) fun r h => ?_
  · intro i it it' x _ hi e
    have hi : i.val < c.keys.val.length := by simpa using hi
    simp only [task.Committee.sized_loop.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    rw [strings_getD _ hi, bytes_length, ← ev]
    split <;> rename_i q
    · exact (spec_ok _).2 ⟨_, rfl, nofun, fun h => by scalar_tac⟩
    · exact (spec_ok _).2 ⟨_, rfl, fun h => ⟨h, by scalar_tac⟩, fun h => h.1⟩
  · intro it it' x e
    simp [task.Committee.sized_loop.body, e]
  have lk : (strings c.keys).length = c.keys.val.length := by simp [strings]
  have all : r = true ↔ 1 ≤ c.f.val ∧ 2 * c.f.val + 1 ≤ c.t.val ∧ c.t.val ≤ (strings c.keys).length ∧ (strings c.keys).length ≤ 128 ∧
      ∀ k ∈ strings c.keys, k.length = 2592 := by
    rw [h, e1, lk, and_assoc, and_assoc, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨fun g k hk => ?_, fun g j _ hj => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hk
      have := g j (by simp) (by simpa [lk] using hj)
      rwa [List.getD_eq_getElem _ _ hj] at this
    · have hj : j < (strings c.keys).length := by simpa [lk] using hj
      rw [List.getD_eq_getElem _ _ hj]; exact g _ (List.getElem_mem hj)
  split <;> rename_i q
  · exact spec_bind (committee_joined_spec c (small_of_sized (lk ▸ (all.1 q).2.2.2.1) (all.1 q).2.2.2.2) hA) fun a ea =>
      (spec_ok _).2 ⟨⟨fun _ => all.1 q, fun _ => rfl⟩, by rintro _ ⟨⟩; exact ea⟩
  · exact (spec_ok _).2 ⟨⟨nofun, fun g => absurd (all.2 g) q⟩, nofun⟩
@[step] theorem committee_valid_spec (c : task.Committee) (hs : Small c) (hA : Answers O) :
    task.Committee.valid c ⦃ b => b = true ↔ (committee c).Valid O ⦄ := by
  unfold task.Committee.valid
  have lk : (committee c).keys.length = c.keys.val.length := by simp [committee, strings]
  have ll : (committee c).links.length = c.links.val.length := by simp [committee, strings]
  rw [valid_iff, lk, ll]
  refine spec_bind (in_range_spec c) fun ok1 e1 => ?_
  split <;> rename_i hr
  swap
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd (e1.2 h.1) hr⟩
  dsimp only
  split <;> rename_i hn
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd h.2.1 (by scalar_tac)⟩
  have hn : c.links.val.length = c.keys.val.length := by scalar_tac
  refine spec_bind (committee_joined_spec c hs hA) fun p ep => ?_
  unfold task.Committee.valid_loop0
  refine spec_mono (all_loop _ (fun i => EntryHolds O (committee c) (i + 1) ∧ ∀ j < i, (committee c).keys.getD i [] ≠
    (committee c).keys.getD j [] ∧ ¬ ((c.links.val[i]!).val.length = 6195 ∧ (c.links.val[j]!).val.length = 6195 ∧
      (committee c).linkKey (i + 1) = (committee c).linkKey (j + 1))) _ _ _ (by simp) ?_ ?_) fun r h => ?_
  · intro i it it' x _ hi e
    have hi : i.val < c.keys.val.length := by simpa using hi
    simp only [task.Committee.valid_loop0.body, e, bind_tc_ok]
    refine spec_bind (entry_holds_spec c p ep i hi hn hs hA) fun b eb => ?_
    refine spec_bind (Pₘ := fun y : Bool => y = true ↔ x = true ∧ b = true) (by cases b <;> simp) fun y ey => ?_
    unfold task.Committee.valid_loop0_loop0
    refine spec_bind (all_loop _ (fun j => (committee c).keys.getD i.val [] ≠ (committee c).keys.getD j [] ∧
      ¬ ((c.links.val[i.val]!).val.length = 6195 ∧ (c.links.val[j]!).val.length = 6195 ∧
      (committee c).linkKey (i.val + 1) = (committee c).linkKey (j + 1))) _ _ _ (by simp) ?_ ?_) fun z ez => ?_
    · intro j it it' x _ hj e
      simp only [task.Committee.valid_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨v2, ev2⟩; step as ⟨v3, ev3⟩
      have e2 : (committee c).keys.getD i.val [] = bytes v2.val := ev2 ▸ strings_getD _ hi
      have e3 : (committee c).keys.getD j.val [] = bytes v3.val := ev3 ▸ strings_getD _ (hj.trans hi)
      rw [vec_eq, bind_tc_ok, e2, e3]
      split <;> rename_i h1
      · exact (spec_ok _).2 ⟨_, rfl, nofun, fun h => absurd (congrArg bytes (of_decide_eq_true h1)) h.2.1⟩
      refine spec_bind (same_link_spec c i j (by omega) (by omega) hA) fun b1 eb1 => ?_
      rw [getElem!_pos c.links.val i.val (by omega), getElem!_pos c.links.val j.val (by omega), ← eb1]
      split <;> rename_i h2
      · exact (spec_ok _).2 ⟨_, rfl, nofun, fun h => absurd h2 h.2.2⟩
      · exact (spec_ok _).2 ⟨_, rfl, fun h => ⟨h, by simpa using h1, h2⟩, fun h => h.1⟩
    · intro it it' x e
      simp [task.Committee.valid_loop0_loop0.body, e]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ez, ey, eb, and_assoc]
    simp
  · intro it it' x e
    simp [task.Committee.valid_loop0.body, e]
  rw [h]
  refine and_congr ⟨fun _ => e1.1 hr, fun _ => rfl⟩ ⟨fun h => ⟨hn, fun i hi => ⟨(h i (by simp) (by simpa using hi)).1, fun j hj => ?_⟩⟩,
    fun h i _ hi => ⟨(h.2 i (by simpa using hi)).1, fun j hj => ⟨((h.2 i (by simpa using hi)).2 j hj).1,
      fun g => ((h.2 i (by simpa using hi)).2 j hj).2 g.2.2⟩⟩⟩
  have len (k : ℕ) (hk : k < c.keys.val.length) : (c.links.val[k]!).val.length = 6195 := by
    have := (h k (by simp) (by simpa using hk)).1.2.1
    rw [show (committee c).links.getD (k + 1 - 1) [] = _ from strings_getD _ (hn ▸ hk), bytes_length] at this
    rwa [getElem!_pos c.links.val k (hn ▸ hk)]
  have := (h i (by simp) (by simpa using hi)).2 j hj
  exact ⟨this.1, fun g => this.2 ⟨len i hi, len j (hj.trans hi), g⟩⟩
/-- A valid record has its entries and keys. -/
theorem Keyed.of_valid {c : task.Committee} (h : (committee c).Valid O) : Keyed c := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := (valid_iff _).1 h
  have lk : (committee c).keys.length = c.keys.val.length := by simp [committee, strings]
  have ll : (committee c).links.length = c.links.val.length := by simp [committee, strings]
  rw [lk] at h3 h4 h5 h6; rw [ll] at h5
  refine ⟨h5, h4, fun k hk => ?_, fun k hk => ?_, h1, h2, h3⟩ <;> obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
  · have := (h6 i hi).1.1
    rwa [show (committee c).keys.getD (i + 1 - 1) [] = _ from strings_getD _ hi, bytes_length] at this
  · have := (h6 i (h5 ▸ hi)).1.2.1
    rwa [show (committee c).links.getD (i + 1 - 1) [] = _ from strings_getD _ hi, bytes_length] at this
theorem forall_strings {l : alloc.vec.Vec (alloc.vec.Vec U8)} {n : ℕ} : (∀ k ∈ strings l, k.length = n) ↔ ∀ k ∈ l.val, k.val.length = n := by
  simp [strings]
theorem Keyed.small {c : task.Committee} (h : Keyed c) : Small c := small_of_sized h.few (forall_strings.2 h.keys)
theorem linked_spec (c : task.Committee) (hA : Answers O) : task.Committee.linked c ⦃ b =>
    b = true ↔ c.links.val.length = c.keys.val.length ∧ ∀ l ∈ c.links.val, l.val.length = 6195 ⦄ := by
  unfold task.Committee.linked task.Committee.linked_loop
  refine spec_mono (all_loop _ (fun i => ((strings c.links).getD i []).length = 6195) _ _ _ (by simp) ?_ ?_) fun r h => ?_
  · intro i it it' x _ hi e
    have hi : i.val < c.links.val.length := by simpa using hi
    simp only [task.Committee.linked_loop.body, e, bind_tc_ok]
    step as ⟨v, ev⟩
    refine spec_bind (link_bytes_spec hA) fun n en => ?_
    rw [strings_getD _ hi, bytes_length, ← ev]
    split <;> rename_i q
    · exact (spec_ok _).2 ⟨_, rfl, nofun, fun h => by scalar_tac⟩
    · exact (spec_ok _).2 ⟨_, rfl, fun h => ⟨h, by scalar_tac⟩, fun h => h.1⟩
  · intro it it' x e
    simp [task.Committee.linked_loop.body, e]
  rw [h]
  refine and_congr ⟨fun g => by scalar_tac, fun g => by scalar_tac⟩ ⟨fun g l hl => ?_, fun g j _ hj => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    have := g j (by simp) (by simpa using hj)
    rwa [strings_getD _ hj, bytes_length] at this
  · have hj : j < c.links.val.length := by simpa using hj
    rw [strings_getD _ hj, bytes_length]; exact g _ (List.getElem_mem hj)
theorem committee_name_total (c : task.Committee) (hA : Answers O) : task.Committee.name c ⦃ d =>
    (Keyed c → bytes d.val = (committee c).name O) ∧ (¬ Keyed c → bytes d.val = Party.zeros 64) ⦄ := by
  unfold task.Committee.name
  have big := @usize_big
  have lk : (strings c.keys).length = c.keys.val.length := by simp [strings]
  refine spec_bind (committee_sized_spec c hA) fun o ⟨ho, eo⟩ => ?_
  rw [lk, forall_strings] at ho
  rcases o with _ | a
  · exact (spec_ok _).2 ⟨fun k => absurd (ho.2 ⟨k.range.1, k.range.2.1, k.range.2.2, k.few, k.keys⟩) (by simp), fun _ => rfl⟩
  have ea := eo a rfl
  obtain ⟨r1, r2, r3, few, keys⟩ := ho.1 rfl
  refine spec_bind (linked_spec c hA) fun b eb => ?_
  split <;> rename_i hb
  swap
  · exact (spec_ok _).2 ⟨fun k => absurd (eb.2 ⟨k.size, k.links⟩) hb, fun _ => rfl⟩
  have hk : Keyed c := ⟨(eb.1 hb).1, few, keys, (eb.1 hb).2, r1, r2, r3⟩
  refine spec_mono (P₀ := fun d : Array U8 64#usize => bytes d.val = (committee c).name O) ?_ fun d ed => ⟨fun _ => ed, fun g => absurd hk g⟩
  step as ⟨s, es⟩; step as ⟨b0, e0⟩
  have l0 : b0.val.length = 64 := by rw [e0, es]; simp
  unfold task.Committee.name_loop
  refine spec_bind (append_loop _ (fun k => (committee c).linkKey (k + 1)) 1568 _ _ (fun k _ => List.length_take_le _ _) ?_ ?_)
    fun b1 e1 => ?_
  · intro k it it' x hi e hx
    have hi : k.val < c.keys.val.length := by simpa using hi
    simp only [task.Committee.name_loop.body, e, bind_tc_ok]
    step as ⟨j, ej⟩
    have : j.val = k.val := by rw [ej, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨j1, ej1⟩
    refine spec_bind (committee_link_key_spec c j1 ⟨by omega, by omega⟩ hk hA) fun l el => ?_
    step as ⟨y, ey⟩
    exact ⟨_, rfl, by rw [ey, bytes_append, el.1, ej1, this]⟩
  · intro it it' x e
    simp [task.Committee.name_loop.body, e]
  step as ⟨d, ed⟩
  rw [ed, deref_val, e1.1, e0, es, to_slice_val, ea, of_record_val]
  simp [Party.Committee.name, Party.Committee.all, Party.upTo, committee, strings, List.range'_eq_map_range, List.flatMap_map, Nat.add_comm]
@[step] theorem committee_name_spec (c : task.Committee) (hk : Keyed c) (hA : Answers O) :
    task.Committee.name c ⦃ d => bytes d.val = (committee c).name O ⦄ := spec_mono (committee_name_total c hA) fun _ h => h.1 hk

/-! ## Keys, sharings and tasks -/
@[step] theorem key_name_spec (key : finish.Key) (rho : Rho) (t : Vec 6 Fq) (hk : KeyIs key rho t) (hA : Answers O) :
    task.key_name key ⦃ d => bytes d.val = Party.keyName O rho t ⦄ := by
  unfold task.key_name
  have hl := hk.vector.length
  simp only [List.length_ofFn] at hl
  have hN : circuit.N2.val = 1536 := by unfold circuit.N2; rfl
  step as ⟨s, hs⟩
  step as ⟨b0, hb0⟩
  have hb0' : b0.val.length = 32 := by rw [hb0, hs]; simp
  have hw : Holds ((key.t.deref.val.drop (0#usize).val).take (circuit.N2.val - (0#usize).val)) (List.ofFn t) := by
    have h0 : (0#usize).val = 0 := by simp
    rw [deref_val, h0, Nat.sub_zero, List.drop_zero, List.take_of_length_le (by rw [hl, hN])]; exact hk.vector
  refine spec_bind (pack_spec b0 key.t.deref 0#usize circuit.N2 (List.ofFn t) (Nat.zero_le _)
    (by rw [hN, deref_val, hl]) hw (by rw [hb0', List.length_ofFn]; unfold Party.packedLen; scalar_tac)) fun b1 h1 => ?_
  step as ⟨d, hd⟩
  rw [hd, deref_val, h1, hb0, hs, to_slice_val, of_key_val, hk.seed]
  rfl
@[step] theorem sharing_made_spec (sid view : Array U8 64#usize) (key : finish.Key) (rho : Rho) (t : Vec 6 Fq)
    (hk : KeyIs key rho t) (hA : Answers O) :
    task.Sharing.made sid view key ⦃ s => s.key = key ∧ SharingIs s (Party.made O (bytes sid.val) (bytes view.val) rho t) ⦄ := by
  unfold task.Sharing.made
  have big := @usize_big
  step as ⟨s, es⟩; step as ⟨b0, e0⟩; step as ⟨s1, es1⟩; step as ⟨b1, e1⟩
  refine spec_bind (key_name_spec key rho t hk hA) fun a ea => ?_
  step as ⟨s2, es2⟩
  step as ⟨b2, e2⟩
  step as ⟨d, ed⟩
  refine ⟨hk, ?_⟩
  rw [ed, deref_val, e2, e1, e0, es, es1, es2, of_sharing_val]
  simp [Party.made, ea]
@[step] theorem sharing_certificate_spec (s : task.Sharing) (tn : Array U8 64#usize) (he : s.key.encoded.val.length ≤ 2 ^ 31)
    (hA : Answers O) :
    task.Sharing.certificate s tn ⦃ d =>
      bytes d.val = O.digest 6 (bytes tn.val ++ bytes s.key.encoded.val ++ bytes s.name.val) ⦄ := by
  unfold task.Sharing.certificate
  step*
  · simp [bytes_post, s_post]; scalar_tac
  · simp [bytes1_post, bytes_post, s_post, s2_post]; scalar_tac
  · rw [d_post, deref_val, bytes2_post, bytes1_post, bytes_post, s_post, s2_post]; simp
@[step] theorem task_valid_spec (x : task.Task) (m : Party.Task) (hx : TaskIs x m) (hA : Answers O) :
    task.Task.valid x ⦃ b => b = true ↔ m.Valid O ⦄ := by
  unfold task.Task.valid
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ 1 ≤ m.attempts ∧ m.attempts ≤ 64 ∧ 1 ≤ m.atOnce ∧ m.atOnce ≤ 8) ?_ fun s es => ?_
  · rw [hx.attempts, hx.atOnce]
    repeat' split
    all_goals exact (spec_ok _).2 ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ (m.target.isSome ↔ m.kind = .reshare) ∧ ∀ c ∈ m.target, c.Valid O) ?_
    fun t et => ?_
  · rw [hx.target, hx.kind]
    unfold task.target_fits
    cases ht : x.target with
    | none => rw [kind_ne]; cases x.kind <;> simp [kindIdx, kind]
    | some c =>
      have := committee_valid_spec c (hx.small.2 c (by rw [ht]; rfl)) hA
      rw [kind_eq]; cases x.kind <;> simp [kindIdx, kind]
      exact this
  rw [kind_ne, bind_tc_ok]
  refine spec_bind (committee_valid_spec _ hx.small.1 hA) fun c ec => ?_
  have hs : core.option.Option.is_some x.sharing = m.sharing.isSome := by
    have := hx.sharing; generalize m.sharing = ms at this; generalize x.sharing = xs at this; cases this <;> rfl
  rw [hs, kind_ne]
  unfold Party.Task.Valid
  rw [← hx.who] at ec
  have hk := hx.kind
  cases c with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (spec_ok _).2 ⟨nofun, fun h => absurd (ec.2 h.1) (by simp)⟩
  | true =>
    have hv : m.who.Valid O := ec.1 rfl
    have hkc : Keyed x.committee := Keyed.of_valid (hx.who ▸ hv)
    have eo : task.origins_fit x ⦃ b => b = true ↔ (∀ c ∈ m.target, ∀ s ∈ m.sharing, c.origin = s.name ∧ c.parent = m.who.name O) ∧
        (m.target = none → m.sharing = none → m.who.origin = Party.zeros 64 ∧ m.who.parent = Party.zeros 64) ⦄ := by
      have hs := hx.sharing
      have hw := hx.who
      unfold task.origins_fit
      rw [hx.target]
      generalize m.sharing = ms at hs
      cases ht : x.target <;> cases hs' : x.sharing <;> rw [hs'] at hs <;> cases hs <;> simp only [array_eq]
      · have z : bytes (Array.repeat 64#usize 0#u8).val = Party.zeros 64 := rfl
        by_cases e1 : x.committee.origin = Array.repeat 64#usize 0#u8
        · simp only [e1, decide_true, ↓reduceIte, array_eq, bind_tc_ok]
          refine (spec_ok _).2 ?_
          rw [hw]; simp only [committee, ← z, array_bytes, e1]; simp
        · simp only [e1, decide_false, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
          refine (spec_ok _).2 ?_
          rw [hw]; simp only [committee, ← z, array_bytes]; simp [e1]
      · exact (spec_ok _).2 (by simp)
      · exact (spec_ok _).2 (by simp)
      · rename_i c0 s0 sm h
        by_cases e1 : c0.origin = s0.name
        · simp only [e1, decide_true, ↓reduceIte, bind_tc_ok]
          refine spec_bind (committee_name_spec _ hkc hA) fun a ea => ?_
          refine (spec_ok _).2 ?_
          rw [← hw] at ea
          simp [committee, ← h.2, ← ea, array_bytes, -bytes_inj, e1]
        · simp only [e1, decide_false, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
          refine (spec_ok _).2 ?_
          simp [committee, ← h.2, array_bytes, -bytes_inj, e1]
    obtain ⟨o, eo', eo⟩ := spec_imp_exists eo
    rw [eo']
    simp only [↓reduceIte, bind_tc_ok]
    have ho : m.target.isSome = false ↔ m.target = none := by simp
    have hp : m.sharing.isSome = false ↔ m.sharing = none := by simp
    have vac : m.target.isSome = false → ∀ c ∈ m.target, c.parent = m.who.name O := by
      intro h c hc; rw [ho.1 h] at hc; cases hc
    have split : (∀ c ∈ m.target, Party.Committee.Valid O c ∧ c.parent = m.who.name O) ↔
        (∀ c ∈ m.target, Party.Committee.Valid O c) ∧ ∀ c ∈ m.target, c.parent = m.who.name O :=
      ⟨fun h => ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩, fun h c hc => ⟨h.1 c hc, h.2 c hc⟩⟩
    have split2 : (∀ c ∈ m.target, ∀ s ∈ m.sharing, c.origin = s.name ∧ c.parent = m.who.name O) ↔
        (∀ c ∈ m.target, ∀ s ∈ m.sharing, c.origin = s.name) ∧ (m.sharing.isSome → ∀ c ∈ m.target, c.parent = m.who.name O) := by
      cases m.target <;> cases m.sharing <;> simp
    have split3 : (m.kind = .keygen → m.who.origin = Party.zeros 64 ∧ m.who.parent = Party.zeros 64) ↔
        (m.kind = .keygen → m.who.origin = Party.zeros 64) ∧ (m.kind = .keygen → m.who.parent = Party.zeros 64) :=
      ⟨fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩, fun h k => ⟨h.1 k, h.2 k⟩⟩
    have split4 : (m.target = none → m.sharing = none → m.who.origin = Party.zeros 64 ∧ m.who.parent = Party.zeros 64) ↔
        (m.target = none → m.sharing = none → m.who.origin = Party.zeros 64) ∧ (m.target = none → m.sharing = none → m.who.parent = Party.zeros 64) :=
      ⟨fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩, fun h a b => ⟨h.1 a b, h.2 a b⟩⟩
    rw [split, split3] ; rw [split2, split4] at eo
    generalize (m.who.origin = Party.zeros 64) = Z at *
    generalize (m.who.parent = Party.zeros 64) = Z' at *
    generalize (1 ≤ m.attempts ∧ m.attempts ≤ 64 ∧ 1 ≤ m.atOnce ∧ m.atOnce ≤ 8) = Y at *
    generalize (∀ c ∈ m.target, ∀ s ∈ m.sharing, c.origin = s.name) = W at *
    generalize (∀ c ∈ m.target, c.parent = m.who.name O) = W' at *
    generalize (∀ c ∈ m.target, Party.Committee.Valid O c) = V at *
    rw [← ho, ← hp] at eo
    clear ho hp ec hs eo' hx split split2 split3 split4 hkc
    generalize m.sharing.isSome = p at *
    generalize m.target.isSome = r at *
    generalize m.kind = mk at *
    subst hk
    generalize x.kind = k at *
    cases k <;> cases t <;> cases o <;> cases s <;> cases p <;> cases r <;> simp [kindIdx, kind, hv] at * <;> tauto
@[step] theorem task_name_spec (x : task.Task) (m : Party.Task) (hx : TaskIs x m) (hk : Keyed x.committee)
    (ht : ∀ c ∈ x.target, Keyed c) (hA : Answers O) :
    task.Task.name x ⦃ d => bytes d.val = m.name O ⦄ := by
  unfold task.Task.name
  have big := @usize_big
  step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i5, e5⟩; step as ⟨y, ey⟩
  refine spec_bind (committee_name_spec _ hk hA) fun a ea => ?_
  have hy : (alloc.slice.Slice.into_vec y).val = [i1, i2, i3, i5] := by rw [ey]; rfl
  step as ⟨s, es⟩
  step as ⟨r1, er1⟩
  have l1 : r1.val.length = 68 := by rw [er1, hy, es]; simp
  refine spec_bind (Pₘ := fun b : alloc.vec.Vec U8 => b.val.length ≤ 196 ∧ bytes b.val = bytes r1.val ++
    m.sharing.elim [] (fun s => s.name ++ Party.keyName O s.rho s.t)) ?_ fun b eb => ?_
  · have hs := hx.sharing
    generalize m.sharing = ms at hs
    cases hs' : x.sharing <;> rw [hs'] at hs <;> cases hs
    · simp [l1]
    rename_i h
    step as ⟨s1, es1⟩; step as ⟨r2, er2⟩
    refine spec_bind (key_name_spec _ _ _ h.1 hA) fun a1 ea1 => ?_
    step as ⟨s2, es2⟩; step as ⟨r3, er3⟩
    exact ⟨by scalar_tac, by simp [er3, er2, es1, es2, ea1, h.2]⟩
  refine spec_bind (Pₘ := fun c : alloc.vec.Vec U8 => bytes c.val = bytes b.val ++ m.target.elim [] (·.name O)) ?_ fun c ec => ?_
  · rw [hx.target]
    cases h : x.target
    · simp
    refine spec_bind (committee_name_spec _ (ht _ (by rw [h]; rfl)) hA) fun a1 ea1 => ?_
    step as ⟨s1, es1⟩; step as ⟨r2, er2⟩
    simp [er2, es1, ea1]
  step as ⟨d, ed⟩
  have k1 : byte i1 = Party.byte (match m.kind with | .keygen => 0 | .sign => 1 | .reshare => 2) := by
    rw [e1, hx.kind]; cases x.kind <;> exact hcast8 (by simp [read_discriminant, task.Kind.read_discriminant, kind])
  have k5 : byte i5 = Party.byte m.wide.toNat := by
    have := hx.wide
    rw [e5]; refine hcast8 ?_
    cases hf : x.form <;> cases hm : m.wide <;> simp_all [read_discriminant, circuit.Form.read_discriminant]
  rw [ed, deref_val, ec, eb.2, er1, hy, es, of_task_val]
  simp [Party.Task.name, ea, k1, k5, e2, e3, cast8, hx.who, hx.attempts, hx.atOnce]
  rfl
@[step] theorem task_check_values_spec (x : task.Task) : task.Task.check_values x ⦃ n => n.val = if x.kind matches .Reshare then 0 else 2944 ⦄ := by
  unfold task.Task.check_values
  rw [kind_eq]
  have : check.CHECK_VALUES ⦃ n => n.val = 2944 ⦄ := by
    unfold check.CHECK_VALUES
    have : check.FOLD_VALUES.val = 480 := by unfold check.FOLD_VALUES; rfl
    step*
  cases hk : x.kind <;> simpa [kindIdx] using this
theorem attempt_len (x : task.Task) (m : Party.Task) (hx : TaskIs x m) :
    circuit.attempt_values x.form ⦃ n => n.val = m.suite.len ∧ 137077 ≤ n.val ∧ n.val ≤ 155759 ⦄ := by
  have := N1_val; have := N2_val
  have hw := hx.wide
  unfold circuit.attempt_values circuit.layout Party.Task.suite
  cases hf : x.form <;> cases hm : m.wide <;> simp only [hf, hm, reduceCtorEq, iff_true, iff_false, not_true_eq_false,
    Bool.false_eq_true] at hw <;>
    simp only [circuit.Form.Insts.CoreCmpPartialEqForm.eq, read_discriminant, circuit.Form.read_discriminant, bind_tc_ok,
      decide_true, if_true, Bool.false_eq_true, if_false, Engine.gyre, Band.Engine.band]
  · step*; omega
  · rw [if_neg (by simp)]; step*; omega
@[step] theorem task_work_values_spec (x : task.Task) (m : Party.Task) (hx : TaskIs x m) (hv : m.Valid O) :
    task.Task.work_values x ⦃ n => n.val + (if x.kind matches .Reshare then 0 else 2944) = m.values ⦄ := by
  obtain ⟨-, hrt, htv, -, -, -, hsz⟩ := hv
  have big := @usize_big
  have hk := hx.kind
  have hm := hx.target
  unfold task.Task.work_values Party.Task.values
  cases ht : x.target with
  | none =>
    rw [ht] at hm
    simp only [kind_eq, bind_tc_ok]
    cases e : x.kind <;> rw [e] at hk <;> simp only [kind] at hk <;> simp only [kindIdx, hk]
    · simp only [decide_true, if_true]
      unfold circuit.KEY_VALUES; step*
    · have ha := (hsz hk).2.1
      rw [hx.attempts] at ha ⊢
      rw [if_neg (by decide)]
      refine spec_bind (attempt_len x m hx) fun i hi => ?_
      have : x.attempts.val * i.val ≤ 64 * 155759 := Nat.mul_le_mul ha hi.2.2
      step as ⟨n, hn⟩
      rw [hn, hi.1]; simp [Nat.add_comm]
    · exact absurd (hrt.2 hk) (by rw [hm]; simp)
  | some next =>
    rw [ht] at hm
    have hr : m.kind = .reshare := hrt.1 (by rw [hm]; rfl)
    have e : x.kind = .Reshare := by cases e : x.kind <;> rw [e, hr] at hk <;> first | rfl | cases hk
    obtain ⟨⟨-, h2, h3, h4, -⟩, -⟩ := htv (committee next) (by rw [hm]; rfl)
    have : next.f.val ≤ 64 := by simp only [committee] at h2 h3 h4; omega
    have := N1_val
    step as ⟨n, hn⟩
    simp [hn, hr, hm, e, committee, N1_val]
theorem values_le (m : Party.Task) (hv : m.Valid O) : m.values ≤ 2944 + 64 * 155759 := by
  obtain ⟨-, -, htv, -, -, -, hsz⟩ := hv
  unfold Party.Task.values
  split <;> rename_i h
  · omega
  · have : m.suite.len ≤ 155759 := by unfold Party.Task.suite; split <;> decide
    have := Nat.mul_le_mul (hsz h).2.1 this
    omega
  · cases ht : m.target with
    | none => simp
    | some c => obtain ⟨⟨-, h2, h3, h4, -⟩, -⟩ := htv c (by rw [ht]; rfl); simp only [Option.elim]; omega
/-- The rows of a valid task are few. -/
theorem rows_le (m : Party.Task) (hv : m.Valid O) (k : ℕ) (hk : m.kind = .sign → m.who.f < k) : m.rows k + 16 ≤ 2 ^ 24 := by
  have := values_le m hv
  have h2 := hv.1.2.1
  unfold Party.Task.rows
  generalize hd : (if m.kind = .sign then k else m.who.T) - m.who.f = d
  have : 0 < d := by rw [← hd]; split <;> rename_i h; · have := hk h; omega
                     · omega
  have : m.values ⌈/⌉ d ≤ m.values := by
    rw [ceilDiv_le_iff_le_mul ‹0 < d›]; exact Nat.le_mul_of_pos_left _ ‹_›
  omega
@[step] theorem task_rows_spec (x : task.Task) (m : Party.Task) (hx : TaskIs x m) (hv : m.Valid O) (k : Usize)
    (hk : x.kind = .Sign → m.who.f < k.val) (hb : k.val ≤ 128) :
    task.Task.rows x k ⦃ n => n.val = m.rows k.val ⦄ := by
  have big := @usize_big
  have vl := values_le m hv
  have h2 := hv.1.2.1
  have hw := hx.who
  unfold task.Task.rows Party.Task.rows
  rw [kind_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun (p : task.Committee × Usize) => p.1 = x.committee ∧
    p.2.val = (if m.kind = .sign then k.val else m.who.T) ∧ m.who.f < p.2.val) ?_ ?_
  · have := hx.kind
    cases e : x.kind <;> rw [e] at this <;> simp only [kind] at this <;> simp [kindIdx, this, hw, committee] at h2 ⊢
    · omega
    · simpa [hw, committee] using hk e
    · omega
  rintro ⟨c, d⟩ ⟨rfl, ed, hd⟩
  refine spec_bind (task_work_values_spec x m hx hv) fun i hi => spec_bind (task_check_values_spec x) fun j hj => ?_
  have : m.who.f = x.committee.f.val := by rw [hw]; rfl
  dsimp only at ed hd
  have : i.val + j.val = m.values := by rw [hj]; exact hi
  step as ⟨a, ea⟩; step as ⟨b, eb⟩; step as ⟨n, en⟩
  rw [en, ea, this, eb, ← ed, ‹m.who.f = _›, Nat.ceilDiv_eq_add_pred_div]
@[step] theorem task_attempts_with_spec (x : task.Task) (m : Party.Task) (hx : TaskIs x m) (hv : m.Valid O) (k d : Usize)
    (hk : x.kind = .Sign → m.who.f < k.val) (hb : k.val ≤ 128) (hd : m.who.f ≤ d.val) (hd' : d.val ≤ 128) :
    task.Task.attempts_with x k d ⦃ n => n.val = if x.kind matches .Sign then m.fit (m.rows k.val * (d.val - m.who.f)) else 0 ⦄ := by
  have big := @usize_big
  have rl := rows_le m hv k.val fun h => hk (by have := hx.kind; cases e : x.kind <;> rw [e, h] at this <;> first | rfl | cases this)
  have : m.who.f = x.committee.f.val := by rw [hx.who]; rfl
  unfold task.Task.attempts_with
  refine spec_bind (task_rows_spec x m hx hv k hk hb) fun i hi => ?_
  step as ⟨j, hj⟩
  have : i.val * j.val ≤ 2 ^ 24 * 128 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨v, ev⟩
  rw [kind_ne, bind_tc_ok, ← hi, ‹m.who.f = _›, ← hj, ← ev]
  cases e : x.kind <;> simp only [kindIdx]
  · simp
  swap
  · simp
  have cv := task_check_values_spec x
  simp only [e] at cv
  rw [if_neg (by decide)]
  refine spec_bind cv fun a ea => ?_
  simp only [Bool.false_eq_true, if_false] at ea
  unfold Party.Task.fit
  split <;> rename_i h
  · refine (spec_ok _).2 ?_
    rw [show v.val - 2944 = 0 by scalar_tac]; simp
  refine spec_bind cv fun a1 ea1 => ?_
  simp only [Bool.false_eq_true, if_false] at ea1
  step as ⟨b, eb⟩
  refine spec_bind (attempt_len x m hx) fun l el => ?_
  step as ⟨f, ef⟩
  rw [hx.attempts, ← el.1, ← ea1, ← eb, ← ef]
  split <;> refine (spec_ok _).2 ?_ <;> simp only [if_true] <;> scalar_tac
/-- The first view of a batch with `d` dealers, from a test whose first byte counts them. -/
@[step] theorem task_first_view_spec (x : task.Task) (m : Party.Task) (hx : TaskIs x m) (sid : Array U8 64#usize)
    (B : Party.Batch) (hB : bytes sid.val = B.sid) (test : Slice U8) (size : Usize) (hs : size.val = B.headerLen)
    (hz : B.headerLen ≤ 2 ^ 20) (ht : test.val.length + 64 ≤ Usize.max)
    (hd : 1 + ((bytes test.val).getD 0 0).val * (1 + B.headerLen + 4627) ≤ test.val.length) (hA : Answers O) :
    task.Task.first_view x sid test size ⦃ d =>
      bytes d.val = m.firstView O E B ((bytes test.val).getD 0 0).val (bytes test.val) ⦄ := by
  unfold task.Task.first_view Party.Task.firstView
  have big := @usize_big
  have sb : task.ID_SIG_BYTES.val = 4627 := by unfold task.ID_SIG_BYTES; rfl
  have tv : message.TEST.val = 2 := by unfold message.TEST; rfl
  have h0 : (0#usize).val = 0 := by simp
  step as ⟨i, ei⟩
  refine spec_bind (put_unsigned_spec _ test 0#usize size i (by omega) (by omega) (by rw [h0, ei, sb, hs]; nlinarith)
    (by simp)) ?_
  rintro ⟨n, b⟩ ⟨-, eb⟩
  simp only [h0, ei, sb, hs, Nat.zero_add, Party.cut, List.drop_zero] at eb
  generalize ((bytes test.val).getD 0 0).val = d at *
  have lb : b.val.length ≤ test.val.length := by
    have := congrArg List.length eb
    have h : (Party.heads (bytes test.val) (1 + d) d B.headerLen (B.headerLen + 4627)).length ≤ d * B.headerLen := by
      rw [Party.heads, List.length_flatMap]
      refine (List.sum_le_card_nsmul _ B.headerLen fun y hy => ?_).trans (by simp)
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
      exact List.length_take_le _ _
    simp only [bytes_length, List.length_append, List.length_take, alloc.vec.Vec.new] at this
    simp at this; nlinarith [min_le_left (1 + d) test.val.length]
  have hs' := hx.sharing
  generalize m.sharing = ms at hs'
  cases e : x.sharing <;> rw [e] at hs' <;> cases hs'
  · step as ⟨r, er⟩
    rw [er, hB, tv, deref_val, eb]
    simp only [alloc.vec.Vec.new, Option.elim, List.append_nil]; rfl
  rename_i sh ms h
  obtain ⟨A, -, -, -, -, hA'⟩ := h.1.shaped
  let row (r c : ℕ) : List Fq := (Mldsa.rq ((sh.key.stock.a.rows.val[r]!).val[c]!)).toList
  have hrow (r c : ℕ) (hr : r < 6) (hc : c < 5) : Holds ((sh.key.stock.a.rows.val[r]!).val[c]!).val (row r c) := by
    have u := (hA' ⟨r, hr⟩).1.2 c hc
    rw [holds_iff]
    refine ⟨by simp [row], fun j hj => ?_⟩
    have hj : j < 256 := by simpa [row] using hj
    exact ⟨u j hj, by simp [row, Mldsa.rq, List.getD_eq_getElem?_getD, hj]⟩
  simp only [clone32, bind_tc_ok]
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec U32 => Holds v.val (List.ofFn ms.t ++ (List.range 6).flatMap fun r =>
    (List.range 5).flatMap (row r)) ∧ v.val.length = 1536 + 6 * 1280) ?_ fun v ev => ?_
  · unfold task.Task.first_view_loop0
    refine index_loop _ (fun r (s : mldsa.verify.PublicKey × alloc.vec.Vec U32) => s.1 = sh.key.stock ∧
      Holds s.2.val (List.ofFn ms.t ++ (List.range r).flatMap fun r => (List.range 5).flatMap (row r)) ∧
      s.2.val.length = 1536 + r * 1280) _ _ _ _ (by simp)
      ⟨rfl, by rw [h0, List.range_zero, List.flatMap_nil, List.append_nil]; exact h.1.vector,
        h.1.vector.length.trans (List.length_ofFn ..)⟩ ?_ ?_
    · rintro r it it' ⟨pk, v⟩ hr e ⟨rfl, h1, h2⟩
      have hr : r.val < 6 := by simpa using hr
      simp only [task.Task.first_view_loop0.body, e, bind_tc_ok]
      unfold task.Task.first_view_loop0_loop0
      refine spec_bind (index_loop _ (fun c (s : alloc.vec.Vec U32) => Holds s.val ((List.ofFn ms.t ++ (List.range r.val).flatMap
        fun r => (List.range 5).flatMap (row r)) ++ (List.range c).flatMap (row r.val)) ∧ s.val.length = 1536 + r.val * 1280 + c * 256)
        (fun s => s.1 = sh.key.stock ∧ Holds s.2.val ((List.ofFn ms.t ++ (List.range r.val).flatMap
        fun r => (List.range 5).flatMap (row r)) ++ (List.range 5).flatMap (row r.val)) ∧ s.2.val.length = 1536 + r.val * 1280 + 1280)
        _ _ _ (by simp) ⟨by rw [h0, List.range_zero, List.flatMap_nil, List.append_nil]; exact h1, h2⟩ ?_ ?_) ?_
      · rintro c it it' s hc e ⟨g1, g2⟩
        have hc : c.val < 5 := by simpa using hc
        simp only [task.Task.first_view_loop0_loop0.body, e, bind_tc_ok]
        step as ⟨a, ea⟩; step as ⟨a1, ea1⟩; step as ⟨s1, es1⟩
        have e1 : s1.val = ((sh.key.stock.a.rows.val[r.val]!).val[c.val]!).val := by
          rw [es1, to_slice_val, ea1, ea, getElem!_pos _ r.val (by scalar_tac), getElem!_pos _ c.val (by scalar_tac)]
        have l1 : s1.val.length = 256 := by rw [es1]; simp
        refine spec_bind (extend_spec' core.clone.CloneU32 (fun _ => rfl) s s1 (by omega)) fun y ey => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
        · rw [ey, List.range_succ (n := c.val), List.flatMap_append, ← List.append_assoc, List.flatMap_singleton, e1]
          exact g1.append (hrow _ _ hr hc)
        · rw [ey, List.length_append]; omega
      · rintro it it' s e g
        simp only [task.Task.first_view_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, g⟩
      rintro ⟨pk, s⟩ ⟨rfl, g1, g2⟩
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, by dsimp only at g2 ⊢; omega⟩
      rw [List.range_succ (n := r.val), List.flatMap_append, ← List.append_assoc, List.flatMap_singleton]; exact g1
    · rintro it it' ⟨pk, v⟩ e ⟨-, g⟩
      simp only [task.Task.first_view_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  refine spec_bind (packed_spec v.deref _ (by rw [deref_val]; exact ev.1) (by rw [← ev.1.length]; omega)) fun p ep => ?_
  step as ⟨a, ea⟩; step as ⟨s2, es2⟩; step as ⟨b1, eb1⟩; step as ⟨r, er⟩
  have em : ((List.range 6).flatMap fun r => (List.range 5).flatMap (row r)) = (List.ofFn fun r => (List.ofFn fun c =>
      (Fips204.ntt (.ofFn (E ms.rho r c))).toList).flatten).flatten := by
    have : ∀ (r : Fin 6) (c : Fin 5), (Fips204.ntt (.ofFn (E ms.rho r c))).toList = row r c := fun r c => by
      rw [← h.1.matrix]
      have : Vector.ofFn (matrixOf sh.key.stock.a r c) = Fips204.intt (Mldsa.rq ((sh.key.stock.a.rows.val[r.val]!).val[c.val]!)) := by
        ext j hj; simp [matrixOf, Fips204.toMat, Mldsa.vq]
      rw [this, Fips204.ntt_intt]
    simp only [this]; rfl
  rw [er, hB, tv, deref_val, eb1, bytes_append, eb, es2, to_slice_val, ea, deref_val, ep, em, of_matrix_val]
  simp only [alloc.vec.Vec.new, Option.elim]
  rfl

/-! ## Copies -/
theorem array_clone' {T : Type} {N : Usize} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = .ok x) (a : Array T N) :
    core.array.CloneArray.clone inst a = .ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => h x)
  exact e
theorem vec_clone' {T : Type} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = .ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = .ok v := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun x _ => h x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem committee_clone (c : task.Committee) : task.Committee.Insts.CoreCloneClone.clone c = .ok c := by
  have := vec_clone' (core.clone.CloneallocvecVec core.clone.CloneU8) vec_clone
  simp [task.Committee.Insts.CoreCloneClone.clone, array_clone, this, lift]
theorem key_clone (k : finish.Key) : finish.Key.Insts.CoreCloneClone.clone k = .ok k := by
  have h1 := array_clone' (N := 256#usize) core.clone.CloneU32 fun _ => rfl
  have h2 (N : Usize) := array_clone' (N := N) (core.clone.CloneArray 256#usize core.clone.CloneU32) h1
  have h3 := array_clone' (N := 8#usize) (core.clone.CloneArray 7#usize (core.clone.CloneArray 256#usize core.clone.CloneU32)) (h2 _)
  simp [finish.Key.Insts.CoreCloneClone.clone, mldsa.verify.PublicKey.Insts.CoreCloneClone.clone,
    mldsa.ring.Matrix.Insts.CoreCloneClone.clone, mldsa.params.Set.Insts.CoreCloneClone.clone, array_clone, clone32, vec_clone, h2, h3, lift]
theorem sharing_clone (s : task.Sharing) : task.Sharing.Insts.CoreCloneClone.clone s = .ok s := by
  simp [task.Sharing.Insts.CoreCloneClone.clone, key_clone, array_clone]
theorem task_clone (x : task.Task) : task.Task.Insts.CoreCloneClone.clone x = .ok x := by
  obtain ⟨k, c, s, a, w, f, t⟩ := x
  cases s <;> cases t <;> simp [task.Task.Insts.CoreCloneClone.clone, task.Kind.Insts.CoreCloneClone.clone, committee_clone,
    sharing_clone, core.option.Option.Insts.CoreCloneClone.clone, circuit.Form.Insts.CoreCloneClone.clone, lift]

/-! ## Stored shares and identities -/
@[step] theorem share_to_bytes_spec (hA : Answers O) (s : task.Share) (m : Party.Share) (hs : ShareIs s m) :
    task.Share.to_bytes s ⦃ z => bytes z.val.val = m.stored O ⦄ := by
  unfold task.Share.to_bytes
  have big := @usize_big
  have := N1_val; have := N2_val
  have p1 : Party.packedLen 1280 = 3680 := rfl
  have p2 : Party.packedLen 1536 = 4416 := rfl
  have p3 : Party.packedLen (5 * 256) = 3680 := rfl
  have p4 : Party.packedLen (6 * 256) = 4416 := rfl
  have lt : s.sharing.key.t.val.length = 1536 := hs.sharing.1.vector.length.trans (List.length_ofFn ..)
  have ls : s.s1.val.length = 1280 := hs.s1.length.trans (List.length_ofFn ..)
  step as ⟨i, ei⟩; rw [N2_val, p2] at ei
  step as ⟨i1, ei1⟩; step as ⟨i2, ei2⟩; rw [N1_val, p1] at ei2
  step as ⟨i3, ei3⟩; step as ⟨i3', ei3'⟩; step as ⟨i4, ei4⟩
  step as ⟨o1, e1⟩
  · simp; omega
  have l1 : o1.val.length = 1 := by rw [e1]; simp
  step as ⟨a, ea⟩; step as ⟨o2, e2⟩
  have l2 : o2.val.length = 65 := by rw [e2, List.length_append, l1, ea]; simp
  step as ⟨b, eb⟩; step as ⟨o3, e3⟩
  have l3 : o3.val.length = 129 := by rw [e3, List.length_append, l2, eb]; simp
  step as ⟨c, ec⟩; step as ⟨o4, e4⟩; step as ⟨l, el⟩
  refine spec_bind (Pₘ := fun d : Slice U8 => d.val = l.val) (by simp [core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index]) fun d ed => ?_
  have l4 : o4.val.length = 161 := by rw [e4, e3, e2, e1, ea, eb, ec]; simp
  step as ⟨o5, e5⟩
  have l5 : o5.val.length = 225 := by rw [e5, List.length_append, l4, ed]; simp
  step as ⟨i6, ei6⟩
  step as ⟨o5', e5'⟩
  have l5' : o5'.val.length = 226 := by rw [e5', List.length_append, l5]; simp
  have k6 : byte i6 = Party.byte m.wide.toNat := by
    have := hs.wide
    rw [ei6]; refine hcast8 ?_
    cases hf : s.form <;> cases hm : m.wide <;> simp_all [read_discriminant, circuit.Form.read_discriminant]
  have h0 : (0#usize).val = 0 := by simp
  refine spec_bind (pack_spec o5' _ _ _ (List.ofFn m.sharing.t) (by simp) (by rw [deref_val]; omega)
    (by rw [deref_val, h0, List.drop_zero, List.take_of_length_le (by omega)]; exact hs.sharing.1.vector)
    (by rw [List.length_ofFn]; omega)) fun o6 e6 => ?_
  have l6 := congrArg List.length e6
  rw [List.length_append, bytes_length, bytes_length, Party.pack_length, List.length_ofFn] at l6
  refine spec_bind (pack_spec o6 _ _ _ (List.ofFn m.s1) (by simp) (by rw [deref_val]; omega)
    (by rw [deref_val, h0, List.drop_zero, List.take_of_length_le (by omega)]; exact hs.s1)
    (by rw [List.length_ofFn]; omega)) fun o7 e7 => ?_
  have l7 := congrArg List.length e7
  rw [List.length_append, bytes_length, bytes_length, Party.pack_length, List.length_ofFn] at l7
  have fields : bytes o7.val = m.bytes := by
    rw [e7, e6, e5', e5, e4, e3, e2, e1, ed, el, ea, eb, ec, ei4, Party.Share.bytes, ← hs.party, ← hs.committee, ← hs.sharing.2,
      ← hs.sharing.1.seed, ← hs.link]
    simp only [bytes_append, bytes_cons, bytes_nil, with_capacity_val, to_slice_val, cast8, List.nil_append, List.cons_append, k6,
      List.append_assoc, List.singleton_append]
  refine spec_bind (hA.digest _ _) fun g eg => ?_
  rw [of_stored_val, deref_val, fields] at eg
  step as ⟨gs, egs⟩
  refine spec_bind (Rust.extend_spec o7 gs (by rw [egs, to_slice_val, g.property]; simp only [UScalar.ofNatCore_val_eq]; omega)) fun o8 e8 => ?_
  step as ⟨z, ez⟩
  rw [ez, e8, egs, bytes_append, fields, to_slice_val, eg, Party.Share.stored]
theorem exists_ofFn {α : Type} {n : ℕ} (w : List α) (h : w.length = n) : ∃ v : Fin n → α, w = List.ofFn v := by
  subst h; exact ⟨w.get, (List.ofFn_get w).symm⟩
/-- What the bytes of a share hold at each place. -/
theorem share_parts (x w : Fin 256) (c n r l : Bytes) (t s : List Fq) (h1 : c.length = 64) (h2 : n.length = 64) (l3 : r.length = 32)
    (h3 : l.length = 64) (ht : t.length = 1536) (hs : s.length = 1280) :
    let b := x :: c ++ n ++ r ++ l ++ [w] ++ Party.pack t ++ Party.pack s
    b.length = 8322 ∧ b.getD 0 0 = x ∧ Party.cut b 1 64 = c ∧ Party.cut b 65 64 = n ∧ Party.cut b 129 32 = r ∧
      Party.cut b 161 64 = l ∧ b.getD 225 0 = w ∧ Party.unpack b 226 1536 = some t ∧ Party.unpack b 4642 1280 = some s := by
  have u1 := Party.unpack_pack (x :: c ++ n ++ r ++ l ++ [w]) (Party.pack s) t
  have u2 := Party.unpack_pack (x :: c ++ n ++ r ++ l ++ [w] ++ Party.pack t) [] s
  have l1 : (Party.pack s).length = 3680 := by rw [Party.pack_length, hs]; rfl
  have l2 : (Party.pack t).length = 4416 := by rw [Party.pack_length, ht]; rfl
  simp only [List.length_append, List.length_cons, List.length_nil, h1, h2, h3, l2, l3, ht, hs, List.append_nil] at u1 u2
  refine ⟨by simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil, h1, h2, h3, l1, l2, l3], rfl, ?_, ?_, ?_, ?_, ?_,
    u1, u2⟩
  all_goals simp [Party.cut, List.append_assoc, List.drop_append, List.take_append, List.drop_eq_nil_of_le, List.take_of_length_le,
    List.getD_eq_getElem?_getD, List.getElem?_append_right, h1, h2, h3, l3]
theorem cut_byte_cut (B : Bytes) (i n k : ℕ) (h : i + n < B.length) :
    Party.cut B i n ++ [B.getD (i + n) 0] ++ Party.cut B (i + n + 1) k = Party.cut B i (n + 1 + k) := by
  have e1 : Party.cut B i n ++ Party.cut B (i + n) 1 = Party.cut B i (n + 1) := by simp only [Party.cut, List.take_add, List.drop_drop]
  have e2 : Party.cut B (i + n) 1 = [B.getD (i + n) 0] := by
    simp only [Party.cut, List.getD_eq_getElem _ _ h]
    rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem h]; rfl
  rw [← e2, e1]; simp only [Party.cut, List.take_add, List.drop_drop, show i + (n + 1) = i + n + 1 by omega]
/-- Reading the fields: exactly the fields of a share whose key ExpandA expands. -/
theorem share_from_fields_spec (b : Slice U8) :
    task.Share.from_fields b ⦃ r => (∀ s ∈ r, ∃ m, ShareIs s m ∧ m.bytes = bytes b.val ∧ m.party < 256) ∧
      (∀ m : Party.Share, m.bytes = bytes b.val → m.party < 256 → Ends m.sharing.rho → m.committee.length = 64 →
        m.sharing.name.length = 64 → m.link.length = 64 → ∃ s ∈ r, ShareIs s m) ⦄ := by
  have big := @usize_big
  have := N1_val; have := N2_val
  have p1 : Party.packedLen 1280 = 3680 := rfl
  have p2 : Party.packedLen 1536 = 4416 := rfl
  have parts (m : Party.Share) (e : m.bytes = bytes b.val) (h1 : m.committee.length = 64) (h2 : m.sharing.name.length = 64)
      (h3 : m.link.length = 64) : b.val.length = 8322 ∧ (bytes b.val).getD 0 0 = Party.byte m.party ∧
      Party.cut (bytes b.val) 1 64 = m.committee ∧ Party.cut (bytes b.val) 65 64 = m.sharing.name ∧
      Party.cut (bytes b.val) 129 32 = List.ofFn m.sharing.rho ∧ Party.cut (bytes b.val) 161 64 = m.link ∧
      (bytes b.val).getD 225 0 = Party.byte m.wide.toNat ∧
      Party.unpack (bytes b.val) 226 1536 = some (List.ofFn m.sharing.t) ∧ Party.unpack (bytes b.val) 4642 1280 = some (List.ofFn m.s1) := by
    rw [← bytes_length, ← e]
    exact share_parts _ _ _ _ _ _ _ _ h1 h2 (List.length_ofFn ..) h3 (List.length_ofFn ..) (List.length_ofFn ..)
  unfold task.Share.from_fields
  step as ⟨i, ei⟩; rw [N2_val, p2] at ei
  step as ⟨i1, ei1⟩; step as ⟨i2, ei2⟩; rw [N1_val, p1] at ei2
  step as ⟨i3, ei3⟩
  split <;> rename_i hl
  · exact (spec_ok _).2 ⟨nofun, fun m e _ _ h1 h2 h3 => absurd (parts m e h1 h2 h3).1 (by scalar_tac)⟩
  have hl : b.val.length = 8322 := by scalar_tac
  step as ⟨i5, ei5⟩
  have e225 : i5.val = ((bytes b.val).getD 225 0).val := by
    rw [ei5, List.getD_eq_getElem _ _ (by simp; omega)]; simp [bytes]
  have fb (m : Party.Share) (e : m.bytes = bytes b.val) (h1 : m.committee.length = 64) (h2 : m.sharing.name.length = 64)
      (h3 : m.link.length = 64) : i5.val = m.wide.toNat := by
    rw [e225, (parts m e h1 h2 h3).2.2.2.2.2.2.1]; cases m.wide <;> rfl
  split <;> rename_i h5
  · refine (spec_ok _).2 ⟨nofun, fun m e _ _ h1 h2 h3 => absurd (fb m e h1 h2 h3) ?_⟩
    have : 1 < i5.val := by scalar_tac
    cases m.wide <;> simp <;> omega
  have h5 : i5.val ≤ 1 := by scalar_tac
  step as ⟨a, ea⟩; step as ⟨o, eo⟩
  rw [N2_val] at eo
  generalize hu : Party.unpack (bytes b.val) 226 1536 = u at eo
  cases eo with
  | none =>
    simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact (spec_ok _).2 ⟨nofun, fun m e _ _ h1 h2 h3 => by rw [(parts m e h1 h2 h3).2.2.2.2.2.2.2.1] at hu; cases hu⟩
  | @some t w ht =>
  obtain ⟨w1, w2, -⟩ := Party.unpack_some hu
  obtain ⟨tv, etv⟩ := exists_ofFn (n := 6 * 256) w w1
  rw [etv] at ht w2 hu
  simp only [branch_some, bind_tc_ok]
  refine spec_bind (expands.2 a t.deref) fun k ⟨k1, k2⟩ => ?_
  have er : List.ofFn (Rust.fixed 32 a.val) = Party.cut (bytes b.val) 129 32 := (ofFn_fixed 32 _ a.property).trans ea
  cases k with
  | none =>
    simp only [branch_none, bind_tc_ok, from_residual_eq]
    refine (spec_ok _).2 ⟨nofun, fun m e _ hE h1 h2 h3 => ?_⟩
    rw [(parts m e h1 h2 h3).2.2.2.2.1, List.ofFn_inj] at er
    exact absurd (k1.2 ⟨er ▸ hE, tv, by rw [deref_val]; exact ht⟩) nofun
  | some k =>
  have hk := k2 k rfl tv (by rw [deref_val]; exact ht)
  simp only [branch_some, bind_tc_ok]
  step as ⟨j, ej⟩; rw [N2_val, p2] at ej
  step as ⟨j1, ej1⟩; step as ⟨o, eo⟩
  rw [N1_val, show j1.val = 4642 by omega] at eo
  generalize hs : Party.unpack (bytes b.val) 4642 1280 = u at eo
  cases eo with
  | none =>
    simp only [branch_none, bind_tc_ok, from_residual_eq]
    exact (spec_ok _).2 ⟨nofun, fun m e _ _ h1 h2 h3 => by rw [(parts m e h1 h2 h3).2.2.2.2.2.2.2.2] at hs; cases hs⟩
  | @some s w hw =>
  obtain ⟨s1, s2, -⟩ := Party.unpack_some hs
  obtain ⟨sv, esv⟩ := exists_ofFn (n := 5 * 256) w s1
  rw [esv] at hw s2 hs
  simp only [branch_some, bind_tc_ok]
  step as ⟨l, el⟩; step as ⟨z, ez⟩; step as ⟨i8, ei8⟩
  have e8 : i8 = i5 := by rw [ei8, ei5]
  have hf : (if i8 = 0#u8 then .ok circuit.Form.Short else .ok circuit.Form.Wide : Result circuit.Form) ⦃ f =>
      (f = .Wide ↔ i5.val = 1) ⦄ := by
    split <;> rename_i hz <;> refine (spec_ok _).2 ?_
    · have : i5.val = 0 := by rw [← e8, hz]; rfl
      exact ⟨nofun, fun h1 => by omega⟩
    · have : i5.val ≠ 0 := fun h0 => hz (by rw [e8]; exact UScalar.eq_of_val_eq (by rw [h0]; rfl))
      exact ⟨fun _ => by omega, fun _ => rfl⟩
  refine spec_bind hf fun form hform => ?_
  have hn := digest_at_spec b 65#usize (by simp; omega)
  have hc := digest_at_spec b 1#usize (by simp; omega)
  refine spec_bind hn fun n en => ?_
  refine spec_bind hc fun c ec => ?_
  replace en : bytes n.val = Party.cut (bytes b.val) 65 64 := en
  replace ec : bytes c.val = Party.cut (bytes b.val) 1 64 := ec
  step as ⟨x, ex⟩; step as ⟨y, ey⟩
  have ey : y.val = ((bytes b.val).getD 0 0).val := by
    rw [ey, ex, List.getD_eq_getElem _ _ (by simp; omega)]; simp [bytes]
  have wb : Party.byte (decide (i5.val = 1)).toNat = (bytes b.val).getD 225 0 := by
    apply Fin.ext; rw [← e225]; by_cases h1 : i5.val = 1 <;> simp [h1, Party.byte] <;> omega
  refine ⟨fun s hs => ?_, fun m e hp _ h1 h2 h3 => ⟨_, rfl, ?_⟩⟩
  · obtain rfl := Option.some.inj hs
    refine ⟨⟨⟨Rust.fixed 32 a.val, tv, bytes n.val⟩, bytes c.val, y.val, decide (i5.val = 1), sv, bytes z.val.val⟩,
      ⟨⟨hk, rfl⟩, rfl, rfl, by simp [hform], hw, rfl⟩, ?_, ey ▸ Fin.is_lt _⟩
    have lb : (bytes b.val).length = 8322 := by rw [bytes_length, hl]
    simp only [Party.Share.bytes, er, w2, s2, ez, el, en, ec, ey, p1, p2, wb]
    generalize bytes b.val = B at lb
    have cat (i n k : ℕ) : Party.cut B i n ++ Party.cut B (i + n) k = Party.cut B i (n + k) := by
      simp only [Party.cut, List.take_add, List.drop_drop]
    obtain ⟨h, T, rfl⟩ : ∃ h T, B = h :: T := by cases B; · cases lb
                                                 exact ⟨_, _, rfl⟩
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append, cat 1, cat 1 128,
      cat 1 160, List.append_assoc _ (Party.cut _ 226 4416), cat 226 4416, show (160 + 64 : ℕ) = 224 from rfl, cut_byte_cut _ 1 224 8096 (by simp at lb ⊢; omega)]
    refine congrArg₂ _ (Fin.ext (by simp [Party.byte])) (List.take_of_length_le ?_)
    simp only [List.length_cons] at lb; simp only [List.drop_succ_cons, List.drop_zero]; omega
  · obtain ⟨-, q1, q2, q3, q4, q5, q8, q6, q7⟩ := parts m e h1 h2 h3
    rw [q4, List.ofFn_inj] at er
    rw [hu, Option.some.injEq, List.ofFn_inj] at q6
    rw [hs, Option.some.injEq, List.ofFn_inj] at q7
    have w5 := fb m e h1 h2 h3
    exact ⟨⟨er ▸ q6 ▸ hk, en.trans q3⟩, ec.trans q2, by rw [ey, q1]; exact Nat.mod_eq_of_lt hp,
      by rw [hform, w5]; cases m.wide <;> simp, q7 ▸ hw, by rw [ez]; exact el.trans q5⟩
/-- Reading stored bytes: exactly the fields of such a share, followed by their digest. -/
@[step] theorem share_from_bytes_spec (hA : Answers O) (b : Slice U8) :
    task.Share.from_bytes b ⦃ r => (∀ s ∈ r, ∃ m, ShareIs s m ∧ m.stored O = bytes b.val ∧ m.party < 256) ∧
      (∀ m : Party.Share, m.stored O = bytes b.val → m.party < 256 → Ends m.sharing.rho → m.committee.length = 64 →
        m.sharing.name.length = 64 → m.link.length = 64 → ∃ s ∈ r, ShareIs s m) ⦄ := by
  have head (n : Usize) (h : n.val ≤ b.val.length) : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) b ⟨n⟩ ⦃ t =>
      t.val = b.val.take n.val ⦄ := spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ b h) fun _ h => h.1
  have parts (m : Party.Share) (e : m.stored O = bytes b.val) (h1 : m.committee.length = 64) (h2 : m.sharing.name.length = 64)
      (h3 : m.link.length = 64) : b.val.length = 8386 ∧ m.bytes = (bytes b.val).take 8322 ∧ O.digest 26 m.bytes = (bytes b.val).drop 8322 := by
    have l : m.bytes.length = 8322 :=
      (share_parts _ _ _ _ _ _ _ _ h1 h2 (List.length_ofFn ..) h3 (List.length_ofFn ..) (List.length_ofFn ..)).1
    have e1 : m.bytes = (bytes b.val).take 8322 := by rw [← e, Party.Share.stored, List.take_left' l]
    have e2 : O.digest 26 m.bytes = (bytes b.val).drop 8322 := by rw [← e, Party.Share.stored, List.drop_left' l]
    have lb := congrArg List.length e
    rw [Party.Share.stored, List.length_append, l, bytes_length] at lb
    obtain ⟨t, -, et⟩ := spec_imp_exists (head 8322#usize (by simp; omega))
    obtain ⟨g, -, eg⟩ := spec_imp_exists (hA.digest message.OF_STORED t)
    rw [of_stored_val, et, bytes_take, show (8322#usize).val = 8322 by simp, ← e1] at eg
    have lg := congrArg List.length eg
    rw [bytes_length, g.property] at lg
    exact ⟨by simp at lg; omega, e1, e2⟩
  unfold task.Share.from_bytes
  dsimp only
  split <;> rename_i hl
  · exact (spec_ok _).2 ⟨nofun, fun m e _ _ h1 h2 h3 => absurd (parts m e h1 h2 h3).1 (by scalar_tac)⟩
  have hl : 64 ≤ b.val.length := by scalar_tac
  step as ⟨n, en⟩
  have en : n.val + 64 = b.val.length := by scalar_tac
  refine spec_bind (head n (by omega)) fun t et => spec_bind (hA.digest _ _) fun g eg => ?_
  rw [of_stored_val, et, bytes_take] at eg
  refine spec_bind (digest_at_spec b n (by omega)) fun d ed => spec_bind (wire_same_spec g d) fun same es => ?_
  have ed : bytes d.val = (bytes b.val).drop n.val := by
    rw [ed, Party.cut, List.take_of_length_le (by rw [List.length_drop, bytes_length]; omega)]
  split <;> rename_i hs
  · have hs : g = d := of_decide_eq_true (es ▸ hs)
    refine spec_bind (head n (by omega)) fun u eu => spec_mono (share_from_fields_spec u) fun r ⟨h1, h2⟩ => ⟨fun s hr => ?_, fun m e hp hE c1 c2 c3 => ?_⟩
    · obtain ⟨m, a1, a2, a3⟩ := h1 s hr
      rw [eu, bytes_take] at a2
      exact ⟨m, a1, by rw [Party.Share.stored, a2, ← eg, hs, ed, List.take_append_drop], a3⟩
    · obtain ⟨q1, q2, -⟩ := parts m e c1 c2 c3
      exact h2 m (by rw [eu, bytes_take, show n.val = 8322 by omega, q2]) hp hE c1 c2 c3
  · refine (spec_ok _).2 ⟨nofun, fun m e _ _ c1 c2 c3 => absurd ?_ hs⟩
    obtain ⟨q1, q2, q3⟩ := parts m e c1 c2 c3
    have n8 : n.val = 8322 := by omega
    rw [es, decide_eq_true_iff]
    exact Aeneas.Std.Array.ext _ _ (bytes_inj.1 (by rw [eg, ed, n8, ← q2, q3]))
@[step] theorem identity_new_spec (seed : Array U8 64#usize) :
    task.Identity.new seed ⦃ r => (r.isSome ↔
        (Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used ((bytes seed.val).take 32)).isSome) ∧
      ∀ id ∈ r, Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used ((bytes seed.val).take 32) =
        some (bytes id.public.val, bytes id.secret.val) ∧ bytes id.coins.val = (bytes seed.val).drop 32 ⦄ := by
  unfold task.Identity.new
  have ib : task.ID_BYTES.val = 2592 := by unfold task.ID_BYTES; rfl
  step as ⟨p, _, ep⟩; step as ⟨i, ei⟩; step as ⟨k, _, ek⟩; step as ⟨s, es⟩; step as ⟨a, ea⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (Mldsa.keygen_spec .MlDsa87 a _ _) ?_
  rintro ⟨b, pk, sk⟩ ⟨h1, -, h3⟩
  have e0 : bytes a.val = (bytes seed.val).take 32 := by rw [ea, es, to_slice_val]; rfl
  step as ⟨c, ec⟩
  have e1 : bytes c.val = (bytes seed.val).drop 32 := by
    rw [ec, to_slice_val]; exact List.take_of_length_le (by simp)
  rw [e0] at h1 h3
  have h1 : b = true ↔ (Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used ((bytes seed.val).take 32)).isSome :=
    h1.trans ⟨fun h => h.2.2, fun h => ⟨ep.trans ib, ek.trans ei, h⟩⟩
  cases b
  · exact (spec_ok _).2 ⟨h1, nofun⟩
  · refine (spec_ok _).2 ⟨h1, fun id hid => ?_⟩
    obtain rfl := Option.some.inj hid
    exact ⟨h3 rfl, e1⟩
@[step] theorem identity_sign_spec (me : task.Identity) (purpose : Slice U8) (what : Array U8 64#usize) (hedge : Array U8 64#usize)
    (hA : Answers O) :
    task.Identity.sign_under me purpose what hedge ⦃ s => bytes s.val =
      O.sign (bytes me.secret.val) (bytes purpose.val) (bytes what.val)
        (O.signCoins (bytes me.coins.val) (O.digest 10 (bytes me.public.val)) (bytes hedge.val) (bytes what.val)) ⦄ := by
  unfold task.Identity.sign_under
  step*
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (Mldsa.sign_spec .MlDsa87 me.secret.deref purpose s2 coins _) ?_
  rintro ⟨b, r⟩ ⟨a1, a2, a3⟩
  refine (spec_ok _).2 ?_
  have ec : bytes coins.val = O.signCoins (bytes me.coins.val) (O.digest 10 (bytes me.public.val)) (bytes hedge.val) (bytes what.val) := by
    rw [coins_post, a_post, deref_val, of_identity_val]
  have ew : bytes s2.val = bytes what.val := by rw [s2_post, to_slice_val]
  have ek : (me.secret.deref).val = me.secret.val := deref_val _
  have hsl : (sig.slice).val.length = 4627 := by
    show sig.val.length = 4627; rw [sig_post, List.length_replicate]; unfold task.ID_SIG_BYTES; rfl
  rw [hA.sign, ← ec, ← ew]
  rw [ek] at a1 a3
  have p87 : Mldsa.par mldsa.params.Set.MlDsa87 = Fips204.ml87 := rfl
  rw [p87] at a1 a3
  have s87 : Fips204.ml87.sigLen = 4627 := rfl
  simp only [hsl, s87, true_and] at a1
  show bytes r.val = _
  cases b with
  | true =>
    have := a3 rfl
    split_ifs with hk
    · rw [this]; rfl
    · exact absurd (a1.1 rfl).1 (by rw [bytes_length] at hk; exact hk)
  | false =>
    rw [a2 rfl]
    have hz : bytes sig.slice.val = Party.zeros 4627 := by
      show bytes sig.val = _
      rw [sig_post, bytes, List.map_replicate]; unfold task.ID_SIG_BYTES; rfl
    rw [hz]
    split_ifs with hk
    · have : (Fips204.sign Fips204.ml87 Fips204.real Mldsa.used (bytes me.secret.val) (bytes s2.val) (bytes purpose.val)
          (bytes coins.val)).join = none := by
        by_contra hn
        have := (a1.2 ⟨by rw [bytes_length] at hk; exact hk, Option.isSome_iff_ne_none.2 hn⟩)
        cases this
      rw [this]; rfl
    · rfl
omit X in
theorem reserved_spec (context : Slice U8) : task.reserved context ⦃ b => b = true ↔ Party.text "gyre/" <+: bytes context.val ⦄ := by
  unfold task.reserved
  have l5 : (Party.text "gyre/").length = 5 := rfl
  dsimp only
  split <;> rename_i h
  swap
  · exact (spec_ok _).2 ⟨nofun, fun g => by have := g.length_le; rw [l5, bytes_length] at this; scalar_tac⟩
  have ll : message.LINK.val.length = 9 := by unfold message.LINK; rfl
  step as ⟨s, es⟩
  step as ⟨s1, es1⟩
  have e1 : bytes s1.val = Party.text "gyre/" := by rw [es1]; unfold message.LINK; rfl
  have e0 : bytes s.val = (bytes context.val).take 5 := by rw [es, ← bytes_take]; rfl
  rw [slice_eq]
  refine (spec_ok _).2 ?_
  rw [decide_eq_true_eq, ← bytes_inj, e0, e1, List.prefix_iff_eq_take, l5, eq_comm]
theorem host_sign_spec (me : task.Identity) (context : Slice U8) (what hedge : Array U8 64#usize) (hA : Answers O) :
    task.Identity.sign me context what hedge ⦃ s => bytes s.val = if Party.text "gyre/" <+: bytes context.val then Party.zeros 4627 else
      O.sign (bytes me.secret.val) (bytes context.val) (bytes what.val)
        (O.signCoins (bytes me.coins.val) (O.digest 10 (bytes me.public.val)) (bytes hedge.val) (bytes what.val)) ⦄ := by
  unfold task.Identity.sign
  refine spec_bind (reserved_spec context) fun b eb => ?_
  split <;> rename_i h
  · rw [if_pos (eb.1 h)]
    step as ⟨v, ev⟩
    rw [ev, bytes, List.map_replicate]; unfold task.ID_SIG_BYTES; rfl
  · rw [if_neg fun g => h (eb.2 g)]
    exact identity_sign_spec me context what hedge hA
/-- The signature of `sign_under`, with the purpose as a string. -/
theorem identity_sign_eq (me : task.Identity) (hedge : Array U8 64#usize) (p : String) (what : Bytes) :
    O.sign (bytes me.secret.val) (Party.text p) what
      (O.signCoins (bytes me.coins.val) (O.digest 10 (bytes me.public.val)) (bytes hedge.val) what) =
      (identity me (bytes hedge.val)).sign O p what := rfl
theorem attempts_some {α : Type} {p : Fips204.Params} {f : ℕ → Option (Option α)} {a : α} :
    ∀ n k, Fips204.attempts p f n k = some a → ∃ j, f j = some (some a)
  | 0, _, h => nomatch h
  | n + 1, k, h => by
    unfold Fips204.attempts at h
    rcases e : f k with _ | _ | b <;> rw [e] at h
    · cases h
    · exact attempts_some n _ h
    · exact ⟨k, e.trans (congrArg _ h)⟩
/-- Each signature has 4,627 bytes. -/
theorem sign_length (hA : Answers O) (sk ctx m rnd : Bytes) : (O.sign sk ctx m rnd).length = 4627 := by
  rw [hA.sign]
  have z : (Party.zeros 4627).length = 4627 := List.length_replicate
  split; swap
  · exact z
  rcases e : (Fips204.sign Fips204.ml87 Fips204.real Mldsa.used sk m ctx rnd).join with _ | σ
  · exact z
  have hc : ctx.length ≤ 255 := by
    by_contra hc; rw [Fips204.sign, if_pos (by omega)] at e; cases e
  rw [Mldsa.sign_join_eq _ _ _ _ _ hc, Fips204.signMu] at e
  obtain ⟨A, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨ct, z, h⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨j, e1⟩ := attempts_some _ _ e1
  have : ct.length = 64 := by
    unfold Fips204.attempt at e1
    obtain ⟨c, -, e1⟩ := Option.bind_eq_some_iff.1 e1
    dsimp only at e1
    split_ifs at e1
    · cases e1
    · cases e1
    · rw [← (Prod.mk.inj (Option.some.inj (Option.some.inj e1))).1]; exact List.length_ofFn
  obtain rfl := Option.some.inj e
  simp only [Option.getD_some, Fips204.sigEncode, List.length_append, Fips204.hintBitPack_length, List.length_flatMap,
    Fips204.bitPack_length, List.map_const', List.sum_replicate, Vector.length_toList, this]
  decide
theorem identity_sign_length (hA : Answers O) (me : Party.Identity) (p : String) (what : Bytes) : (me.sign O p what).length = 4627 :=
  sign_length hA ..
end Refine.Gyre
