import Refine.MoulinMajorityFull.Proof.FipsExpand
import Refine.MoulinMajorityFull.Proof.FipsKey
import Refine.MoulinMajorityFull.Proof.KeyShareCommittee
import Refine.MoulinMajorityFull.Proof.KeyShareOut
/-! # Keys and reports of key_share.rs -/
open Common Shared.Gauss MoulinMajority
open _root_.Rust moulin_majority_full.key_share
set_option linter.unnecessarySeqFocus false
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code ControlFlow Shared.Games
open Moulin.Engine (nth)
attribute [local irreducible] pack unpack

/-- The Rust key k is the key of rho and T, with the matrix that ExpandA gives at the tables. -/
def KeyIs (X : Tables) (k : fips.PublicKey) (rho : Key) (T : Vec 6 Fq) : Prop := PublicKeyIs k rho (X.ora (.a rho)) T
structure ReportIs (X : Tables) (p : Report) (r : Approvals.Report) : Prop where
  committee : bytes p.committee.val = r.committee
  called : bytes p.«name».val = r.«name»
  key : KeyIs X p.key r.rho r.t
  old : (p.old.map (bytes ·.val)).getD [] = r.origin

theorem Code.holdsQ_of_below {n : ℕ} {l : List U32} {x : Fin n → Fq} (h : Rust.Below q l x) : HoldsQ l n (ofQ (nth x)) := by
  rw [HoldsQ, h]
  exact List.ext_getElem (by simp) fun i h1 _ => by simp [ofQ, nth, show i < n by simpa using h1]
theorem Code.below_of_holdsQ {n : ℕ} {l : List U32} {x : Vals} (h : HoldsQ l n x) : Rust.Below q l fun i : Fin n => (x i).2 := by
  rw [Rust.Below, h]
  exact List.ext_getElem (by simp) fun i _ _ => by simp
theorem Code.packT_of (x : Vals) : packT (fun i => (x i).2) = pack [(true, 1536)] x :=
  Byte.pack_congr _ _ _ (fun i hi => absurd hi (Nat.not_lt_zero _)) fun i hi => by
    have : i < 1536 := hi
    simp [ofQ, nth, this]
theorem KeyIs.rho {X k rho T} (h : KeyIs X k rho T) : bytes k.matrix.rho.val = List.ofFn rho := by
  rw [← h.1.1]; exact (ofFn_fixed 32 _ k.matrix.rho.property).symm
theorem Code.write_t_spec {X k rho T} (h : KeyIs X k rho T) : write_t k ⦃ r => bytes r.val = packT T ⦄ := by
  simp only [write_t, fips.PublicKey.impl.t, bind_tc_ok]
  exact Out.write_q (n := 1536) (by rw [deref_val]; exact holdsQ_of_below h.2.1) (by decide)
theorem Code.old_name_spec (s : Slice U8) : old_name s ⦃ r =>
    r.elim (¬ (bytes s.val = [] ∨ (bytes s.val).length = 64)) fun o => (o.map (bytes ·.val)).getD [] = bytes s.val ⦄ := by
  unfold old_name
  step as ⟨e, he⟩
  split
  · next yes => exact (spec_ok _).2 (by have : s.val = [] := by simpa [yes] using he
                                        rw [this]; rfl)
  next no =>
  step as ⟨o, ho⟩
  rcases o with _ | a <;> first | refine attempt_none rfl ?_ | (refine attempt_some ?_; dsimp only)
  · refine (spec_ok _).2 ?_
    rintro (c | c)
    · exact no (by simp [he, bytes_injective (a₂ := []) c])
    · exact ho (by simpa using c)
  · exact (spec_ok _).2 (congrArg bytes ho)

variable [X : MoulinMajority.Rust.Ext] {k : fips.PublicKey} {rho : Key} {T : Vec 6 Fq}
theorem Code.image_spec (h : KeyIs X.toTables k rho T) : key_share.image k ⦃ r => bytes r.val = X.imageOf rho T ⦄ := by
  have lt := h.2.1.length
  simp only [key_share.image, fips.PublicKey.impl.t, fips.PublicKey.impl.matrix, bind_tc_ok]
  refine spec_bind Out.len_l fun n hn => ?_
  step as ⟨s, hs, _⟩
  · rw [Slice.length, deref_val, lt, hn]; decide
  have hv : Rust.Below q s.val fun n : Fin (5 * 256) => (ofQ (nth T) n).2 := by
    refine below_of_holdsQ ?_
    rw [HoldsQ, hs, List.slice_zero_j, deref_val, nats, List.map_take, ← nats, holdsQ_of_below h.2.1, ← List.map_take,
      List.take_range, hn]
    rfl
  refine spec_bind (Fips.times_spec h.1 hv) fun p hp => ?_
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, Std.lift, bind_tc_ok]
  refine spec_bind (Out.write_q (n := 1536) (by rw [deref_val]; exact holdsQ_of_below hp) (by decide)) fun w hw => ?_
  refine spec_mono (hashed_spec (spells_toStr _ (by decide +kernel)) _) fun a ha => ?_
  rw [ha, Tables.imageOf, packT, ← hw]
  simp [Rust.parts, Array.make]
theorem key_hash_spec (h : KeyIs X.toTables k rho T) : key_hash k ⦃ r => bytes r.val = X.keyHash rho T ⦄ := by
  simp only [key_hash, fips.PublicKey.impl.matrix, fips.Matrix.impl.rho, Std.lift, bind_tc_ok]
  refine spec_bind (write_t_spec h) fun t ht => spec_bind (image_spec h) fun i hi => ?_
  refine spec_mono (hashed_spec (spells_toStr _ (by decide +kernel)) _) fun a ha => ?_
  rw [ha, Tables.keyHash, ← h.rho, ← ht, ← hi]
  simp [Rust.parts, Array.make]
theorem holding_spec (y : Slice U8) : holding y ⦃ r => bytes r.val = X.holding (bytes y.val) ⦄ := by
  have := Code.usize_big
  unfold holding HOLDS
  step as ⟨v, hv⟩
  · rw [Code.with_capacity_val, List.length_nil]; omega
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (hashed_spec (spells_toStr _ (by decide +kernel)) _) fun a ha => ?_
  step as ⟨r, hr⟩
  · rw [hv]; simp; omega
  rw [hr, hv, bytes_append, Code.to_slice_val, ha]
  simp [Rust.parts, Array.make, Tables.holding]
  rfl
theorem Code.read_key_spec (a t : Slice U8) : read_key a t ⦃ o =>
    o.elim (∀ (rho : Key) T, bytes a.val = List.ofFn rho → bytes t.val ≠ packT T) fun k =>
      ∃ rho T, bytes a.val = List.ofFn rho ∧ bytes t.val = packT T ∧ KeyIs X.toTables k rho T ⦄ := by
  unfold read_key core.array.TryFromArrayCopySlice.try_from
  split
  swap
  · next no =>
    simp only [bind_tc_ok, core.result.Result.ok]
    exact attempt_none rfl ((spec_ok _).2 fun rho T e _ => no (by have := congrArg List.length e; simpa using this))
  next yes =>
  simp only [bind_tc_ok, core.result.Result.ok]
  refine attempt_some ?_
  dsimp only
  refine spec_bind Out.len_k fun n hn => spec_bind (Out.of_q n) fun v hv => ?_
  rw [hn] at hv
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Out.fits_spec hv (by decide) _ (by simp [Array.make]) t) fun c hc => ?_
  split
  swap
  · next no => exact (spec_ok _).2 fun rho T _ e => no (hc.2 ⟨_, e⟩)
  next fit =>
  obtain ⟨x, hx⟩ := hc.1 fit
  refine spec_bind (Fips.expand_spec _) fun m hm => spec_bind (Out.read_q hx (by decide)) fun w hw => ?_
  refine spec_bind (Fips.new_spec hm (below_of_holdsQ (n := 6 * 256) hw)) fun k hk => (spec_ok _).2 ⟨_, _, ?_, ?_, hk⟩
  · rw [Array.from_val]; exact (ofFn_fixed 32 _ (by simpa using yes)).symm
  · exact hx.trans (packT_of x).symm
end Refine.MoulinMajorityFull
