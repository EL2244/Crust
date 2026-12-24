import Refine.RimeWider.Proof.Measured.Base
import Refine.RimeWider.Proof.Session
import Refine.RimeWider.Proof.Keys.Parts
/-! # The calls of a signer for a list of sets -/
noncomputable section
namespace Refine.RimeWider.Measured
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (vec_index slice_index slice_range get_set)
open Finset (range Icc)
open Session (try_ok try_err passed_on need_pos need_neg refuses)

theorem listed_spec (l : Slice U64) (s : U64) : lists.listed l s ⦃ b => b = true ↔ s ∈ l.val ⦄ := by
  unfold lists.listed lists.listed_loop
  refine index_loop _ (fun k (f : Bool) => f = true ↔ s ∈ l.val.take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' f hm e I
    have hm : m.val < l.val.length := by simpa using hm
    simp only [lists.listed_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_index l m hm) fun w ew => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Load.take_succ_get _ hm, List.mem_append, ← I, ← ew, Bool.or_eq_true, decide_eq_true_eq, List.mem_singleton, eq_comm (a := w)]
  · rintro it it' f e I
    simp only [lists.listed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
theorem all_same_spec (l : Slice U64) (s : U64) : party.all_same l s ⦃ b => b = true ↔ ∀ t ∈ l.val, t = s ⦄ := by
  unfold party.all_same party.all_same_loop
  refine index_loop _ (fun k (f : Bool) => f = true ↔ ∀ t ∈ l.val.take k, t = s) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro m it it' f hm e I
    have hm : m.val < l.val.length := by simpa using hm
    simp only [party.all_same_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_index l m hm) fun w ew => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Load.forall_take_succ _ hm, ← I, ← ew, Bool.and_eq_true, decide_eq_true_eq]
  · rintro it it' f e I
    simp only [party.all_same_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
theorem copy_longs (v : alloc.vec.Vec Long) :
    alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize core.clone.CloneI64) v ⦃ y => y = v ⦄ := by
  rw [Rows.clone_vec _ v fun z => ?_]
  · exact (spec_ok _).2 rfl
  obtain ⟨z', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 z fun _ _ => rfl)
  exact e

variable [rime_wider.Ext] {φ : Fns} {Λ : List Parties} {x : party.Signer} {a : Signer}
section
variable (h : IsListed φ Λ x a)
include h
omit [rime_wider.Ext] in
theorem serves_eq (s : U64) : x.serves s = ok (decide (setOf s.val ∈ Λ)) := by
  obtain ⟨v, ev, el⟩ := h.listed
  obtain ⟨b, e, hb⟩ := spec_imp_exists (listed_spec v.deref s)
  unfold party.Signer.serves
  rw [ev]
  dsimp only
  rw [e, Bool.eq_iff_iff.2 (hb.trans _)]
  rw [decide_eq_true_eq, ← el, deref_val, List.mem_map]
  exact ⟨fun k => ⟨s, k, rfl⟩, fun ⟨t, k, e⟩ => setOf_inj e ▸ k⟩
theorem share_in (s : U64) (hs : setOf s.val ∈ Λ) : x.share s ⦃ y => Both φ a.g.ρ a.piece a.noise a.i y (setOf s.val) ⦄ := by
  rcases h.data with ⟨k, -⟩ | ⟨-, t, ⟨y, z⟩, ef, el, hb⟩
  · exact share_spec k s (h.holding _ hs)
  · obtain rfl : s = t := setOf_inj (by simpa [el] using hs)
    unfold party.Signer.share
    rw [ef]
    refine spec_bind (Pₘ := fun _ => True) (by simp [massert]) fun _ _ => spec_bind (copy_longs y) fun _ e1 => spec_bind (wiped_new_spec _ _) fun _ e2 =>
      spec_bind (copy_longs z) fun _ e3 => spec_bind (wiped_new_spec _ _) fun _ e4 => (spec_ok _).2 ?_
    rw [e2, e1, e4, e3]; exact hb
/-- The key check on a list. With one set kept, the check runs on its rest even for the empty list. -/
theorem checked_in_spec (l : Slice U64) (hl : l.val.length < 2 ^ 31) : x.checked_in l ⦃ b => b = true ↔
    (∀ s ∈ l.val, (a.g.ρ.Quorum (setOf s.val) ∧ a.i ∈ setOf s.val) ∧ KeyCheck a.g.ρ (a.rest φ (setOf s.val)) ∧
      (Cached Λ a.g.ρ → setOf s.val ∈ Λ)) ∧ (Cached Λ a.g.ρ → ∀ S ∈ Λ, KeyCheck a.g.ρ (a.rest φ S)) ⦄ := by
  rcases h.data with ⟨k, nc⟩ | ⟨c, t, ⟨y, z⟩, ef, el, hb⟩
  · exact spec_mono (Load.checked_in_spec k l hl) fun b hb => by simp only [hb, nc, false_imp_iff, and_true]
  · have hr := h.group.row
    unfold party.Signer.checked_in
    refine spec_bind (quorums_spec _ _ l x.i (by rw [hr.sizes.2.2.1]; exact (tame hr.listed).sizes.2.2.1)) fun b eb => ?_
    rw [hr.sizes.2.2.1, hr.sizes.2.1, h.party.1] at eb
    have eq : b = true ↔ ∀ s ∈ l.val, a.g.ρ.Quorum (setOf s.val) ∧ a.i ∈ setOf s.val := by
      rw [eb]; simp only [Row.Quorum, and_assoc]
    simp only [c, true_imp_iff]
    simp only [el, List.mem_singleton, forall_eq]
    split_ifs with c1
    · rw [ef]
      refine spec_bind (all_same_spec l t) fun b1 e1 => ?_
      split_ifs with c2
      · refine spec_mono (passes_spec hr z hb.2.1 hb.2.2.2) fun b2 e2 => e2.trans ⟨fun k => ⟨fun s hs => ?_, k⟩, And.right⟩
        rw [e1.1 c2 s hs]
        exact ⟨e1.1 c2 s hs ▸ eq.1 c1 s hs, k, rfl⟩
      · exact (spec_ok _).2 ⟨fun k => (by cases k), fun k => absurd (e1.2 fun s hs => setOf_inj (k.1 s hs).2.2) c2⟩
    · exact (spec_ok _).2 ⟨fun k => (by cases k), fun k => absurd (eq.2 fun s hs => (k.1 s hs).1) c1⟩
omit [rime_wider.Ext] in
theorem cached_spec : x.cached ⦃ b => b = true ↔ Cached Λ a.g.ρ ⦄ := by
  rcases h.data with ⟨k, nc⟩ | ⟨c, t, y, ef, -⟩
  · simp [party.Signer.cached, k.kept, nc]
  · simp [party.Signer.cached, ef, c]
theorem parts_share_spec (s : U64) : parts.share x s ⦃ (Gives (fun r (S : Parties) =>
    Longs 11 r.1.val.val (coef (a.share φ S)) ∧ Longs 11 r.2.1.val.val (coef (a.rest φ S)) ∧ r.2.2.val = (a.g.ρ.D : ℤ)) ·
      (do need (setOf s.val ∈ Λ) .refused; pure (setOf s.val))) ⦄ := by
  by_cases c : setOf s.val ∈ Λ
  · have k := Keys.parts_share_spec h.toIsKeyed s (by rw [serves_eq h, decide_eq_true c]) fun _ => share_in h s c
    rwa [need_pos (h.holding _ c), ← need_pos c .refused fun _ => (pure (setOf s.val) : Except Why Parties)] at k
  · have hr := h.group.row
    rw [need_neg c]
    unfold parts.share
    refine spec_bind (quorum_spec _ _ s x.i (by rw [hr.sizes.2.2.1]; exact (tame hr.listed).sizes.2.2.1)) fun b _ => ?_
    simp only [serves_eq h, decide_eq_false c, bind_tc_ok, Bool.false_eq_true, if_false, ite_self]
    exact refuses rfl
theorem reveal_spec (hX : Computes φ) (u : party.Committed) (c : Committed) (b ctx msg : Slice U8) (hu : IsCommitted u c)
    (hf : Fit φ a c.owner) : x.reveal u b ctx msg
      ⦃ (Gives (Sends IsRevealed) · (a.revealIn φ Λ c (bytes b.val) (bytes ctx.val) (bytes msg.val))) ⦄ := by
  unfold Signer.revealIn
  by_cases k : setOf (num (bytes b.val) 0 8) ∈ Λ
  · refine spec_mono (Session.reveal_spec hX h.toIsKeyed u c b ctx msg hu hf fun s es => by
      rw [serves_eq h, es, decide_eq_true k]) fun r hr => ?_
    by_cases own : a.Owns φ c.owner
    · by_cases len : 8 ≤ (bytes b.val).length
      · rwa [need_pos own, need_pos len, need_pos k]
      · rw [need_pos own, need_neg len]; rwa [Signer.reveal, need_pos own, need_neg len] at hr
    · rw [need_neg own]; rwa [Signer.reveal, need_neg own] at hr
  unfold party.Signer.reveal
  refine spec_bind (Session.owns_spec h.toIsKeyed hu.owner) fun y hy => ?_
  by_cases own : a.Owns φ c.owner
  swap
  · rw [hy, if_neg own, need_neg own]; simp only [try_err, passed_on, bind_tc_ok]; exact refuses rfl
  rw [hy, if_pos own, need_pos own, bytes_length]
  simp only [try_ok, bind_tc_ok]
  refine spec_bind (reader_new_spec _) fun r0 ⟨a0, f0⟩ => spec_bind (reader_take_spec r0 b _ (by omega)) ?_
  rintro ⟨y1, r1⟩ ⟨f1, t1⟩
  rw [a0, f0, show (8#usize : Usize).val = 8 from rfl, zero_add] at t1
  split_ifs at t1 with c1
  swap
  · rw [need_neg c1]; simp only [t1, uncurry_apply_pair, try_err, passed_on, bind_tc_ok]; exact refuses rfl
  obtain ⟨a1, w, rfl, ew⟩ := t1
  rw [need_pos c1, need_neg k]
  simp only [uncurry_apply_pair, try_ok, bind_tc_ok]
  refine spec_bind (Session.signer_set_spec h.group.row x.i w (by rw [ew, part, List.length_take, List.length_drop]; omega)) fun o ho => ?_
  rw [ew, Session.bytes_part] at ho
  split_ifs at ho with c2
  · obtain ⟨s, v, rfl, es, -⟩ := ho
    have sv : x.serves s = ok false := by rw [serves_eq h, es]; exact congrArg ok (decide_eq_false k)
    simp only [uncurry_apply_pair, sv, bind_tc_ok, Bool.false_eq_true, if_false]
    exact refuses rfl
  · rw [ho]; exact refuses rfl
end
theorem flag_spec (h : IsLimited φ Λ x a) (hX : Computes φ) (u : party.Revealed) (r : Revealed) (b : Slice U8) (hu : IsRevealed u r)
    (hf : Fit φ a r.c.owner) : x.flag u b ⦃ (Gives (Sends IsFlagged) · (a.flagIn φ Λ r (bytes b.val))) ⦄ := by
  have es := hu.set.1
  unfold Signer.flagIn
  by_cases k : r.S ∈ Λ
  · rw [need_pos k]
    exact Session.flag_spec hX h.toIsKeyed u r b hu hf (by rw [serves_eq h.toIsListed, es, decide_eq_true k])
      fun _ _ => ⟨h.checked _ k, share_in h.toIsListed _ (es ▸ k)⟩
  rw [need_neg k]
  unfold party.Signer.flag
  refine spec_bind (Session.owns_spec h.toIsKeyed hu.c.owner) fun y hy => ?_
  rw [hy]
  split
  · simp only [try_ok, bind_tc_ok, serves_eq h.toIsListed, es, decide_eq_false k, Bool.false_eq_true, if_false]; exact refuses rfl
  · simp only [try_err, passed_on, bind_tc_ok]; exact refuses rfl
end Refine.RimeWider.Measured
