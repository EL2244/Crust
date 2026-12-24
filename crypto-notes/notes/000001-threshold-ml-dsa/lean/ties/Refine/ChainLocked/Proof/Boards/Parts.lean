import Refine.ChainLocked.Proof.Base
import Refine.Freshet.Proof.Card
import Refine.Freshet.Proof.Members
import Refine.Chain.Proof.List
import Refine.Chain.Proof.Header
import Refine.Chain.Proof.Vote
import Refine.Nilas.Proof.Open
/-! # Notes, messages, members and the heads of cards -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest ascii faults quorum epochOf IsLast)
open Refine.Chain (dig num toHeader toCommittee toProposal Formed)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting be numberAt readTerms readCard newMembers vouchBody)
open Refine.RangeKeys (Wide Gives A64 sto sfrom srange vext aext sidx)
open Refine.RangeKeys.Spec (cut)
open Refine.Maps

theorem Small.short {l : List U8} (h : Small l) : Short l := lt_trans h (by norm_num)
theorem result_ok {T E : Type} (a : T) : core.result.Result.ok (.Ok a : core.result.Result T E) = ok (some a) := rfl
theorem result_err {T E : Type} (k : E) : core.result.Result.ok (.Err k : core.result.Result T E) = ok none := rfl
theorem dig_inj {a b : A48} : dig a = dig b ↔ a.val = b.val :=
  ⟨fun h => bytes_injective (congrArg Subtype.val h), fun h => Subtype.ext (by simp [dig, h])⟩
@[simp] theorem note_length (d : Digest) (e : ℕ) : (note d e).length = 56 := by simp [note, d.2]

theorem note_spec (d : A48) (e : U64) : session.note d e ⦃ r => ownedOf r = note (dig d) e.val ∧ r.val.length = 56 ⦄ := by
  have := usize_big
  unfold session.note
  simp only [lift, bind_tc_ok, to_vec_eq]
  refine spec_mono (aext 8 _ _ (by simp; omega)) fun r ⟨h, l⟩ => ⟨?_, by simpa using l⟩
  rw [ownedOf, h, u64_to_be]; simp [note, dig]

theorem message_spec (hw : Wide) (d : A48) (p : chain_core.vote.Proposal) (h : Small p.payload.val) : session.message d p ⦃ r =>
    ownedOf r = message (dig d) (toProposal p) ∧ r.val.length = 73 + p.payload.val.length ⦄ := by
  unfold Wide at hw; unfold Small at h
  unfold session.message
  step with note_spec as ⟨n, hn, ln⟩
  simp only [lift, bind_tc_ok, to_vec_eq]
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp; omega)) fun o1 h1 => ?_
  have l1 : o1.val.length = 9 := by simp [h1]
  step with vext o1 n.deref (by simp; omega) as ⟨o2, h2, l2⟩
  refine spec_bind (aext 8 o2 (core.num.U64.to_be_bytes p.parent) (by simp at l2; omega)) fun o3 ⟨h3, l3⟩ => ?_
  refine spec_mono (vext o3 p.payload.deref (by simp at l2 ⊢; omega)) fun r ⟨h4, l4⟩ => ⟨?_, by simp at l2 l4; omega⟩
  have c : byte (UScalar.cast .U8 n.len) = 56 := by
    have := byte_cast n.len
    rw [vec_len_val, ln] at this
    exact List.head_eq_of_cons_eq this
  rw [ownedOf, h4, h3, h2, h1, u64_to_be, deref_val, deref_val, show bytes n.val = _ from hn]
  simp [message, toProposal, num, c, u64_to_be]

theorem tab_of_spec (x : Slice U8) : record.tab_of x ⦃ r => r.map (bytes ·.val) = tabOf (bytesOf x) ⦄ := by
  unfold record.tab_of tabOf
  dsimp only
  split
  · exact (spec_ok _).2 (by rw [if_pos (by simp; scalar_tac)]; rfl)
  · step*
    rw [if_neg (by simp; scalar_tac), to_slice_mut_back_post, s2_post, Array.from_slice,
      dif_pos (by rw [s1_post]; simp [List.slice]; scalar_tac)]
    simp [s1_post, List.slice, bytes_take]

theorem numberAt_of_be {x : Bytes} {a v : ℕ} (hv : v < 2 ^ 64) (h : be 8 v = cut x a 8) : numberAt x a 8 = v := by
  rw [numberAt, ← h, be, List.reverse_reverse, number_le]; exact Nat.mod_eq_of_lt hv
theorem served_spec (x : Slice U8) : record.served x ⦃ r => r.map (·.val) = served (bytesOf x) ⦄ := by
  have := Refine.Chain.DIGEST_val
  unfold record.served Spec.served
  step as ⟨i, hi⟩
  split
  · exact (spec_ok _).2 (by rw [if_pos (by simp; scalar_tac)]; rfl)
  · step as ⟨j, hj⟩
    step as ⟨v, hv⟩
    rw [if_neg (by simp; scalar_tac), show j.val = 113 by omega, be_eq] at *
    rw [numberAt_of_be (v := v.val) (by scalar_tac) (by rw [hv, Refine.RangeKeys.Spec.cut, bytes_take, bytes_drop])]; rfl

theorem max_record_spec [Ext] (n : Usize) (h1 : 1 ≤ n.val) (h : n.val ≤ 1024) :
    record.max_record n ⦃ r => r.val = 136 + 16 * 1952 + Setting.listLen ⟨n.val⟩ (quorum n.val) ⦄ := by
  have := usize_big
  have q : quorum n.val ≤ n.val := Nat.sub_le _ _
  unfold record.max_record
  rw [pk_len]
  step*
  simp only [Setting.listLen]; omega

variable {S : Suite} {O : Oracles} {R : Relay} [X : Ext]
theorem keys_loop (K : chain_core.committee.Committee) (h : Formed K.members.val) (n : Usize) (hn : n.val = K.members.val.length) :
    session.members_loop ⟨0#usize, n⟩ K (alloc.vec.Vec.new U8) ⦃ r => bytes r.val = (toCommittee K).flatMap (·.key) ⦄ := by
  have := usize_big
  have hl := h.2.1
  unfold session.members_loop
  refine index_loop _ (fun i (v : alloc.vec.Vec U8) => bytes v.val = ((toCommittee K).take i).flatMap (·.key) ∧ v.val.length = 1952 * i)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e ⟨h1, h2⟩
    simp only [session.members_loop.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    step with Slice.index_usize_spec as ⟨m, hm⟩
    simp only [lift, bind_tc_ok]
    refine spec_bind (aext 1952 v m.key (by omega)) fun w ⟨h3, h4⟩ => (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
    have hi' : i.val < (toCommittee K).length := by simp [toCommittee]; omega
    rw [h3, h1, List.take_succ_eq_append_getElem hi', List.flatMap_append]
    simp [toCommittee, Refine.Chain.toMember, hm, hs]
  · intro it it' v e ⟨h1, _⟩
    simp only [session.members_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [toCommittee, hn])]⟩

theorem members_spec (U : Runs X S O R) {y s} (hy : SettingIs y s) (K : chain_core.committee.Committee) (h : Formed K.members.val)
    (d : A48) : session.members y K d ⦃ r => r.map membersOf = members O s (toCommittee K) (dig d) ⦄ := by
  have pl := Refine.Chain.prefix_length
  unfold session.members
  step as ⟨n, hn⟩
  step with keys_loop K h n (by simpa [toCommittee] using hn) as ⟨ks, hks⟩
  step as ⟨s0, back, h0, l0, hb⟩
  step as ⟨s1, h1⟩
  step as ⟨s2, back1, h2, l2, hb1⟩
  simp only [lift, bind_tc_ok]
  step as ⟨s4, h4⟩
  step with members_new_spec ⟨U.wide, U.locks, hy⟩ as ⟨r, hr⟩
  have f : bytes (back1 s4).val = ascii "simplex-lists" ++ (dig d).1 := by
    have ld : d.val.length = 48 := d.property
    rw [hb1, hb, h1, h4, ← Refine.Chain.prefix_bytes, dig, ← bytes_append]
    simp [List.setSlice!, pl, ld, List.take_of_length_le]
  rw [f, deref_val, hks] at hr
  unfold members
  rcases r with m | k
  · rw [hr.1]; exact (spec_ok _).2 rfl
  · rw [show newMembers _ _ _ _ = _ from hr]; exact (spec_ok _).2 rfl

omit X in
theorem recorded_spec (hw : Wide) (n : Usize) (d : A48) (e : U64) (x : Slice U8) (hx : Small x.val) : record.recorded n d e x ⦃ r =>
    r.map (cardedOf ·.2) = recorded n.val (dig d) e.val (bytesOf x) ∧ ∀ y ∈ r, SettingIs y.1 ⟨n.val⟩ ∧ CardedGood ⟨n.val⟩ y.2 ⦄ := by
  unfold record.recorded recorded
  step with setting_new_spec as ⟨r, hr⟩
  by_cases ok' : (⟨n.val⟩ : Setting).Ok
  swap
  · rw [if_neg ok'] at hr
    simp [hr, result_err, ok']
  rw [if_pos ok'] at hr
  obtain ⟨y, rfl, hy⟩ := hr
  simp only [result_ok, branch_some, bind_tc_ok]
  step with card_read_spec hw hy x hx.short as ⟨r, hr⟩
  rcases r with ⟨k, a⟩ | k
  swap
  · rw [show readCard _ (bytes x.val) = _ from hr]
    simp [result_err, Except.toOption]
  obtain ⟨h1, h2, -⟩ := hr
  rw [show readCard _ (bytes x.val) = _ from h1]
  simp only [result_ok, branch_some, bind_tc_ok]
  step with note_spec as ⟨v, hv, _⟩
  rw [Refine.Nilas.vec_eq, bind_tc_ok, ← hv]
  by_cases c : k.terms.note.val = v.val
  · simp [c, Except.toOption, ok', cardedOf, termsOf, hy, h2, Option.filter, ownedOf]
  · simp [c, Except.toOption, cardedOf, termsOf, Option.filter, ownedOf]

end Refine.ChainLocked
