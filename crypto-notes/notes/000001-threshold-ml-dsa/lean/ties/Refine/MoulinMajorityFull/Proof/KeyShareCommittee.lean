import Refine.MoulinMajorityFull.Proof.FieldFp
import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.Task
import Rust.MoulinMajorityFull.Funs.KeyKemExchange
open Rust MoulinMajority.Approvals
open MoulinMajority moulin_majority_full.key.kem_exchange moulin_majority_full.key_share
set_option linter.unnecessarySeqFocus false
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Refine.MoulinMajorityFull.Code ControlFlow Classical
open Common (Bytes Dig)
open Refine.MoulinMajorityFull.Early (span_scan stepsSize steps8)

theorem Code.host_key_val : HOST_KEY.val = 1568 := by unfold HOST_KEY; rfl
theorem Code.mark_val : MARK.val = 65 := by unfold MARK; rfl
@[step] theorem Code.after_spec : AFTER ⦃ r => r.val = 96 ⦄ := by unfold AFTER TITLE; step*
theorem Code.key_at_spec (b : Slice U8) (seat : U8) (h1 : 1 ≤ seat.val) (h : 3 + 1568 * seat.val ≤ b.val.length) :
    key_at b seat ⦃ r => bytes r.val = hostAt (bytes b.val) (seat.val - 1) ⦄ := by
  have := b.property
  unfold key_at
  simp only [Std.lift, bind_tc_ok]
  step as ⟨j, hj⟩
  rw [U8.cast_Usize_val_eq] at hj
  step as ⟨a, ha⟩
  · rw [host_key_val]; omega
  rw [host_key_val] at ha
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  · rw [host_key_val, U8.cast_Usize_val_eq]; omega
  rw [host_key_val, U8.cast_Usize_val_eq] at hd
  step as ⟨e, he⟩
  step as ⟨r, hr, _⟩
  rw [hr, vb_between, hostAt, between]
  congr 2 <;> ((try simp only [nums] at *) <;> omega)
theorem Code.party_of_spec (b : Slice U8) (n : U8) (key : Slice U8) (h : 3 + 1568 * n.val ≤ b.val.length) :
    party_of b n key ⦃ r => r.elim (∀ j < n.val, hostAt (bytes b.val) j ≠ bytes key.val) fun s =>
      ∃ j < n.val, s.val = j + 1 ∧ hostAt (bytes b.val) j = bytes key.val ⦄ := by
  unfold party_of party_of_loop
  refine span_scan steps8 _ (fun k => ∀ j < k, hostAt (bytes b.val) j ≠ bytes key.val) _ _ _ (fun _ h => by cases h) ?_ ?_
  · intro i it it' _ hi e hx
    simp only [party_of_loop.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    refine spec_bind (key_at_spec b s (by omega) (by omega)) fun k hk => ?_
    rw [slice_eq, bind_tc_ok, hk, hs, Nat.add_sub_cancel]
    split
    · next yes =>
      step as ⟨s', hs'⟩
      exact .inr ⟨_, rfl, i.val, hi, hs', of_decide_eq_true yes⟩
    · next no =>
      refine (spec_ok _).2 (.inl ⟨rfl, fun j hj => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · exact hx j c
      · simpa using no
  · intro it it' e hx
    simp only [party_of_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, fun j hj => hx j (lt_max_of_lt_right hj)⟩
theorem Code.distinct_spec (b : Slice U8) (n : U8) (h : 3 + 1568 * n.val ≤ b.val.length) : distinct b n ⦃ r =>
    r = true ↔ ∀ j < n.val, ∀ i < j, hostAt (bytes b.val) i ≠ hostAt (bytes b.val) j ⦄ := by
  unfold distinct distinct_loop
  refine span_scan steps8 _ (fun k => ∀ j < k, ∀ i < j, hostAt (bytes b.val) i ≠ hostAt (bytes b.val) j) _ _ _ (fun _ h => by cases h) ?_ ?_
  · intro i it it' _ hi e hx
    simp only [distinct_loop.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    refine spec_bind (key_at_spec b s (by omega) (by omega)) fun k hk => spec_bind (party_of_spec b i k (by omega)) fun o ho => ?_
    rw [hk, hs, Nat.add_sub_cancel] at ho
    rcases o with _ | a
    · refine (spec_ok _).2 (.inl ⟨rfl, fun j hj => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · exact hx j c
      · exact ho
    · obtain ⟨j, hj, -, e⟩ := ho
      exact (spec_ok _).2 (.inr ⟨_, rfl, iff_of_false (by simp) fun h => h _ hi j hj e⟩)
  · intro it it' e hx
    simp only [distinct_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, iff_of_true rfl fun j hj => hx j (lt_max_of_lt_right hj)⟩
theorem Code.marks_spec (c : U8) : marks c ⦃ r => r = true ↔ c.val - 65 = 32 ⦄ := by
  have := mark_val
  unfold marks PARAM_SETS
  step as ⟨a, ha⟩
  simp only [Std.lift, bind_tc_ok]
  have ea : (UScalar.cast .U8 a).val = 32 := by rw [UScalar.cast_val_eq, show a.val = 32 by rw [ha]; rfl]; rfl
  step as ⟨k, hk⟩
  exact decide_eq_true_iff.trans ⟨fun e => by rw [e]; omega, fun e => UScalar.eq_of_val_eq (by omega)⟩
@[step] theorem committee_read_spec (b : Slice U8) :
    Committee.read b ⦃ r => r.map (·.val) = if CommitteeFits (bytes b.val) then some b.val else none ⦄ := by
  have fail : ¬ CommitteeFits (bytes b.val) → (ok none : Result (Option Committee)) ⦃ r =>
      r.map (·.val) = if CommitteeFits (bytes b.val) then some b.val else none ⦄ := fun h => (spec_ok _).2 (if_neg h).symm
  have := host_key_val
  have := Code.usize_big
  unfold Committee.read
  dsimp only
  split
  · exact fail fun h => by have := h.length; ((try simp only [Code.nums] at *) <;> omega)
  have h3 : 3 ≤ b.val.length := by ((try simp only [Code.nums] at *) <;> omega)
  step as ⟨t, ht⟩
  step as ⟨n, hn⟩
  step as ⟨c, hc⟩
  have et : committeeThreshold (bytes b.val) = t.val := by rw [committeeThreshold, vb_getD (by omega), ht]
  have en : committeeSize (bytes b.val) = n.val := by rw [committeeSize, vb_getD (by omega), hn]
  have ec : committeeClass (bytes b.val) = c.val - 65 := by rw [committeeClass, vb_getD (by omega), hc]
  have := (Rust.byte n).isLt
  clear ht hn hc
  simp only [Std.lift, bind_tc_ok]
  step as ⟨i3, e3⟩
  rw [host_key_val] at e3
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  iterate 3
    split
    swap
    · exact fail fun h => by have := h.three; have := h.le; have := h.most; ((try simp only [Code.nums] at *) <;> omega)
  refine spec_bind (marks_spec c) fun m hm => ?_
  split
  swap
  · next no => exact fail fun h => no (hm.2 (ec ▸ h.cls))
  next marked =>
  split
  swap
  · exact fail fun h => by have := h.length; ((try simp only [Code.nums] at *) <;> omega)
  have hl : (bytes b.val).length = 3 + 1568 * n.val + 96 := by ((try simp only [Code.nums] at *) <;> omega)
  refine spec_bind (distinct_spec b n (by ((try simp only [Code.nums] at *) <;> omega))) fun d hd => ?_
  split
  · next yes =>
    step as ⟨v, hv⟩
    have := hm.1 marked
    rw [if_pos ⟨by ((try simp only [Code.nums] at *) <;> omega), by ((try simp only [Code.nums] at *) <;> omega), by ((try simp only [Code.nums] at *) <;> omega), ec ▸ this, en ▸ hl,
      en ▸ apart_of (hd.1 yes)⟩]
    exact congrArg some hv
  · next no => exact fail fun h => no (hd.2 (en ▸ h.apart'))

variable {r : Committee}
theorem Code.committee_length (h : CommitteeFits (bytes r.val)) : r.val.length = 3 + 1568 * committeeSize (bytes r.val) + 96 := by
  rw [← bytes_length, h.length]
theorem Code.at_spec (h : CommitteeFits (bytes r.val)) (i : Usize) (hi : i.val < 3) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) r i ⦃ c => c.val = ((bytes r.val).getD i.val 0).val ⦄ := by
  have := committee_length h
  step as ⟨c, hc⟩
  rw [vb_getD (by omega), hc]
theorem Code.second (h : CommitteeFits (bytes r.val)) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) r 1#usize ⦃ c => c.val = committeeSize (bytes r.val) ⦄ := at_spec h _ (by decide)
theorem committee_t_spec (h : CommitteeFits (bytes r.val)) : Committee.t r ⦃ c => c.val = committeeThreshold (bytes r.val) ⦄ :=
  spec_bind (at_spec h _ (by decide)) fun _ e => (spec_ok _).2 ((U8.cast_Usize_val_eq _).trans e)
theorem committee_n_spec (h : CommitteeFits (bytes r.val)) : Committee.n r ⦃ c => c.val = committeeSize (bytes r.val) ⦄ :=
  spec_bind (second h) fun _ e => (spec_ok _).2 ((U8.cast_Usize_val_eq _).trans e)
theorem committee_f_spec (h : CommitteeFits (bytes r.val)) : Committee.f r ⦃ c => c.val = (committeeThreshold (bytes r.val) - 1) / 2 ⦄ := by
  have := h.three
  unfold Committee.f
  refine spec_bind (committee_t_spec h) fun t ht => ?_
  step as ⟨a, ha⟩
  step as ⟨c, hc⟩
  rw [hc, ha, ht]
theorem committee_class_spec (h : CommitteeFits (bytes r.val)) : Committee.params r ⦃ c => c.val = committeeClass (bytes r.val) ⦄ := by
  have := mark_val
  have c := h.cls
  unfold Committee.params
  refine spec_bind (at_spec h _ (by decide)) fun t (ht : _ = ((bytes r.val).getD 2 0).val) => ?_
  unfold committeeClass at c ⊢
  step as ⟨a, ha⟩
  rw [U8.cast_Usize_val_eq, ha, ht, this]
theorem committee_bytes_spec (r : Committee) : Committee.bytes r ⦃ s => s.val = r.val ⦄ := (spec_ok _).2 (Code.deref_val _)
theorem Code.more_spec (h : CommitteeFits (bytes r.val)) :
    Committee.more r ⦃ s => bytes s.val = (bytes r.val).drop ((bytes r.val).length - 96) ∧ s.val.length = 96 ⦄ := by
  have := committee_length h
  have := r.property
  unfold Committee.more
  refine spec_bind (committee_n_spec h) fun n hn => ?_
  step as ⟨a, ha⟩
  · rw [host_key_val]; omega
  rw [host_key_val] at ha
  step as ⟨c, hc⟩
  step as ⟨s, hs, ls⟩
  exact ⟨by rw [hs, bytes_drop]; congr 1; ((try simp only [nums] at *) <;> omega), by ((try simp only [nums] at *) <;> omega)⟩
theorem committee_label_spec (h : CommitteeFits (bytes r.val)) : Committee.label r ⦃ a => bytes a.val = labelOf (bytes r.val) ⦄ := by
  unfold Committee.label
  refine spec_bind (more_spec h) fun m ⟨hm, lm⟩ => ?_
  step as ⟨s, hs, ls⟩
  unfold core.array.TryFromSharedArraySlice.try_from
  rw [dif_pos (by ((try simp only [Code.nums] at *) <;> omega))]
  simp only [bind_tc_ok, core.result.Result.expect, spec_ok, Array.from_val]
  rw [hs, List.slice_zero_j, bytes_take, hm]; rfl
theorem committee_title_spec (h : CommitteeFits (bytes r.val)) : Committee.title r ⦃ a => bytes a.val = titleOf (bytes r.val) ⦄ := by
  have := h.length
  unfold Committee.title
  refine spec_bind (more_spec h) fun m ⟨hm, lm⟩ => ?_
  step as ⟨s, hs, ls⟩
  unfold core.array.TryFromSharedArraySlice.try_from
  rw [dif_pos (by ((try simp only [Code.nums] at *) <;> omega))]
  simp only [bind_tc_ok, core.result.Result.expect, spec_ok, Array.from_val]
  rw [hs, bytes_drop, hm, List.drop_drop, titleOf]
  congr 1
  ((try simp only [Code.nums] at *) <;> omega)
theorem committee_key_spec (h : CommitteeFits (bytes r.val)) (seat : U8) (h1 : 1 ≤ seat.val) (hn : seat.val ≤ committeeSize (bytes r.val)) :
    Committee.key r seat ⦃ s => bytes s.val = hostAt (bytes r.val) (seat.val - 1) ⦄ :=
  spec_mono (key_at_spec _ seat h1 (by rw [Code.deref_val, committee_length h]; omega)) fun s hs => by rw [hs, Code.deref_val]
theorem committee_party_spec (h : CommitteeFits (bytes r.val)) (key : Slice U8) :
    Committee.party r key ⦃ o => o.map (·.val) = partyOf (bytes r.val) (bytes key.val) ⦄ := by
  unfold Committee.party
  refine spec_bind (second h) fun n hn => spec_mono (party_of_spec _ n key (by rw [Code.deref_val, committee_length h]; omega)) fun o ho => ?_
  rw [Code.deref_val, hn] at ho
  rcases o with _ | s
  · exact (partyOf_eq_none.2 ho).symm
  · obtain ⟨j, hj, e, e'⟩ := ho
    exact ((partyOf_eq_some (s := s.val) h).2 ⟨by omega, by omega, by rw [e]; exact e'⟩).symm
theorem committee_holds_spec (h : CommitteeFits (bytes r.val)) (seats : Slice U8) :
    Committee.holds r seats ⦃ c => c = true ↔ ∀ s ∈ seats.val, 1 ≤ s.val ∧ s.val ≤ committeeSize (bytes r.val) ⦄ := by
  unfold Committee.holds Committee.holds_loop
  refine spec_bind (second h) fun n hn => span_scan stepsSize _ (fun k => ∀ s ∈ seats.val.take k, 1 ≤ s.val ∧ s.val ≤ committeeSize (bytes r.val)) _ _ _
    (fun _ h => by cases h) ?_ ?_
  · intro i it it' _ hi e hx
    have hi' : i.val < seats.val.length := hi
    have mem := List.getElem_mem hi'
    simp only [Committee.holds_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    split
    · exact (spec_ok _).2 (.inr ⟨_, rfl, iff_of_false (by simp) fun h => by have := h a (ha ▸ mem); ((try simp only [Code.nums] at *) <;> omega)⟩)
    step as ⟨c, hc⟩
    obtain rfl : c = a := hc.trans ha.symm
    split
    · exact (spec_ok _).2 (.inr ⟨_, rfl, iff_of_false (by simp) fun h => by have := h c (ha ▸ mem); ((try simp only [Code.nums] at *) <;> omega)⟩)
    · refine (spec_ok _).2 (.inl ⟨rfl, fun s hs => ?_⟩)
      rw [List.take_succ_eq_append_getElem hi', List.mem_append, List.mem_singleton, ← ha] at hs
      rcases hs with hs | rfl
      · exact hx s hs
      · ((try simp only [Code.nums] at *) <;> omega)
  · intro it it' e hx
    simp only [Committee.holds_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, iff_of_true rfl (by rwa [List.take_of_length_le (by simp)] at hx)⟩
theorem committee_clone (r : Committee) : Committee.Insts.CoreCloneClone.clone r = ok r := by
  simp [Committee.Insts.CoreCloneClone.clone, Code.vec_clone]
theorem committee_hash_spec [X : Rust.Ext] (r : Committee) :
    Committee.hash r ⦃ a => bytes a.val = X.hashed "cohort" [bytes r.val] ⦄ := by
  unfold Committee.hash
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (hashed_spec (spells_toStr _ (by decide +kernel)) _) fun a ha => ?_
  rw [ha]
  simp [parts, Array.make]
theorem Out.host_spec [X : Rust.Ext] {d : Committee} (h : CommitteeFits (bytes d.val)) (s : U8) (h1 : 1 ≤ s.val)
    (hn : s.val ≤ committeeSize (bytes d.val)) : key.kem_exchange.host d s ⦃ r =>
      r = if X.valid (hostAt (bytes d.val) (s.val - 1)) then .Ok () else .Err (.Failed .KemInput) ⦄ := by
  unfold key.kem_exchange.host
  refine spec_bind (committee_key_spec h s h1 hn) fun k hk => ?_
  simp only [participant.host.kem_valid, check, holds, bind_tc_ok, hk]
  cases X.valid (hostAt (bytes d.val) (s.val - 1)) <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
end Refine.MoulinMajorityFull
