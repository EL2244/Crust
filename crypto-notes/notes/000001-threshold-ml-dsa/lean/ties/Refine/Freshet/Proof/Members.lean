import Refine.Freshet.Proof.Members.Lists
/-! # members.rs: the list of members -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (bytes_get bytes_cut cut_length cut_get sidx vidx srange vrange sfrom sto vext aext dext vpush slice_eq_cut
  nats_get sget vget alen)
open Refine.Nilas (branch_ok branch_err residual_eq)

theorem same_spec (keys : Slice U8) (i j : Usize) (hi : 1952 * (i.val + 1) ≤ keys.val.length) (hj : j.val < i.val) :
    members.same keys i j ⦃ r => r = true ↔ keyAt (bytes keys.val) i.val = keyAt (bytes keys.val) j.val ⦄ := by
  have hl : keys.val.length ≤ Usize.max := keys.property
  unfold members.same
  rw [pk_len]
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step with part keys i1 i3 1952 as ⟨u, hu, lu⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step with part keys i4 i6 1952 as ⟨v, hv, lv⟩
  rw [slice_eq, spec_ok, decide_eq_true_iff, keyAt, keyAt, ← bytes_cut, ← bytes_cut, bytes_inj, hu, hv, h1, h4]
theorem repeats_spec (keys : Slice U8) (i : Usize) (hi : 1952 * (i.val + 1) ≤ keys.val.length) :
    members.repeats keys i ⦃ r => r = true ↔ ∃ j < i.val, keyAt (bytes keys.val) i.val = keyAt (bytes keys.val) j ⦄ := by
  unfold members.repeats members.repeats_loop
  refine index_loop _ (fun k (y : Bool) => y = true ↔ ∃ j < k, keyAt (bytes keys.val) i.val = keyAt (bytes keys.val) j) _ 0#usize i _
    (by simp) (by simp) ?_ ?_
  · intro j it it' found hj e h1
    unfold members.repeats_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    step with same_spec keys i j hi hj as ⟨b, hb⟩
    rw [Nat.exists_lt_succ_right, ← h1, ← hb]
    split <;> exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
  · intro it it' found e h1
    unfold members.repeats_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
theorem nodup_range {α : Type} (f : ℕ → α) (n : ℕ) : ((List.range n).map f).Nodup ↔ ∀ i < n, ¬ ∃ j < i, f i = f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ← List.concat_eq_append, List.nodup_concat, ih, Nat.forall_lt_succ_right,
      and_comm]
    simp [eq_comm]
theorem distinct_spec (m : members.Members) :
    m.distinct ⦃ r => r = true ↔ ((List.range (m.keys.val.length / 1952)).map (keyAt (bytes m.keys.val))).Nodup ⦄ := by
  unfold members.Members.distinct members.Members.distinct_loop
  rw [pk_len, nodup_range]
  step as ⟨n, hn⟩
  have en : n.val = m.keys.val.length / 1952 := by simpa using hn
  refine spec_mono (all_loop _ (fun i => ¬ ∃ j < i, keyAt (bytes m.keys.val) i = keyAt (bytes m.keys.val) j) 0#usize n true
    (by simp) ?_ ?_) fun r hr => by rw [hr, en]; simp
  · intro i it it' good _ hi e
    unfold members.Members.distinct_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    step with repeats_spec m.keys.deref i (by rw [deref_val]; omega) as ⟨b, hb⟩
    rw [deref_val] at hb
    rw [← hb]
    split <;> exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
  · intro it it' good e
    unfold members.Members.distinct_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem members_new_spec [X : Ext] (U : Under X O x s) (frame : Std.Array U8 61#usize) (keys : Slice U8) :
    members.Members.new x frame keys ⦃ r =>
      Gives id membersOf (fun _ => True) r (newMembers O s (bytes frame.val) (bytes keys.val)) ⦄ := by
  have big := usize_big
  have hn := U.setting.n
  have n128 := U.setting.ok.2
  unfold members.Members.new newMembers
  rw [pk_len, bytes_length]
  step as ⟨i, hi⟩
  split
  · exact (spec_ok _).2 (if_pos (by scalar_tac))
  have l1 : keys.val.length = 1952 * s.n := by scalar_tac
  rw [if_neg (not_not.2 l1)]
  step as ⟨v, hv⟩
  simp only [lift, bind_tc_ok]
  step with label_members_spec U.runs U.wide x.n keys frame.to_slice (by unfold Short; omega) (by rw [Short, alen]; simp) as ⟨a, ha⟩
  step with distinct_spec as ⟨b, hb⟩
  rw [hv, l1, Nat.mul_div_cancel_left _ (by norm_num)] at hb
  split
  · exact (spec_ok _).2 ⟨by rw [if_pos (hb.1 ‹_›), membersOf, ha, hv, hn, to_slice_val], trivial⟩
  · exact (spec_ok _).2 (if_neg (mt hb.2 ‹_›))
theorem retirement_spec (tab : A64) : members.retirement tab ⦃ r => bytes r.val = [14] ++ bytes tab.val ⦄ := by
  have big := usize_big
  unfold members.retirement
  simp only [lift, bind_tc_ok]
  step with vpush as ⟨o, ho, lo⟩
  step with put_array as ⟨r, hr, lr⟩
  rw [hr, ho]; unfold members.RETIRE; rfl

theorem lists (O : Oracles) (s : Setting) : Lists O s := fun _ U =>
  ⟨members_new_spec U, fun m i body σ h => have h' : body.val.length < 2 ^ 61 + 256 := Nat.lt_add_right _ h
    ⟨message_spec U.wide m i body h', member_verify_spec U.runs U.wide m i body σ h', member_check_spec U m body i σ h'⟩,
    fun c list => ⟨signers_spec U.setting c list, signature_spec U.setting list c⟩,
    fun who h => spec_mono (list_head_spec U.setting who h) fun _ hr => hr.1, retirement_spec⟩

end Refine.Freshet
