import Refine.Rime.Statement.Written
import Refine.Rime.Proof.Confirm
/-! # What describe_with writes in each suite -/
namespace Rime.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime

theorem byte_small (s : params.Suite) : params.Suite.byte s ⦃ x => x.val < 32 ⦄ := by
    have eq (a : params.Suite) : params.Suite.Insts.CoreCmpPartialEqSuite.eq a s = ok (decide (a = s)) := by
      cases a <;> cases s <;> simp [params.Suite.Insts.CoreCmpPartialEqSuite.eq, read_discriminant, params.Suite.read_discriminant]
    unfold params.Suite.byte params.Suite.byte_loop0 params.Suite.byte_loop1
    simp only [lift, bind_tc_ok]
    refine spec_bind (fold_loop _ (fun _ : U8 => ()) (fun _ _ => ()) (fun _ x => x.val < 32) _ _ _ (by simp) (by simp) ?_ ?_) fun y hy => ?_
    · intro i it it' x _ hi e hx
      have hi : i.val < 6 := by simpa using hi
      unfold params.Suite.byte_loop0.body
      simp only [e, bind_tc_ok, lift]
      step as ⟨a, ha⟩
      simp only [eq, bind_tc_ok]
      split
      · step as ⟨w, hw⟩
        exact ⟨_, rfl, by scalar_tac⟩
      · exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩
    · intro it it' x e
      unfold params.Suite.byte_loop0.body
      simp [e]
    refine spec_mono (fold_loop _ (fun _ : U8 => ()) (fun _ _ => ()) (fun _ x => x.val < 32) _ _ _ (by simp) hy.2 ?_ ?_) fun r h => h.2
    · intro i it it' x _ hi e hx
      have hi : i.val < 13 := by simpa using hi
      unfold params.Suite.byte_loop1.body
      simp only [e, bind_tc_ok, lift]
      step as ⟨a, ha⟩
      simp only [eq, bind_tc_ok]
      split
      · step as ⟨w, hw⟩
        exact ⟨_, rfl, by scalar_tac⟩
      · exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩
    · intro it it' x e
      unfold params.Suite.byte_loop1.body
      simp [e]
theorem keys_written [Form] : Written := fun suite o t label keys h1 h2 h3 => by
  have h3 := lengths_owned.1 h3
  have l : (owned keys.val).flatten.length ≤ 256 * 2592 := by
    rw [List.length_flatten]
    have := List.sum_le_card_nsmul ((owned keys.val).map List.length) 2592 fun y hy => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
      exact (h3 k hk).le
    simp [owned] at this ⊢
    omega
  have : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold describe.describe_with describe.join_keys describe.join_keys_loop
  refine past_test h1 h2 h3 ?_
  refine spec_bind (byte_small suite) fun y hy => ?_
  simp only [lift, bind_tc_ok]
  have w (b : Bool) : (core.convert.num.FromU8Bool.from b).val ≤ 1 := by cases b <;> decide
  have w0 := w o.bound; have w1 := w o.wanted; have w2 := w (o.attempts != 0#u16)
  have z' : (core.convert.num.FromUsizeBool.from (o.attempts != 0#u16)).val ≤ 1 := by
    cases (o.attempts != 0#u16) <;> simp [core.convert.num.FromUsizeBool.from]
  step as ⟨a1, h1⟩
  step as ⟨a2, h2⟩
  step as ⟨a3, h3⟩
  step as ⟨a4, h4⟩
  step as ⟨a5, h5⟩
  step as ⟨a6, h6⟩
  step as ⟨m, hm⟩
  step as ⟨s, s1, s2⟩
  have ls : s.val.length ≤ 2 := by scalar_tac
  refine spec_bind (pack_join_spec _ s (by simp; omega)) fun u hu => spec_bind (pack_join_spec _ label (by simp [hu]; omega)) fun w hw => ?_
  have lu : 5 ≤ u.val.length ∧ u.val.length ≤ 7 := by rw [hu]; simp; omega
  refine spec_mono (extend_loop keys w (by rw [hw, deref_val, List.length_append]; omega) _ (fun it it' i x e => ?_)
    fun it it' x e => ?_) fun r hr => ⟨a6, s.val, ls, by rw [hr, hw, deref_val, bytes_append, hu]; rfl⟩
  all_goals simp only [describe.join_keys_loop.body, e, bind_tc_ok]; rfl
end Rime.Tie
