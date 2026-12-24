import Refine.Nunatak.Proof.Store.Values
import Refine.Nunatak.Proof.Keygen.Layout
/-! # Sizes, a held piece, and the test of the digest -/
noncomputable section
namespace Refine.Nunatak.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Refine.Mldsa Classical
open nunatak
open nunatak.keygen (Share)

theorem s1_eq : keygen.S1_LEN = ok 1280#usize := Keygen.s1_len
theorem s2_eq : keygen.S2_LEN = ok 1536#usize := Keygen.s2_len
theorem pk_val : params.PK_LEN.val = 1952 := by simp [global_simps]
theorem seal_val : keygen.SEAL.val = 64 := by simp [global_simps]
theorem held_spec : store.HELD ⦃ n => n.val = 8512 ⦄ := by
  unfold store.HELD; simp only [s1_eq, s2_eq, bind_tc_ok]; step*
theorem pieces_spec : store.PIECES ⦃ n => n.val = 6626 ⦄ := by
  have := pk_val; have := seal_val
  unfold store.PIECES; simp only [s2_eq, bind_tc_ok]; step*
theorem body_spec : store.BODY ⦃ n => n.val = 23650 ⦄ := by
  unfold store.BODY
  step with held_spec as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with pieces_spec as ⟨c, hc⟩
  step as ⟨d, hd⟩
  omega
theorem stored_spec : store.STORED_LEN ⦃ n => n.val = 23682 ⦄ := by
  unfold store.STORED_LEN
  step with body_spec as ⟨a, ha⟩
  step as ⟨d, hd⟩
  omega
theorem other_spec (p k : Usize) (hk : k.val < 2) : store.other p k ⦃ r => r.val = other p.val k.val ⦄ := by
  unfold store.other other
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
  · rw [if_neg (by scalar_tac)]; step*
theorem other_lt (p k : ℕ) (hk : k < 2) : other p k < 3 := by unfold other; split <;> omega
theorem digest_length (b : Bytes) : (digest b).length = 32 := by simp [digest, Mldsa.read]

theorem put_held_spec (y : Share) (j : Usize) (out : alloc.vec.Vec U8) (hj : j.val < 3) (ho : out.val.length ≤ 2 ^ 20)
    (l1 : (y.s1.val[j.val]!).val.length = 1280) (l2 : (y.s2.val[j.val]!).val.length = 1536) : store.put_held y j out ⦃ a o =>
      bytes o.val = bytes out.val ++ held y j.val ∧ (High a ↔ Over (y.s1.val[j.val]!).val ∨ Over (y.s2.val[j.val]!).val) ⦄ := by
  have := usize_big
  unfold store.put_held
  simp only [lift, bind_tc_ok]
  step as ⟨k, ek⟩
  step as ⟨o1, e1⟩
  have m1 : o1.val.length = out.val.length + 32 := by simp [e1]
  step as ⟨s, es⟩
  step as ⟨o2, e2⟩
  have m2 : o2.val.length = o1.val.length + 32 := by simp [e2]
  step as ⟨u, eu⟩
  rw [getElem!_pos y.s1.val j.val (by simpa using hj), ← eu] at l1
  step with put_values_spec u.deref o2 (by rw [deref_val]; omega) as ⟨f, o3, e3, h3⟩
  have m3 : o3.val.length = o2.val.length + 3840 := by
    rw [← bytes_length, e3, List.length_append, bytes_length, triples_length, deref_val, l1]
  step as ⟨v, ev⟩
  rw [getElem!_pos y.s2.val j.val (by simpa using hj), ← ev] at l2
  step with put_values_spec v.deref o3 (by rw [deref_val]; omega) as ⟨g, o4, e4, h4⟩
  rw [held, getElem!_pos y.keys.val j.val (by simpa using hj), getElem!_pos y.salts.val j.val (by simpa using hj),
    getElem!_pos y.s1.val j.val (by simpa using hj), getElem!_pos y.s2.val j.val (by simpa using hj), ← ek, ← es, ← eu, ← ev, high_or, h3, h4,
    e4, e3, e2, e1]
  simp [deref_val]

/-- Two shares agree at place i. -/
def Agree (y y' : Share) (i : ℕ) : Prop := y'.keys.val[i]! = y.keys.val[i]! ∧ y'.salts.val[i]! = y.salts.val[i]! ∧
  y'.s1.val[i]! = y.s1.val[i]! ∧ y'.s2.val[i]! = y.s2.val[i]!
theorem get_held_spec (x : Slice U8) (at' j : Usize) (y : Share) (hj : j.val < 3) (h : at'.val + 8512 ≤ x.val.length) :
    store.get_held x at' j y ⦃ a z => (z.party = y.party ∧ z.pk = y.pk ∧ z.t0 = y.t0 ∧ z.seal = y.seal) ∧ (∀ i ≠ j.val, Agree y z i) ∧
      held z j.val = bytes ((x.val.drop at'.val).take 8512) ∧ Wide 1280 (z.s1.val[j.val]!).val ∧ Wide 1536 (z.s2.val[j.val]!).val ∧
      (High a ↔ Over (z.s1.val[j.val]!).val ∨ Over (z.s2.val[j.val]!).val) ⦄ := by
  have big : x.val.length ≤ Usize.max := x.property
  unfold store.get_held
  simp only [lift, bind_tc_ok, s1_eq, s2_eq, Array.to_slice_mut]
  step as ⟨k, kb, ek, ekb⟩
  step as ⟨i, ei⟩
  step as ⟨t1, et1, lt1⟩
  step as ⟨c1, ec1⟩
  step as ⟨s, sb, es, esb⟩
  step as ⟨i1, ei1⟩
  step as ⟨i2, ei2⟩
  step as ⟨t2, et2, lt2⟩
  step as ⟨c2, ec2⟩
  step
  step as ⟨v1, b1, ev1, eb1⟩
  step as ⟨a3, ea3⟩
  step
  step as ⟨v3, b3, ev3, eb3⟩
  step as ⟨a5, ea5⟩
  step as ⟨i5, ei5⟩
  step as ⟨v4, b4, ev4, eb4⟩
  have z4 : v4.val = [] := by rw [ev4, ea3]; simp
  step with get_values_spec x i5 1280#usize v4 (by show _ + 3 * 1280 ≤ _; omega) z4 as ⟨f, v5, w5, t5, h5⟩
  step as ⟨i7, ei7⟩
  step as ⟨i9, ei9⟩
  step as ⟨i10, ei10⟩
  step as ⟨v6, b5, ev6, eb5⟩
  have z6 : v6.val = [] := by rw [ev6, ea5]; simp
  step with get_values_spec x i10 1536#usize v6 (by show _ + 3 * 1536 ≤ _; omega) z6 as ⟨g, v7, w7, t7, h7⟩
  subst ekb esb eb1 eb3 eb4 eb5 ea3 ea5 ec1 ec2
  have here {α : Type} [Inhabited α] (a : Std.Array α 3#usize) (v : α) : (a.set j v).val[j.val]! = v := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (show j.val < a.val.length by simpa using hj)]
  have off {α : Type} [Inhabited α] (a : Std.Array α 3#usize) (v : α) (i : ℕ) (ne : i ≠ j.val) : (a.set j v).val[i]! = a.val[i]! := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne ne.symm]
  refine ⟨fun i ne => ⟨off _ _ i ne, off _ _ i ne, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only; rw [off _ _ i ne, off _ _ i ne, off _ _ i ne]
  · dsimp only; rw [off _ _ i ne, off _ _ i ne, off _ _ i ne]
  · simp only [held, here]
    rw [Array.from_slice_val _ _ (by show c1.length = 32; omega), Array.from_slice_val _ _ (by show c2.length = 32; omega), t5, t7, et1, et2,
      List.slice, List.slice, ← bytes_append, ← bytes_append, ← bytes_append, ei10, ei9, ei7, ei5, ei2, ei1, ei, Nat.add_sub_cancel_left,
      Nat.add_sub_add_left, show 8512 = 32 + 32 + 3 * 1280 + 3 * 1536 from rfl, List.take_add, List.take_add, List.take_add]
    simp only [List.drop_drop, Nat.add_assoc]
  · simp only [here]
    exact ⟨w5, w7, by rw [high_or, h5, h7]⟩

theorem closed_spec (x : Slice U8) (h : x.val.length = 23682) :
    store.closed x ⦃ b => (b ↔ bytes (x.val.drop 23650) = digest (bytes (x.val.take 23650))) ⦄ := by
  have run (d : Std.Array U8 32#usize) : store.closed_loop ⟨0#usize, 32#usize⟩ x d 0#u8 ⦃ r =>
      (r.val = 0 ↔ ∀ k < 32, d.val[k]! = x.val[23650 + k]!) ⦄ := by
    unfold store.closed_loop
    refine index_loop _ (fun n (r : U8) => (r.val = 0 ↔ ∀ k < n, d.val[k]! = x.val[23650 + k]!)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' r hi e hr
      have hi' : i.val < 32 := hi
      simp only [store.closed_loop.body, e, bind_tc_ok, lift]
      step as ⟨a, ea⟩
      step with body_spec as ⟨n, hn⟩
      step as ⟨m, hm⟩
      step as ⟨b, eb⟩
      refine ⟨_, rfl, ?_⟩
      rw [UScalar.val_or, Nat.or_eq_zero_iff, hr, Nat.forall_lt_succ_right, UScalar.val_xor, Nat.xor_eq_zero_iff,
        getElem!_pos d.val i.val (by simpa using hi'), getElem!_pos x.val (23650 + i.val) (by omega), ← ea,
        show x.val[23650 + i.val]'(by omega) = b by rw [eb]; simp [hm, hn]]
      exact and_congr_right fun _ => ⟨UScalar.eq_of_val_eq, congrArg _⟩
    · intro it it' r e hr
      simp only [store.closed_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hr⟩
  unfold store.closed
  step with body_spec as ⟨n, hn⟩
  step as ⟨s, es, ls⟩
  step with digest_spec s as ⟨d, ed⟩
  step with run d as ⟨r, hr⟩
  step
  step as ⟨b, hb⟩
  rw [hb, decide_eq_true_eq, show r = 0#u8 ↔ r.val = 0 from ⟨congrArg _, fun c => UScalar.eq_of_val_eq c⟩, hr,
    show x.val.take 23650 = s.val by rw [es, hn]; rfl, ← ed, bytes_inj]
  refine ⟨fun c => List.ext_getElem (by simp [h]) fun k h1 h2 => ?_, fun c k hk => ?_⟩
  · have := c k (by simpa using h2)
    rw [getElem!_pos d.val k h2, getElem!_pos x.val _ (by simp at h1; omega)] at this
    rw [this, List.getElem_drop]
  · rw [← c, getElem!_pos x.val _ (by omega), getElem!_pos _ k (by simp; omega), List.getElem_drop]
end Refine.Nunatak.Store
