import FaestRefine.Proof.SignDefs
import FaestRefine.Proof.Challenge
/-! challenge.rs: the search for the counter -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)
attribute [local step] Basic.new_spec Basic.absorb_spec variant_eq_spec

/-- The crate's result is that of the search. -/
def Found (o : Option (U32 × challenge.Chall3)) (r : Option (E.C.Key × BitVec 32)) : Prop :=
  match o, r with
  | none, none => True
  | some (ctr, c), some (ch3, n) => ctr.bv = n ∧ E.C.admissible ch3 = true ∧ ChalOf E c (ch3.setWidth _)
  | _, _ => False

theorem search_add (f) (a b ctr : Nat) : search E f (a + b) ctr = (search E f a ctr).or (search E f b (ctr + a)) := by
  induction a generalizing ctr with
  | zero => simp [search]
  | succ a ih =>
    rw [Nat.add_right_comm, search, search, ih, show ctr + 1 + a = ctr + (a + 1) by omega]
    split <;> simp

theorem outputs_spec (s : challenge.LastHash) (first : U32) (h : first.val + 7 < 2 ^ 32) :
    s.outputs first ⦃ r => ∀ j < 8, Enc r.val[j]!.val (xof .H23 (s.input ++ toBits (BitVec.ofNat 32 (first.val + j))) 128) ⦄ := by
  unfold challenge.LastHash.outputs challenge.LastHash.outputs_loop
  refine spec_bind (fill_loop _ (fun j (x : Bytes 5#usize) => bits x.val = toBits (BitVec.ofNat 32 (first.val + j)) ++
    bits [hash.CHALL3]) 0#usize 8#usize _ (by simp) le_rfl ?_ ?_) fun t ⟨ht, _⟩ => ?_
  · intro i it it' x _ hi e _ hx
    have hi : i.val < 8 := hi
    have hx := hx i.val (.inr le_rfl)
    simp only [challenge.LastHash.outputs_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨a, back, ha, hback⟩; step as ⟨u, back', _, _, hu⟩; step as ⟨j, hj⟩; step as ⟨w, hw⟩
    refine ⟨back' w, ?_, by rw [hback]⟩
    have : a.val = .replicate 5 hash.CHALL3 := by
      rw [ha, ← getElem!_pos, hx]; simp [hi, -List.reduceReplicate]
    have e : j.bv = BitVec.ofNat 32 (first.val + i.val) := by
      rw [show first.val + i.val = j.val by scalar_tac]; simp
    rw [← e, ← u32_to_le, ← bits_append, hu, this, hw]
    simp [List.setSlice!, List.take_of_length_le]
  · intro it it' x e
    simp [challenge.LastHash.outputs_loop.body, e]
  simp only [shake.Shake.times8, Std.lift, bind_tc_ok]
  step; step; step; step; step; step; step; step
  step with Hash.absorb8_spec as ⟨st, back, hst, hb⟩
  · exact ⟨40, by simp [Array.make]⟩
  simp only [hb, id]
  rw [shake.ShakeTimes8.finish, if_pos (by simp), spec_ok]
  intro j hj
  have := ht j (by simp) hj
  have e : st.inputs.getD j [] = s.input ++ bits t.val[j]!.val := by
    rw [hst]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    all_goals simp [*, Array.make]
  simp only [Array.from_val, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]
  rw [e, this, ← List.append_assoc]
  exact Basic.enc_output 16 _ _ _ (by simp [hash.CHALL3, domain])

theorem first_accepted_spec (f : BitVec 32 → E.C.Key) (first : U32) (h : first.val + 7 < 2 ^ 32)
    (r : Std.Array (Bytes 16#usize) 8#usize) (hr : ∀ j < 8, Enc r.val[j]!.val (f (.ofNat 32 (first.val + j)))) :
    challenge.first_accepted E.p first r ⦃ o => Found E o (search E f 8 first.val) ⦄ := by
  show challenge.first_accepted_loop E.p first r none 0#usize ⦃ _ ⦄
  refine loop.spec_decr_nat (fun x => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ Found E x.1 (search E f x.2.val first.val)) _ _ _ ?_ ⟨by simp, by simp [search, Found]⟩
  rintro ⟨o, j⟩ ⟨hj, ho⟩
  dsimp only at hj ho
  have parts := search_add E f j.val (8 - j.val) first.val
  rw [show j.val + (8 - j.val) = 8 by omega] at parts
  simp only [challenge.first_accepted_loop.body]
  obtain _ | o := o
  on_goal 2 =>
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, spec_ok, parts]
    revert ho; cases search E f j.val first.val <;> simp [Found]
  have none : search E f j.val first.val = none := by
    revert ho; cases search E f j.val first.val <;> simp [Found]
  simp only [core.option.Option.is_none, Option.isNone_none, if_true]
  split
  on_goal 2 => rw [spec_ok, show 8 = j.val by scalar_tac]; exact ho
  have next : search E f (j.val + 1) first.val = search E f 1 (first.val + j.val) := by rw [search_add, none, Option.none_or]
  generalize hs : search E f (j.val + 1) first.val = s at next
  simp only [search] at next
  step as ⟨a, ha⟩
  have ha' := hr j (by scalar_tac)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha] at ha'
  have adm := admissible_iff E.ok (f (.ofNat 32 (first.val + j.val)))
  step with chall3_from_bytes_spec E (h := ha') as ⟨c, hc⟩
  obtain _ | c := c
  · rw [if_neg (by simp_all)] at next
    simp only [bind_tc_ok]
    step as ⟨k, hk⟩
    exact ⟨by scalar_tac, by rw [hk, hs, next]; trivial, by scalar_tac⟩
  simp only [challenge.Chall3.fits, bind_assoc, bind_tc_ok, Std.lift]
  step with revealed_nodes_spec E hc.2 as ⟨v, hv⟩
  have lv := congrArg List.length hv
  have := E.p_open
  rw [hc.2.params]
  split
  · have : E.C.admissible (f (.ofNat 32 (first.val + j.val))) = true := adm.2 ⟨hc.1, by simp at lv; scalar_tac⟩
    rw [if_pos this] at next
    step as ⟨q, hq⟩; step as ⟨k, hk⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [hk, hs, next]
    exact ⟨by rw [show first.val + j.val = q.val by scalar_tac]; simp, this, hc.2⟩
  · rw [if_neg fun h => by have := (adm.1 h).2; simp at lv; scalar_tac] at next
    simp only [bind_tc_ok]
    step as ⟨k, hk⟩
    exact ⟨by scalar_tac, by rw [hk, hs, next]; trivial, by scalar_tac⟩

theorem grind_spec (v : params.Variant) (b : Bytes 56#usize) (a : Std.Array K 7#usize) (m : Bytes 32#usize)
    (ch2 : E.C.Ch2) (mu : E.C.Mu) (hb : Enc b.val ch2) (hm : Enc m.val mu) :
    challenge.LastHash.new v b a m ⦃ s => s.grind E.p ⦃ o => match o, search E (lastHash E ch2 a.val mu v) (2 ^ 32) 0 with
      | none, none => True
      | some (ctr, c), some (ch3, n) => ctr.bv = n ∧ E.C.admissible ch3 = true ∧ ChalOf E c (ch3.setWidth _)
      | _, _ => False ⦄ ⦄ := by
  have : challenge.LastHash.new v b a m ⦃ s => ∀ ctr, s.input ++ toBits ctr = lastInput E ch2 a.val mu ctr v ⦄ := by
    unfold challenge.LastHash.new; cases v <;> step*
    all_goals simp_all [lastInput, z3, z3', alloc.vec.Vec.deref]
  refine spec_mono this fun s hs => ?_
  generalize hf : lastHash E ch2 a.val mu v = f
  show challenge.LastHash.grind_loop s E.p none 0#u32 ⦃ o => Found E o (search E f (2 ^ 32) 0) ⦄
  refine loop.spec_decr_nat (fun x => 2 ^ 29 - x.2.val)
    (fun x => x.2.val ≤ 2 ^ 29 ∧ Found E x.1 (search E f (8 * x.2.val) 0)) _ _ _ ?_ ⟨by simp, by simp [search, Found]⟩
  rintro ⟨o, g⟩ ⟨hg, ho⟩
  dsimp only at hg ho
  have split := search_add E f (8 * g.val) (2 ^ 32 - 8 * g.val) 0
  rw [show 8 * g.val + (2 ^ 32 - 8 * g.val) = 2 ^ 32 by omega] at split
  simp only [challenge.LastHash.grind_loop.body]
  obtain _ | o := o
  · have none : search E f (8 * g.val) 0 = none := by
      revert ho; cases search E f (8 * g.val) 0 <;> simp [Found]
    simp only [core.option.Option.is_none, Option.isNone_none, if_true]
    step as ⟨n, hn⟩
    have hn : n.val = 2 ^ 29 := by simpa [U32.size, U32.numBits] using hn
    split
    · step as ⟨i, hi⟩
      step with outputs_spec as ⟨r, hr⟩
      step with first_accepted_spec E f (hr := fun j hj => by rw [← hf, lastHash, ← hs]; exact hr j hj) as ⟨o, ho⟩
      step as ⟨g', hg'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rwa [hg', Nat.mul_succ, search_add, none, Option.none_or, Nat.zero_add, ← hi]
    · rw [spec_ok, show 2 ^ 32 = 8 * g.val by scalar_tac]; exact ho
  · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false, spec_ok, split]
    revert ho; cases search E f (8 * g.val) 0 <;> simp [Found]

end FaestRefine
