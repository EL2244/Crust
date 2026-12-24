import Refine.GlazeLasting.Proof.Coin.Tape.Small
import Refine.GlazeProof.Proof.Runs
/-! # The products of the two halves and their join -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting ControlFlow
open Glaze (F)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)

theorem half_val (n : Usize) : core.num.Usize.div_ceil n 2#usize ⦃ r => r.val = half n.val ⦄ :=
  spec_mono (core.num.Usize.div_ceil_spec n 2#usize (by simp)) fun r hr => by rw [hr]; rfl
theorem join_round_spec (n : Usize) (tree : Bool) (h : 4 ≤ n.val ∧ n.val ≤ 23) : program.join_round n tree ⦃ r => r.val = joinRound n.val tree ⦄ := by
  have := joinRound_le tree h.1 h.2
  unfold program.join_round joinRound at *
  step with half_val as ⟨a, ha⟩
  have : 2 ≤ a.val ∧ a.val ≤ 12 := by unfold half at ha; omega
  cases tree
  · simpa using ha
  · simp only [if_true] at this ⊢
    step as ⟨b, hb⟩; step as ⟨c, hc⟩
    have : c.val ≤ 10 := by rw [hc, hb, ha]; simp at *; omega
    step as ⟨d, hd⟩
    have e : d.val = c.val := by rw [hd, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    step as ⟨x, hx⟩
    rw [hx, e, hc, hb, ha]
theorem upper_spec (n : Usize) (far : U64) (h : 4 ≤ n.val ∧ n.val ≤ 23) (hf : far.val < 2 ^ 63) :
    program.upper n far ⦃ r => Holding (r.val[0]'(by simp)).val (upper n.val far.val 1) ∧ Holding (r.val[1]'(by simp)).val (upper n.val far.val 2) ⦄ := by
  unfold program.upper program.upper_loop
  simp only [Std.lift, bind_tc_ok]
  step with units_spec as ⟨i, hi⟩
  step with unit_word hi as ⟨unit, hu⟩
  step with half_val as ⟨low, hl⟩
  have : 2 ≤ low.val ∧ low.val < n.val := by unfold half at hl; omega
  step as ⟨a, ha⟩; step as ⟨b, hb⟩
  let G (p i : ℕ) : F := gamma n.val far.val (i + 1) ^ p - gamma n.val far.val i ^ p
  refine index_loop _ (fun k (y : Std.Array (alloc.vec.Vec U64) 2#usize × U64) => 1 ≤ k ∧ Has (y.1.val[0]'(by simp)).val (k - 1) (G 1) ∧
    Has (y.1.val[1]'(by simp)).val (k - 1) (G 2) ∧ Word y.2 (gamma n.val far.val (k - 1))) _ _ _ _ (by simp; omega)
    ⟨le_rfl, ⟨by simp [Array.make], by simp⟩, ⟨by simp [Array.make], by simp⟩, Word.congr word_zero (by simp [gamma]; omega)⟩ ?_ ?_
  · rintro k it it' ⟨y, before⟩ hk nx ⟨k1, g0, g1, wb⟩
    dsimp only at g0 g1 wb
    have l0 := g0.1; have l1 := g1.1
    simp only [program.upper_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step with signed hf as ⟨f, wf⟩
    step with signed (x := low) (by omega) as ⟨f1, w1⟩
    step as ⟨f2, w2⟩; step as ⟨last, wl⟩; step as ⟨i3, h3⟩
    refine spec_bind (Pₘ := fun v => Word v (gamma n.val far.val k.val)) ?_ fun value wv => ?_
    · unfold gamma
      split
      · rename_i c
        rw [if_pos (by rw [← hl, ← h3, c])]
        exact (spec_ok _).2 (Word.congr wl (by rw [hl, mul_comm]))
      · rename_i c
        rw [if_neg fun q => c (UScalar.eq_of_val_eq (by rw [h3, hl, q]))]
        step with signed (x := k) (by omega) as ⟨f3, w3⟩
        exact spec_mono (MoulinUnaided.fp_mul hu w3) fun r hr => Word.congr hr (mul_comm ..)
    step as ⟨v, vb, hv, hvb⟩; step as ⟨f3, w3⟩
    step with alloc.vec.Vec.push_spec v f3 (by rw [hv]; scalar_tac) as ⟨v1, h1⟩
    step as ⟨v2, vb2, hv2, hvb2⟩
    step with MoulinUnaided.fp_mul wv wv as ⟨f4, w4⟩
    step with MoulinUnaided.fp_mul wb wb as ⟨f5, w5⟩
    step with MoulinUnaided.fp_sub w4 w5 as ⟨f6, w6⟩
    have e2 : v2.val = (y.val[1]'(by simp)).val := by simp [hv2, hvb]
    step with alloc.vec.Vec.push_spec v2 f6 (by rw [e2]; scalar_tac) as ⟨v3, h3'⟩
    have ek : k.val + 1 - 1 = k.val - 1 + 1 := by omega
    have ek' : k.val - 1 + 1 = k.val := by omega
    refine ⟨_, rfl, by omega, ?_, ?_, by simpa using wv⟩
    · have : ((vb2 v3).val[0]'(by simp)).val = (y.val[0]'(by simp)).val ++ [f3] := by simp [hvb2, hvb, h1, hv]
      rw [this, ek]
      exact g0.push (by simpa [G, ek'] using w3)
    · have : ((vb2 v3).val[1]'(by simp)).val = (y.val[1]'(by simp)).val ++ [f6] := by simp [hvb2, h3', e2]
      rw [this, ek]
      exact g1.push (by simpa [G, ek', sq] using w6)
  · rintro it it' ⟨y, before⟩ nx ⟨-, g0, g1, -⟩
    simp only [program.upper_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [show b.val - 1 = n.val - half n.val by omega] at g0 g1
    exact (spec_ok _).2 ⟨_, rfl, g0.holding_map, g1.holding_map⟩

theorem chained_spec (tree : Bool) (round d a len : Usize) (out : alloc.vec.Vec program.Times) {w} (ho : List.Forall₂ TimesIs out.val w)
    (hw : w.length ≤ 64) (hd : d.val + 1 = round.val) (hr : round.val ≤ 12) (ha : a.val ≤ 12) (hl : 1 ≤ len.val ∧ len.val ≤ 12) :
    program.halves_loop0_loop0 ⟨1#usize, len⟩ tree round out d a ⦃ r => r.1 = tree ∧ List.Forall₂ TimesIs r.2.val (w ++ chained tree round.val a.val len.val) ⦄ := by
  have bits : d.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  unfold program.halves_loop0_loop0 chained
  rw [show round.val - 1 = d.val by omega]
  generalize hg : (fun i : ℕ => if tree = true then (if i.testBit d.val then [and (a.val + (i >>> d.val <<< d.val) - 1) (a.val + i) (a.val + i)] else [])
    else if i = round.val then [and (a.val + i - 1) (a.val + i) (a.val + i)] else []) = g
  refine index_loop _ (fun k (y : Bool × alloc.vec.Vec program.Times) => 1 ≤ k ∧ y.1 = tree ∧
    List.Forall₂ TimesIs y.2.val (w ++ (List.range' 1 (k - 1)).flatMap g) ∧ y.2.val.length ≤ 64 + k) _ _ _ _ (by simp; omega)
    ⟨le_rfl, rfl, by simpa using ho, by rw [ho.length_eq]; simp; omega⟩ ?_ ?_
  · rintro i it it' ⟨t, y⟩ hi nx ⟨k1, rfl, hy, hn⟩
    dsimp only at hy hn
    have close {z : alloc.vec.Vec program.Times} (hz : List.Forall₂ TimesIs z.val (w ++ (List.range' 1 (i.val - 1)).flatMap g ++ g i.val))
        (hg : (g i.val).length ≤ 1) : 1 ≤ i.val + 1 ∧ List.Forall₂ TimesIs z.val (w ++ (List.range' 1 (i.val + 1 - 1)).flatMap g) ∧
          z.val.length ≤ 64 + (i.val + 1) := by
      refine ⟨by omega, ?_, by have := hy.length_eq; rw [hz.length_eq, List.length_append]; omega⟩
      rw [show i.val + 1 - 1 = i.val - 1 + 1 by omega, List.range'_concat, List.flatMap_append, ← List.append_assoc]
      simpa [show 1 + (i.val - 1) = i.val by omega] using hz
    simp only [program.halves_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    cases t
    · simp only [Bool.false_eq_true, if_false, bind_tc_ok, Std.uncurry_apply_pair] at hg ⊢
      split
      · rename_i c
        have e : g i.val = [and (a.val + i.val - 1) (a.val + i.val) (a.val + i.val)] := by rw [← hg]; simp [c]
        step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
        step with and_spec as ⟨x, hx⟩
        step with push_one hy (by omega) hx as ⟨z, hz⟩
        have := close (z := z) (by rw [e]; simpa [*] using hz) (by simp [e])
        exact ⟨_, rfl, this.1, rfl, this.2⟩
      · rename_i c
        have e : g i.val = [] := by rw [← hg]; exact if_neg fun q => c (UScalar.eq_of_val_eq q)
        have := close (z := y) (by simpa [e] using hy) (by simp [e])
        exact (spec_ok _).2 ⟨_, rfl, this.1, rfl, this.2⟩
    · simp only [if_true, bind_assoc] at hg ⊢
      step as ⟨i1, h1⟩
      have tb : i.val.testBit d.val ↔ i1 &&& 1#usize = 1#usize := by
        rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← h1, UScalar.eq_equiv]; simp
      split
      · rename_i c
        have tb := tb.2 c
        have e : g i.val = [and (a.val + (i.val >>> d.val <<< d.val) - 1) (a.val + i.val) (a.val + i.val)] := by rw [← hg]; simp [tb]
        have le : i.val >>> d.val <<< d.val ≤ i.val := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self ..
        have pos : 0 < i.val >>> d.val <<< d.val := by
          rw [Nat.shiftLeft_eq]
          refine Nat.mul_pos (Nat.pos_of_ne_zero fun z => ?_) (Nat.two_pow_pos _)
          rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, z] at tb; simp at tb
        simp only [bind_assoc]
        step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
        have e4 : i4.val = i.val >>> d.val <<< d.val := by rw [h4, h3]; exact Nat.mod_eq_of_lt (by scalar_tac)
        clear h4
        step as ⟨i5, h5⟩; step as ⟨i6, h6⟩; step as ⟨i7, h7⟩; step as ⟨i8, h8⟩
        step with and_spec as ⟨x, hx⟩
        step with push_one hy (by omega) hx as ⟨z, hz⟩
        have := close (z := z) (by rw [e]; simpa [*] using hz) (by simp [e])
        exact ⟨_, rfl, this.1, rfl, this.2⟩
      · rename_i c
        have e : g i.val = [] := by rw [← hg]; exact if_neg fun q => c (tb.1 q)
        have := close (z := y) (by simpa [e] using hy) (by simp [e])
        simp only [bind_tc_ok, Std.uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, this.1, rfl, this.2⟩
  · rintro it it' ⟨t, y⟩ nx ⟨-, rfl, hy, -⟩
    simp only [program.halves_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, hy⟩
theorem chained_length (tree r a len) : (chained tree r a len).length ≤ len := by
  unfold chained
  rw [List.length_flatMap]
  refine le_trans (List.sum_le_card_nsmul _ 1 ?_) (by simp)
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  split_ifs <;> simp

theorem next_i32 (a b c : I32) (h : a.val < b.val) (hc : c.val = a.val + 1) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 ⟨a, b⟩ = ok (some a, ⟨c, b⟩) := by
  have e1 : core.iter.range.StepI32.partialOrdInst.lt a b = ok (decide (a.val < b.val)) := rfl
  have e2 : core.iter.range.StepI32.cloneInst.clone a = ok a := rfl
  have h1 : a.val + 1 ≤ IScalar.max .I32 := by scalar_tac
  have key : core.iter.range.IScalarStep.forward_checked a 1#usize ⦃ o => o = some c ⦄ := by
    unfold core.iter.range.IScalarStep.forward_checked
    rw [dif_pos (by simpa using h1)]
    exact (spec_ok _).2 (congrArg some (IScalar.eq_of_val_eq (by simp [hc])))
  obtain ⟨_, e3, rfl⟩ := spec_imp_exists key
  unfold core.iter.range.IteratorRange.next
  rw [e1, e2]
  simp only [h, decide_true, if_true, bind_tc_ok]
  show (core.iter.range.IScalarStep.forward_checked a 1#usize >>= _) = _
  rw [e3]; simp
theorem last_i32 (a : I32) : core.iter.range.IteratorRange.next core.iter.range.StepI32 ⟨a, a⟩ = ok (none, ⟨a, a⟩) := by
  have e1 : core.iter.range.StepI32.partialOrdInst.lt a a = ok (decide (a.val < a.val)) := rfl
  unfold core.iter.range.IteratorRange.next
  rw [e1]; simp
theorem halves_spec (n : Usize) (tree : Bool) (far : U64) (round : Usize) (h : 4 ≤ n.val ∧ n.val ≤ 23) (hf : far.val < 2 ^ 63)
    (hr : 1 ≤ round.val ∧ round.val ≤ 12) : program.halves n tree far round (alloc.vec.Vec.new _) ⦃ r => List.Forall₂ TimesIs r.val
      (chained tree round.val 0 (half n.val) ++ chained tree round.val (half n.val) (n.val - half n.val) ++ if round.val = joinRound n.val tree then
        [⟨along (half n.val - 1) (half n.val) (upper n.val far.val 1), along (half n.val - 1) (half n.val) (upper n.val far.val 2), term 0⟩] else []) ⦄ := by
  unfold program.halves
  step with half_val as ⟨hf', hh⟩
  have : 2 ≤ hf'.val ∧ hf'.val ≤ 12 ∧ hf'.val < n.val ∧ n.val - hf'.val ≤ 12 := by unfold half at hh; omega
  step as ⟨d, hd⟩
  rw [← hh]
  have c1 := chained_length tree round.val 0 hf'.val
  have c2 := chained_length tree round.val hf'.val (n.val - hf'.val)
  refine spec_bind (Pₘ := fun r => r.1 = tree ∧ List.Forall₂ TimesIs r.2.val
    (chained tree round.val 0 hf'.val ++ chained tree round.val hf'.val (n.val - hf'.val))) ?_ ?_
  · have n0 := next_i32 0#i32 2#i32 1#i32 (by decide) (by decide)
    have n1 := next_i32 1#i32 2#i32 2#i32 (by decide) (by decide)
    have n2 := last_i32 2#i32
    unfold program.halves_loop0
    rw [Glaze.loop_turn]
    simp only [program.halves_loop0.body, n0, bind_tc_ok, Std.uncurry_apply_pair, if_true, bind_assoc]
    refine spec_bind (chained_spec tree round d 0#usize hf' _ (w := []) .nil (by simp) (by omega) hr.2 (by simp) (by omega)) ?_
    rintro ⟨t, y⟩ ⟨rfl, hy⟩
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    rw [Glaze.loop_turn]
    simp only [program.halves_loop0.body, n1, bind_tc_ok, Std.uncurry_apply_pair, bind_assoc, show ¬ (1#i32 = 0#i32) by decide, if_false]
    step as ⟨m, hm⟩
    refine spec_bind (chained_spec t round d hf' m y hy (by simp at c1 ⊢; omega) (by omega) hr.2 (by omega) (by omega)) ?_
    rintro ⟨t', z⟩ ⟨rfl, hz⟩
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    rw [Glaze.loop_turn]
    simp only [program.halves_loop0.body, n2, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨rfl, by simpa [hm] using hz⟩
  · rintro ⟨t, y⟩ ⟨rfl, hy⟩
    dsimp only at hy c1 c2
    simp only [Std.uncurry_apply_pair]
    step with join_round_spec n t h as ⟨j, hj⟩
    split
    · rename_i c
      rw [if_pos (by rw [c, hj])]
      step with upper_spec n far h hf as ⟨u, u0, u1⟩
      have ul (p) : (upper n.val far.val p).length ≤ 23 := by simp [upper]; omega
      have := ul 1; have := ul 2
      step as ⟨i1, h1⟩; step as ⟨v, hv⟩
      step with with_spec i1 hf' v.deref (y := upper n.val far.val 1) (by simpa [hv, alloc.vec.Vec.deref] using u0) (by omega) as ⟨s1, q1⟩
      step as ⟨i2, h2⟩; step as ⟨v2, hv2⟩
      step with with_spec i2 hf' v2.deref (y := upper n.val far.val 2) (by simpa [hv2, alloc.vec.Vec.deref] using u1) (by omega) as ⟨s2, q2⟩
      step as ⟨i3, h3⟩
      exact push_one hy (by rw [hy.length_eq, List.length_append]; omega) ⟨h1 ▸ q1, h2 ▸ q2, h3⟩
    · rename_i c
      rw [if_neg fun q => c (UScalar.eq_of_val_eq (q.trans hj.symm))]
      exact (spec_ok _).2 (by simpa using hy)

end Refine.GlazeLasting.Coin
