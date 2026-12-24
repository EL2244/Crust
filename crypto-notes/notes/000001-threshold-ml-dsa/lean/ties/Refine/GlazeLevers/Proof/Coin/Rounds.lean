import Refine.GlazeLevers.Statement.Coin
import Refine.GlazeLasting.Proof.Coin.Tape
/-! # The products by round -/
noncomputable section
namespace Refine.GlazeLevers.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers ControlFlow
open Glaze (F)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open GlazeLasting (TermsAre)
open GlazeLasting.Coin hiding rounds rounds_spec and_spec with_spec upper_spec join_round_spec forms_of_spec low_val high_spec terms_spec formed_spec chained_spec halves_spec high_joins terms_loop points_spec rounds_length rounds_getD

@[simp] theorem low_val : program.LOW.val = 23 := by simp [program.LOW]
@[step] theorem high_spec : program.HIGH ⦃ r => r.val = 31 ⦄ := by unfold program.HIGH; have := low_val; step*
@[step] theorem terms_spec : program.TERMS ⦃ r => r.val = 47 ⦄ := by unfold program.TERMS; step*
theorem join_round_spec (n : Usize) (tree : Bool) (h : 4 ≤ n.val ∧ n.val ≤ 23) : program.join_round n tree ⦃ r => r.val = joinRound n.val tree ⦄ :=
  (show glaze_lasting.program.join_round = program.join_round by with_unfolding_all rfl) ▸ GlazeLasting.Coin.join_round_spec n tree h
theorem upper_spec (n : Usize) (far : U64) (h : 4 ≤ n.val ∧ n.val ≤ 23) (hf : far.val < 2 ^ 63) :
    program.upper n far ⦃ r => Holding (r.val[0]'(by simp)).val (upper n.val far.val 1) ∧ Holding (r.val[1]'(by simp)).val (upper n.val far.val 2) ⦄ :=
  (show glaze_lasting.program.upper = program.upper by with_unfolding_all rfl) ▸ GlazeLasting.Coin.upper_spec n far h hf
theorem with_spec (x first : Usize) (c : Slice U64) {y : List F} (h : Holding c.val y) (hl : first.val + y.length ≤ 2 ^ 16) :
    program.with x first c ⦃ r => TermsAre r.val (along x.val first.val y) ⦄ :=
  (show glaze_lasting.program.with = program.with by with_unfolding_all rfl) ▸ GlazeLasting.Coin.with_spec x first c h hl
theorem forms_of_spec (i : Usize) (hi : i.val = 6 ∨ i.val = 7) : program.forms_of i ⦃ r => FormsAre r.val i.val ⦄ :=
  (show glaze_lasting.program.forms_of = program.forms_of by with_unfolding_all rfl) ▸ GlazeLasting.Coin.forms_of_spec i hi
theorem and_spec (x y t : Usize) : program.and x y t ⦃ r => TimesIs r (and x.val y.val t.val) ⦄ := by
  unfold program.and
  simp only [Std.lift, bind_tc_ok]
  exact (spec_ok _).2 ⟨.cons ⟨rfl, word_one⟩ (.cons ⟨rfl, word_one⟩ .nil), .cons ⟨rfl, word_one⟩ (.cons ⟨rfl, word_one⟩ .nil), rfl⟩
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

variable (out : alloc.vec.Vec program.Times) {w} (ho : List.Forall₂ TimesIs out.val w) (hw : w.length ≤ 64)
include ho hw
theorem high_joins (b : Usize) (hb : b.val ≤ 5) :
    program.points_loop0 ⟨0#usize, b⟩ out ⦃ r => List.Forall₂ TimesIs r.val (w ++ (joinList.take b.val).map (onCell 31)) ⦄ := by
  have all : ∀ j < 5, ((program.JOINS.val[j]!).val[0]!).val = joinList[j]!.1 ∧ ((program.JOINS.val[j]!).val[1]!).val = joinList[j]!.2.1 ∧
      ((program.JOINS.val[j]!).val[2]!).val = joinList[j]!.2.2 ∧ joinList[j]!.1 ≤ 16 ∧ joinList[j]!.2.1 ≤ 16 ∧ joinList[j]!.2.2 ≤ 16 := by
    unfold program.JOINS; decide +kernel
  unfold program.points_loop0
  refine spec_mono (push_loop TimesIs (fun p => [onCell 31 joinList[p]!]) _ _ _ _ w (by simp) ho (by simp) (by omega) ?_ ?_) fun r hr =>
    take_map _ joinList b.val hb ▸ hr
  · intro j it it' v u _ hi n hv hl
    obtain ⟨a0, a1, a2, b0, b1, b2⟩ := all j.val (by omega)
    rw [getElem!_pos program.JOINS.val j.val (by simp; omega), getElem!_pos _ _ (by simp)] at a0 a1 a2
    simp only [program.points_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩; step as ⟨i, hi⟩
    have e1 : i.val = joinList[j.val]!.2.1 := by rw [← a1, hi, ha]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨a', ha'⟩; step as ⟨i3, h3⟩
    have e3 : i3.val = joinList[j.val]!.2.2 := by rw [← a2, h3, ha']
    step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step as ⟨a'', ha''⟩; step as ⟨i6, h6⟩
    have e6 : i6.val = joinList[j.val]!.1 := by rw [← a0, h6, ha'']
    step as ⟨i7, h7⟩; step as ⟨i8, h8⟩
    step with and_spec as ⟨t, ht⟩
    rw [h2, h5, h8, h1, h4, h7, e1, e3, e6] at ht
    exact spec_bind (push_one hv hl ht) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
  · intro it it' v n
    simp only [program.points_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
theorem terms_loop {d} (hd : d = 6 ∨ d = 7) (c : alloc.vec.Vec Both) (hc : FormsAre c.val d) :
    program.points_loop2 ⟨1#usize, 8#usize⟩ out c ⦃ r => List.Forall₂ TimesIs r.val (w ++ (List.range' 1 7).map fun I =>
      ⟨along (low I) (high 0) (form d I 1), along (low I) (high 0) (form d I 2), term I⟩) ⦄ := by
  unfold program.points_loop2
  refine spec_mono (push_loop TimesIs (fun I => [⟨along (low I) (high 0) (form d I 1), along (low I) (high 0) (form d I 2), term I⟩]) _ _ _ _ w
    (by simp) ho (by simp) (by simp; omega) ?_ ?_) fun r hr => flatMap_one _ _ ▸ hr
  · intro s it it' v u _ hi n hv hl
    have hi : s.val < 8 := hi
    have := hc.1; have := low_val
    obtain ⟨g0, g1⟩ := hc.2 s.val (by omega)
    have := form_length hd s.val 1; have := form_length hd s.val 2
    simp only [program.points_loop2.body, n, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩; step as ⟨a, ha⟩; step as ⟨x, hx⟩; step as ⟨i1, h1⟩
    step with with_spec i i1 x.deref (y := form d s.val 1) (by simpa [hx, ha, alloc.vec.Vec.deref] using g0) (by omega) as ⟨s1, q1⟩
    step as ⟨i2, h2⟩; step as ⟨a', ha'⟩; step as ⟨x', hx'⟩; step as ⟨i3, h3⟩
    step with with_spec i2 i3 x'.deref (y := form d s.val 2) (by simpa [hx', ha', alloc.vec.Vec.deref] using g1) (by omega) as ⟨s2, q2⟩
    step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
    rw [hi, h1, low_val] at q1; rw [h2, h3, low_val] at q2
    exact spec_bind (push_one hv hl (y := ⟨_, _, term s.val⟩) ⟨q1, q2, by rw [h5, h4]; rfl⟩) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
  · intro it it' v n
    simp only [program.points_loop2.body, n, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
theorem points_spec (d round : Usize) (hd : d.val = 6 ∨ d.val = 7) (hw' : w.length ≤ 32) (h1 : round.val ≠ 1) :
    program.points d round out ⦃ r => List.Forall₂ TimesIs r.val (w ++ points d.val round.val) ⦄ := by
  have := low_val
  have : 6 ≤ d.val ∧ d.val ≤ 7 := by omega
  unfold program.points points
  rw [if_neg h1]
  split
  · rename_i c; subst c
    simp only [show ¬ (2#usize = 3#usize) by decide, if_false]
    step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩
    step with and_spec as ⟨t, ht⟩
    step with push_one ho (by rw [ho.length_eq]; omega) ht as ⟨o1, h1⟩
    step as ⟨wide, hwide⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
    step with high_joins o1 h1 (by simp; omega) i4 (by omega) as ⟨o2, h2⟩
    rw [show i4.val = if d.val = 6 then 1 else 5 by split <;> omega, List.append_assoc, hi, hi1, hi2, low_val] at h2
    exact h2
  · rename_i c
    rw [if_neg (show ¬ round.val = 2 from fun q => c (UScalar.eq_of_val_eq q))]
    split
    · rename_i c; subst c
      step with forms_of_spec d hd as ⟨f, hf⟩
      exact terms_loop out ho hw hd f hf
    · rename_i c
      rw [if_neg (show ¬ round.val = 3 from fun q => c (UScalar.eq_of_val_eq q))]
      exact (spec_ok _).2 (by simpa using ho)
omit ho hw

theorem rounds_eq (n d tree far) : rounds n d tree far = (List.range' 2 (max (joinRound n tree) 3 - 1)).map (products n d tree far) := by
  unfold rounds GlazeLasting.Coin.rounds
  rw [← List.map_tail, List.tail_range']
theorem rounds_spec (n d : Usize) (tree : Bool) (far : U64) (h : 4 ≤ n.val ∧ n.val ≤ 23) (hd : d.val = 6 ∨ d.val = 7) (hf : far.val < 2 ^ 63) :
    program.rounds n d tree far ⦃ r => List.Forall₂ (fun v w => List.Forall₂ TimesIs v.val w) r.val (rounds n.val d.val tree far.val) ⦄ := by
  have := joinRound_le tree h.1 h.2
  rw [rounds_eq]
  unfold program.rounds program.rounds_loop
  step with join_round_spec n tree h as ⟨j, hj⟩
  refine spec_bind (Pₘ := fun i => i.val = max (joinRound n.val tree) 3 + 1) ?_ fun i hi => ?_
  · split
    · step as ⟨x, hx⟩; scalar_tac
    · exact (spec_ok _).2 (by scalar_tac)
  refine spec_mono (push_loop (fun (v : alloc.vec.Vec program.Times) w => List.Forall₂ TimesIs v.val w) (fun r => [products n.val d.val tree far.val r])
    _ _ _ _ [] (by simp; omega) .nil (by simp) (by simp; omega) ?_ ?_) fun r hr => by simpa [flatMap_one, hi] using hr
  · intro r it it' v u h1 hr nx hv hl
    simp only [program.rounds_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step with halves_spec n tree far r h hf ⟨by simp at h1; omega, by omega⟩ as ⟨now, hn⟩
    have c1 := chained_length tree r.val 0 (half n.val)
    have c2 := chained_length tree r.val (half n.val) (n.val - half n.val)
    have c3 : half n.val ≤ n.val := by unfold half; omega
    step with points_spec now hn (by simp; split <;> simp <;> omega) d r hd (by simp; split <;> simp <;> omega) (by simp at h1; omega) as ⟨now1, hn1⟩
    exact spec_bind (push_one hv hl hn1) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
  · intro it it' v n
    simp only [program.rounds_loop.body, n, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl

theorem asked_spec (n d : Usize) (tree : Bool) (h : 4 ≤ n.val ∧ n.val ≤ 23) (hd : d.val = 6 ∨ d.val = 7) :
    program.asked n d tree ⦃ r => nats r.val = asked n.val d.val tree ⦄ := by
  have := joinRound_le tree h.1 h.2
  unfold program.asked program.asked_loop asked
  step with rounds_spec n d tree 0#u64 h hd (by simp) as ⟨all, ha⟩
  have ha : List.Forall₂ (fun v w => List.Forall₂ TimesIs v.val w) all.val (rounds n.val d.val tree 0) := ha
  have l := ha.length_eq
  have l' : (rounds n.val d.val tree 0).length ≤ 12 := by rw [rounds_eq]; simp; omega
  refine spec_mono (push_loop (fun (a : Usize) (b : ℕ) => a.val = b) (fun r => [(rounds n.val d.val tree 0)[r]!.length]) _ _ _ _ [] (by simp) .nil (by simp)
    (by simp; omega) ?_ ?_) fun r hr => ?_
  · intro r it it' v u _ hr nx hv hl
    have hr : r.val < all.val.length := by simpa using hr
    simp only [program.asked_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨x, hx⟩
    refine spec_bind (push_one hv hl ?_) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
    rw [getElem!_pos _ r.val (by omega)]
    simpa [hx] using (List.Forall₂.get ha hr (by omega)).length_eq
  · intro it it' v n
    simp only [program.asked_loop.body, n, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
  · rw [flatMap_one, List.nil_append] at hr
    have e : nats r.val = (List.range' 0 all.val.length).map fun r => (rounds n.val d.val tree 0)[r]!.length := by
      refine List.ext_getElem (by simpa [nats] using hr.length_eq) fun i h1 h2 => ?_
      simpa [nats] using List.Forall₂.get hr (by simpa [nats] using h1) (by simpa using h2)
    rw [e]
    refine List.ext_getElem (by simp [l]) fun i h1 h2 => ?_
    simp at h2
    simp [h2]
theorem asked_small {n d : ℕ} {tree} (h : 4 ≤ n ∧ n ≤ 23) (hd : d = 6 ∨ d = 7) {v : List Usize} (e : nats v = asked n d tree) : v.length ≤ 16 ∧ ∀ x ∈ v, x.val ≤ 64 := by
  have := joinRound_le tree h.1 h.2
  rw [asked, rounds_eq, List.map_map] at e
  refine ⟨by have := congrArg List.length e; simp [nats] at this; omega, fun x m => ?_⟩
  have m' : x.val ∈ nats v := List.mem_map_of_mem m
  rw [e] at m'
  obtain ⟨r, -, q⟩ := List.mem_map.1 m'
  have c1 := chained_length tree r 0 (half n); have c2 := chained_length tree r (half n) (n - half n)
  have c3 : half n ≤ n := by unfold half; omega
  have c4 : (points d r).length ≤ 9 := by unfold points; dsimp only; split_ifs <;> simp
  rw [← q]; simp only [Function.comp, products, List.length_append]; split <;> simp <;> omega
end Refine.GlazeLevers.Coin
