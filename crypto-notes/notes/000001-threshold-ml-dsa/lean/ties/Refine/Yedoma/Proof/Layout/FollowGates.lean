import Refine.Yedoma.Proof.Layout.FollowBase
import Refine.Yedoma.Proof.Layout.PurePools
/-! # The code follows the steps on gates and powers -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Proof.Laying
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine.program (Wire Public Place Picks Family Ring Tie)
open Builder (on Makes)
open Deal (IsDealing Dealing pairs)
open Refine.Yedoma.Pure
variable [X : Engine] {c : gates.Builder} {b : Builder} {p : profile.Profile} {o : items.Order} {d : deal.Dealing} {D : Dealing}

theorem gate_bits_f {family N a} (run : ((List.range 10).mapM fun _ => on (Build.source family .Bit N)) (.of c) = some (a, b))
    {n : Usize} (en : n.val = N) :
    layout.gate_bits c family n ⦃ r c' => r.val = a ∧ Builder.of c' = b ∧ c'.preparers = c.preparers ∧ a.length = 10 ⦄ := by
  have len : a.length = 10 := by simpa using mapM_length run
  unfold layout.gate_bits layout.gate_bits_loop
  refine map_follows _ _ _ (fun x y t => x.2.val = y ∧ Builder.of x.1 = t ∧ x.1.preparers = c.preparers) _ _ _
    (by simp [profile.GATE_BITS]) run ⟨rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨c1, out⟩ y t z u h e hy ⟨rfl, rfl, hp⟩ r
    simp only [layout.gate_bits_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    dsimp only at hy hp
    have := big
    simp only [List.length_range] at h
    step with source_f r en as ⟨w1, p, g1, g2⟩
    step as ⟨o, ho⟩
    simp_all
  · rintro it it' ⟨c1, out⟩ e ⟨rfl, rfl, hp⟩
    simpa [layout.gate_bits_loop.body, e, len] using hp

theorem setOf_snoc {l : List ℕ} {j : Usize} (hj : j.val < 32) {bit : U32} (e : bit.val = 2 ^ j.val) :
    setOf l ||| bit = setOf (l ++ [j.val]) := by
  refine UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun i => ?_)
  have h1 := testBit_setOf (l := l) (j := i)
  have h2 := testBit_setOf (l := l ++ [j.val]) (j := i)
  rw [UScalar.val_or, Nat.testBit_or, e, Nat.testBit_two_pow, Bool.eq_iff_iff, h2]
  simp only [Bool.or_eq_true, h1, decide_eq_true_eq, List.mem_append, List.mem_singleton]
  constructor
  · rintro (⟨a, b⟩ | rfl); exacts [⟨a, .inl b⟩, ⟨hj, .inr rfl⟩]
  · rintro ⟨a, b | rfl⟩; exacts [.inl ⟨a, b⟩, .inr rfl]
theorem forM_as_fold {σ γ : Type} (g : γ → Does σ PUnit) (l : List γ) : l.forM g = l.foldlM (fun _ x => g x) () := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.forM, ih, List.foldlM_cons]

variable (H : Deps)
include H
theorem gate_run_f {F T N a} (run : Program.gateRun F T N (.of c) = some (a, b)) {f t n : Usize} (ef : f.val = F) (et : t.val = T)
    (en : n.val = N) (hf : F ≤ 12) (ht : T ≤ 32) (hc : 0 < card c.preparers) :
    layout.gate_run c f t n ⦃ r c' => GateRun.of r = a ∧ Builder.of c' = b ∧ c'.preparers = c.preparers ⦄ := by
  subst ef et en
  have h64 := H.h64
  have := big
  replace run := run_bind.1 run
  obtain ⟨_, _, r0, run⟩ := run
  cases run_get.1 r0
  replace run := run_bind.1 run
  obtain ⟨led, u1, r1, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨last, u2, r2, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨mu, u3, r3, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨sum, u4, r4, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨side, u5, r5, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨tie, u6, r6, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨_, u7, r7, run⟩ := run
  cases run
  have e0 : (Builder.of c).preparers = c.preparers := rfl
  simp only [e0] at r1 r2 r4 r7 ⊢
  unfold layout.gate_run
  step as ⟨i, hi⟩
  step as ⟨senders, hs⟩
  rw [hi] at hs
  have hl : senders.val.length = f.val + 1 := by simpa [nats, inTurn_length] using congrArg List.length hs
  have hm (k : ℕ) (hk : k < senders.val.length) : senders.val[k].val = (inTurn c.preparers t.val (f.val + 1))[k]! ∧ senders.val[k].val < 32 := by
    have : senders.val[k].val ∈ inTurn c.preparers t.val (f.val + 1) := hs ▸ List.mem_map_of_mem (List.getElem_mem hk)
    exact ⟨by rw [← hs]; simp [nats, hk], (mem_listed.1 (mem_inTurn hc this)).1⟩
  have loop0 : layout.gate_run_loop0 ⟨0#usize, f⟩ c n senders 0#u32 (alloc.vec.Vec.new _) ⦃ c' set bits =>
      Builder.of c' = u1 ∧ c'.preparers = c.preparers ∧ set = setOf ((inTurn c.preparers t.val (f.val + 1)).take f.val) ∧
        columnsOf bits.val = led ∧ ∀ x ∈ led, x.length = 10 ⦄ := by
    unfold layout.gate_run_loop0
    refine map_follows _ _ _ (fun x y u => Builder.of x.1 = u ∧ x.1.preparers = c.preparers ∧
      x.2.1 = setOf ((inTurn c.preparers t.val (f.val + 1)).take y.length) ∧ columnsOf x.2.2.val = y ∧ ∀ x ∈ y, x.length = 10) _ _ _
      (by simp) r1 ⟨rfl, rfl, by simp [setOf, word32]; rfl, rfl, by simp⟩ ?_ ?_
    · rintro k it it' ⟨c1, set, out⟩ y t z u h e hy ⟨rfl, hp, hset0, rfl, h10⟩ r
      dsimp only at hset0
      subst hset0
      simp only [layout.gate_run_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      simp only [List.length_range] at h
      simp only [List.getElem_range] at r
      dsimp only at hp
      have hy' : out.val.length = k.val := by simpa [columnsOf] using hy
      obtain ⟨m1, m2⟩ := hm k.val (by omega)
      step as ⟨j, hj⟩
      rw [← m1, ← hj, word_of_val, ← hy] at r
      step with gate_bits_f r rfl as ⟨v, c2, g1, g2, g3, g4⟩
      step as ⟨o, ho⟩
      step as ⟨j', hj'⟩
      have : j'.val < 32 := by rw [hj']; exact m2
      step as ⟨bit, hbit⟩
      step as ⟨set', hset⟩
      refine ⟨_, rfl, g2, by rw [g3, hp], ?_, by simp [ho, columnsOf, g1], by simpa [or_imp, forall_and, g4] using h10⟩
      have hb : bit.val = 2 ^ j'.val := by
        rw [hbit]; simp only [Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simpa [U32.size, U32.numBits] using Nat.pow_lt_pow_right (by omega) this)
      rw [show set' = setOf _ ||| bit from UScalar.eq_of_val_eq (by simpa using hset), setOf_snoc this hb, List.length_append, hy,
        List.length_singleton, List.take_succ_eq_append_getElem (by simp [inTurn_length]; omega), hj', m1]
      simp [inTurn_length, show k.val < f.val + 1 by omega]
    · rintro it it' ⟨c1, set, out⟩ e ⟨h1, h2, h3, h4, h5⟩
      have : led.length = f.val := by simpa using mapM_length r1
      simp only [layout.gate_run_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact spec_of_eq rfl ⟨_, rfl, h1, h2, this ▸ h3, h4, h5⟩
  have hled : led.length = f.val := by simpa using mapM_length r1
  step with loop0 as ⟨c1, set, bits, g1, g2, g3, g4, g5⟩
  subst g1 g3
  step with gate_bits_f r2 rfl as ⟨v, c2, g6, g7, g8, g9⟩
  subst g7
  have hb : bits.val.length = f.val := by simpa [columnsOf, hled] using congrArg List.length g4
  step as ⟨bits1, hb1⟩
  step with source_f r3 rfl as ⟨mu', p1, m1, m2⟩
  subst m2
  step as ⟨i1, hi1⟩
  have : 0 < card c2.preparers := by rw [g8, g2]; exact hc
  step as ⟨pan, hpan⟩
  rw [g8, g2, hi1] at hpan
  subst hpan
  step with sum_f (c := { c2 with program := p1 }) r4 (n := n) (r := 1#usize) rfl rfl as ⟨sum', p2, m3, m4⟩
  subst m4
  step with given_f (c := { c2 with program := p2 }) r5 (n := n) (r := 1#usize) rfl rfl as ⟨side', p3, m5, m6⟩
  subst m6 m5
  step with tie_f (c := { c2 with program := p3 }) r6 as ⟨tie', p4, m7, m8⟩
  subst m8 m7
  have loop1 : layout.gate_run_loop1 ⟨0#usize, f⟩ p4 senders bits1 tie' ⦃ q => Builder.of { c2 with program := q } = b ⦄ := by
    unfold layout.gate_run_loop1
    rw [forM_as_fold] at r7
    refine list_follows _ _ _ (fun _ x _ u => Builder.of { c2 with program := x } = u) _ 0#usize f _
      (by simp [inTurn_length, hled]) r7 rfl ?_ ?_
    · rintro k it it' q y u z u' - hk e rfl h r
      simp only [layout.gate_run_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      obtain ⟨n1, n2⟩ := hm k.val (by omega)
      have : k.val < bits1.val.length := by simp [hb1, hb]; omega
      step as ⟨j, hj⟩
      step as ⟨v1, hv1⟩
      have hv : v1.val = led[k.val] := by simp [hv1, hb1, ← g4, columnsOf, List.getElem_append_left (show k.val < bits.val.length by omega)]
      have h10 := g5 _ (List.getElem_mem (show k.val < led.length by omega))
      step with (H.lanes h64).2.1 (alloc.vec.Vec.deref v1) (by simp [alloc.vec.Vec.deref, hv, h10]) as ⟨w, hw⟩
      step with numbers_f (c := { c2 with program := q }) r (j := j) (s := alloc.vec.Vec.deref w)
        (by simp [hj, n1, inTurn_length, show k.val < f.val + 1 by omega]) (by simp [alloc.vec.Vec.deref, hw, hv]) as ⟨q', hq⟩
      exact ⟨_, rfl, hq⟩
    · rintro it it' q e h
      simpa [layout.gate_run_loop1.body, e] using h
  step with loop1 as ⟨p5, h5⟩
  exact ⟨by simp [GateRun.of, hs, hb1, columnsOf, ← g4, g6, m1, m3], h5, by rw [g8, g2]⟩

theorem gates_f {F N a} (run : Program.gateRuns F N (.of c) = some (a, b)) {f n : Usize} (ef : f.val = F) (en : n.val = N) (hf : F ≤ 12)
    (hn : N ≤ 64) : layout.gates c f n ⦃ r c' => r.val.map GateRun.of = a ∧ Builder.of c' = b ⦄ := by
  subst ef en
  have := big
  have hm := card_le c.preparers
  replace run := run_bind.1 run
  obtain ⟨_, _, r0, run⟩ := run
  cases run_get.1 r0
  replace run := run_bind.1 run
  obtain ⟨_, u1, r1, run⟩ := run
  have e0 : (Builder.of c).preparers = c.preparers := rfl
  rw [e0, run_ite] at run
  unfold layout.gates
  step with count_ones_spec as ⟨i, hi⟩
  step as ⟨m, hm'⟩
  have em : m.val = card c.preparers := by rw [hm', ← hi]; simp
  step with turn_f H r1 (s := 0#usize) rfl as ⟨c1, g1⟩
  have hp : c1.preparers = c.preparers := by
    obtain ⟨_, _, r, e⟩ := run_bind.1 r1
    obtain ⟨_, _, rfl⟩ := on_run r
    have := congrArg Builder.preparers (g1.trans (congrArg Prod.snd (run_modify.1 e)))
    exact this
  subst g1
  split
  · next h => rw [if_pos (by simp [h])] at run; cases run; simp
  · next h =>
    rw [if_neg (by scalar_tac)] at run
    unfold layout.gates_loop
    refine map_follows _ _ _ (fun x y t => x.2.val.map GateRun.of = y ∧ Builder.of x.1 = t ∧ x.1.preparers = c.preparers) _ _ _
      (by simp [em]) run ⟨rfl, rfl, hp⟩ ?_ ?_
    · rintro t it it' ⟨c2, out⟩ y s z u h e hy ⟨rfl, rfl, hp⟩ r
      simp only [layout.gates_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      simp only [List.length_range, List.length_map] at h hy
      simp only [List.getElem_range] at r
      dsimp only at hp
      have low : profile.LOW.val = 1536 := by simp [profile.LOW]
      have b1 : n.val * 1536 * (t.val + 1) ≤ 64 * 1536 * 32 := Nat.mul_le_mul (by omega) (by omega)
      have b2 : n.val * 1536 * t.val ≤ n.val * 1536 * (t.val + 1) := Nat.mul_le_mul_left _ (by omega)
      have b3 := Nat.div_le_div_right (c := m.val) b2
      step as ⟨j0, h0⟩
      step as ⟨j1, h1⟩
      rw [low] at h0
      have : j0.val * j1.val ≤ Usize.max := by rw [h0, h1]; omega
      step as ⟨j2, h2⟩
      step as ⟨j3, h3⟩
      step as ⟨j4, h4⟩
      rw [low] at h4
      have : j4.val * t.val ≤ Usize.max := by rw [h4]; omega
      step as ⟨j5, h5⟩
      step as ⟨j6, h6⟩
      have : j6.val ≤ j3.val := by rw [h6, h5, h4, h3, h2, h0, h1]; exact b3
      step as ⟨j7, h7⟩
      step with gate_run_f H r rfl rfl (n := j7) (by rw [h7, h6, h5, h4, h3, h2, h0, h1, em]) hf (by omega) (by rw [hp]; omega)
        as ⟨g, c3, g1, g2, g3⟩
      step as ⟨o, ho⟩
      simp_all
    · rintro it it' ⟨c2, out⟩ e ⟨h1, h2, -⟩
      simpa [layout.gates_loop.body, e] using ⟨h1, h2⟩

omit H in
theorem raise_f {M a} {out : alloc.vec.Vec Wire} (run : ((out.val.take (M - out.val.length)).mapM fun w => do
      on (Build.keep [(out.val[out.val.length - 1]!, w)] none (← get).preparers)) (.of c) = some (a, b))
    {most : Usize} (em : most.val = M) (h0 : 0 < out.val.length) (h1 : out.val.length ≤ M) (h2 : M ≤ 64) :
    layout.raise c out most ⦃ c' r => r.val = out.val ++ a ∧ Builder.of c' = b ⦄ := by
  subst em
  have := big
  unfold layout.raise
  step as ⟨i, hi⟩
  have : (if alloc.vec.Vec.len out < i then ok (alloc.vec.Vec.len out) else most - alloc.vec.Vec.len out) ⦃ r =>
      r.val = (out.val.take (most.val - out.val.length)).length ⦄ := by
    split
    · simp; scalar_tac
    · step as ⟨j, hj⟩; simp; scalar_tac
  step with this as ⟨j, hj⟩
  unfold layout.raise_loop
  refine map_follows _ _ _ (fun x y t => x.2.val = out.val ++ y ∧ Builder.of x.1 = t) _ _ _ hj run ⟨by simp, rfl⟩ ?_ ?_
  · rintro k it it' ⟨c1, v⟩ y t z u h e hy ⟨hv, rfl⟩ r
    simp only [layout.raise_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    dsimp only at hv
    simp only [List.length_take] at h
    replace r := run_bind.1 r
    obtain ⟨_, _, r0, r⟩ := r
    cases run_get.1 r0
    have hl : v.val.length = out.val.length + k.val := by simp [hv, hy]
    step as ⟨i1, hi1⟩
    have hi1 : i1.val = out.val.length - 1 := by simpa using hi1
    step as ⟨w, hw⟩
    step as ⟨w1, hw1⟩
    step as ⟨f, hf⟩
    have e1 : w = out.val[out.val.length - 1]! := by
      simp [hw, hv, hi1, List.getElem_append_left (show out.val.length - 1 < out.val.length by omega), show out.val.length - 1 < out.val.length by omega]
    have e2 : w1 = (out.val.take (most.val - out.val.length))[k.val] := by
      simp [hw1, hv, List.getElem_append_left (show k.val < out.val.length by omega)]
    rw [← e1, ← e2] at r
    subst hf
    step with keep_f (c := c1) (U := c1.preparers) r as ⟨w2, q, g1, g2⟩
    step as ⟨o, ho⟩
    simp_all
  · rintro it it' ⟨c1, v⟩ e h
    simpa [layout.raise_loop.body, e] using h

omit H in
theorem powers_f {B N R a} (run : Program.powers B N R (.of c) = some (a, b)) {bits n r : Usize} (eb : bits.val = B) (en : n.val = N)
    (er : r.val = R) (h1 : 2 ≤ B) (h6 : B ≤ 6) : layout.powers c bits n r ⦃ x c' => x.val = a ∧ Builder.of c' = b ⦄ := by
  subst eb en er
  have := big
  unfold Program.powers at run
  rw [run_ite] at run
  unfold layout.powers
  split
  · next h => rw [if_pos (by simp [h])] at run; cases run; simp
  · next h =>
    rw [if_neg (by scalar_tac)] at run
    replace run := run_bind.1 run
    obtain ⟨w, u, r0, run⟩ := run
    step with given_f r0 rfl rfl as ⟨w', q, g1, g2⟩
    step as ⟨y, hy⟩
    subst g2
    have p64 : 2 ^ bits.val ≤ 64 := Nat.pow_le_pow_right (by omega) h6
    have p2 : 2 ^ 2 ≤ 2 ^ bits.val := Nat.pow_le_pow_right (n := 2) (by omega) h1
    have sh : (1#usize <<< bits) ⦃ x => x.val = 2 ^ bits.val ⦄ := by
      have : bits.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
      step as ⟨x, hx⟩
      rw [hx]; simp only [Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by have := big; scalar_tac)
    unfold layout.powers_loop
    refine loop.spec_decr_nat (fun x => 2 ^ bits.val - x.2.val.length) (fun x => ∃ k ≤ bits.val,
      x.2.val.length = min (2 ^ k) (2 ^ bits.val - 1) ∧ ((List.range bits.val).drop k).foldlM (m := Makes) (fun out _ => do
        let more ← (out.take (2 ^ bits.val - 1 - out.length)).mapM fun w => do on (Build.keep [(out[out.length - 1]!, w)] none (← get).preparers)
        pure (out ++ more)) x.2.val (Builder.of x.1) = some (a, b))
      _ _ _ ?_ ⟨0, by omega, by simp [hy, alloc.slice.Slice.into_vec]; omega, by simpa [hy, alloc.slice.Slice.into_vec, g1] using run⟩
    rintro ⟨c1, out⟩ ⟨k, hk, hl, rest⟩
    dsimp only at hl rest
    have pk : 0 < 2 ^ k := by positivity
    have : out.val.length ≤ 64 := by omega
    unfold layout.powers_loop.body
    dsimp only
    step as ⟨i1, hi1⟩
    step with sh as ⟨i2, hi2⟩
    by_cases hkb : k = bits.val
    · subst hkb
      rw [if_neg (by scalar_tac)]
      simp only [List.drop_of_length_le (show (List.range bits.val).length ≤ bits.val by simp), List.foldlM_nil] at rest
      cases rest
      simp
    · have : 2 ^ (k + 1) ≤ 2 ^ bits.val := Nat.pow_le_pow_right (by omega) (by omega)
      rw [List.drop_eq_getElem_cons (by simp; omega)] at rest
      obtain ⟨z, u', r1, rest⟩ := run_foldlM_cons.1 rest
      obtain ⟨more, u'', r2, r3⟩ := run_bind.1 r1
      cases r3
      have hm := mapM_length r2
      simp only [List.length_take] at hm
      by_cases hc : out.val.length + 1 < 2 ^ bits.val
      · rw [if_pos (by scalar_tac)]
        step with sh as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step with raise_f r2 (most := i4) (by omega) (by omega) (by omega) (by omega) as ⟨c2, o, g3, g4⟩
        exact ⟨⟨k + 1, by omega, by simp [g3, hm, pow_succ]; omega, by rw [g3, g4]; exact rest⟩, by simp [g3, hm]; omega⟩
      · rw [pow_succ] at this; omega

theorem all_powers_f {C R a} (run : Program.allPowers C R (.of c) = some (a, b)) {counts : Slice (Array Usize 3#usize)} {r : Usize}
    (ec : counts.val.map (nats ·.val) = C) (er : r.val = R) :
    layout.all_powers c counts r ⦃ x c' => x.val.map (columnsOf ·.val) = a ∧ Builder.of c' = b ⦄ := by
  subst ec er
  unfold layout.all_powers layout.all_powers_loop
  refine map_follows _ _ _ (fun x y t => x.2.val.map (columnsOf ·.val) = y ∧ Builder.of x.1 = t) _ _ _ (by simp) run ⟨rfl, rfl⟩ ?_ ?_
  · rintro k it it' ⟨c1, out⟩ y t z u h e hy ⟨rfl, rfl⟩ r
    simp only [layout.all_powers_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    simp only [List.length_zipIdx, List.length_map] at h hy
    simp only [List.getElem_zipIdx, List.getElem_map, zero_add] at r
    replace r := run_bind.1 r
    obtain ⟨_, u0, r0, r⟩ := r
    obtain ⟨a4, u4, r4, _, _, s4, e4⟩ := run_mapM_cons.1 r
    obtain ⟨a5, u5, r5, _, _, s5, e5⟩ := run_mapM_cons.1 s4
    obtain ⟨a6, u6, r6, _, _, s6, e6⟩ := run_mapM_cons.1 s5
    cases s6; cases e6; cases e5; cases e4
    have := counts.property
    have h3 := counts.val[k.val].property
    step with turn_f H r0 rfl as ⟨c2, g2⟩
    subst g2
    step as ⟨x, hx⟩
    step as ⟨i, hi⟩
    step with powers_f r4 (bits := 4#usize) rfl (n := i) (by simp [hi, hx, nats, h3]) rfl (by omega) (by omega) as ⟨v4, c4, g4, g4'⟩
    subst g4'
    step as ⟨x, hx⟩
    step as ⟨i, hi⟩
    step with powers_f r5 (bits := 5#usize) rfl (n := i) (by simp [hi, hx, nats, h3]) rfl (by omega) (by omega) as ⟨v5, c5, g5, g5'⟩
    subst g5'
    step as ⟨x, hx⟩
    step as ⟨i, hi⟩
    step with powers_f r6 (bits := 6#usize) rfl (n := i) (by simp [hi, hx, nats, h3]) rfl (by omega) (by omega) as ⟨v6, c6, g6, g6'⟩
    step as ⟨o, ho⟩
    simp_all [columnsOf, Array.make]
  · rintro it it' ⟨c1, v⟩ e h
    simpa [layout.all_powers_loop.body, e] using h
end Refine.Yedoma.Proof.Laying
