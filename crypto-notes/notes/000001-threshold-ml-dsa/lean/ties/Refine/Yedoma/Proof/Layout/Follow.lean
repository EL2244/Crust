import Refine.Yedoma.Proof.Layout.FollowSteps
import Refine.Yedoma.Proof.Builder.Tracks
import Refine.Yedoma.Proof.Pieces.Follow
import Refine.Yedoma.Proof.Lines.Follow
import Refine.Yedoma.Proof.Sorting.Follow
/-! # The code follows Algorithm 5 -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Proof.Laying
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open _root_.seed_engine.program (Wire Public Place Picks Family Ring Tie)
open Builder (on Makes)
open Deal (IsDealing Dealing pairs)
open Refine.Yedoma.Pure
variable [X : Engine] {c : gates.Builder} {b : Builder} {p : profile.Profile} {o : items.Order} {d : deal.Dealing} {D : Dealing}

variable (H : Deps)
include H
omit H in
theorem guard_preparers {q G b'} (h : Builder.guard q G b = some ((), b')) : b'.preparers = b.preparers := by
  unfold Builder.guard at h
  split at h
  · obtain ⟨_, _, e, h⟩ := run_bind.1 h
    obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
    cases e; cases h; rfl
  · cases h; rfl
theorem new_f (t U) (carried : Slice items.New) (rules) (ho : (Order.of o).Formed) :
    Tells (layout.Layout.new p t U o carried rules) (Layout.new (.of p) t U (.of o) (carried.val.map .of))
      (Refine.SeedEngine.Matches fun a b => IsLayout a.1 b.1 ∧ a.2 = b.2) := by
  intro out run
  have h64 := H.h64
  have := big
  have := late_le h64
  have small : (Order.of o).Small := by have := ho.counts; simp only [Order.Small, lanes]; omega
  unfold Layout.new at run
  unfold layout.Layout.new
  step as ⟨b0, h0⟩
  split
  case isFalse n => rw [if_neg fun h => n (h0.2 h.1)] at run; cases run; simp [Refine.SeedEngine.Matches]
  have hp := h0.1 ‹_›
  step as ⟨b1, h1⟩
  split
  case isFalse n => rw [if_neg fun h => n (h1.2 h.2.1)] at run; cases run; simp [Refine.SeedEngine.Matches]
  have hf := h1.1 ‹_›
  step with count_ones_spec as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have e1 : i1.val = card U := by rw [hi1, ← hi]; simp
  split
  case isTrue n =>
    rw [if_neg fun h => by have : card U = p.m.val := h.2.2.1; scalar_tac] at run; cases run; simp [Refine.SeedEngine.Matches]
  have hm : card U = (Profile.of p).m := by show _ = p.m.val; scalar_tac
  step with ((H.orders h64).2.2 o small).2.2.2.2.2.1 p carried hp as ⟨r, hr⟩
  by_cases fits : (Order.of o).Fits (.of p) (carried.val.map .of)
  swap
  · rw [if_neg fun h => fits h.2.2.2] at run; cases run
    simp [hr, Refine.SeedEngine.orOrder, fits, core.result.Result.Insts.CoreOpsTry.branch, Refine.SeedEngine.Matches,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  rw [if_pos ⟨hp, hf, hm, fits⟩] at run
  obtain ⟨b2, r0, run⟩ := Option.bind_eq_some_iff.1 run
  obtain ⟨⟨L, b3⟩, run, last⟩ := Option.bind_eq_some_iff.1 run
  replace run := run_bind.1 run
  obtain ⟨_, _, q0, run⟩ := run
  cases run_get.1 q0
  replace run := run_bind.1 run
  obtain ⟨⟨all, D1⟩, u1, r1, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨D2, u2, r2, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨gs, u3, r3, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨⟨all1, x⟩, u4, r4, run⟩ := run
  have sz := hp.sizes
  have f12 : p.f.val ≤ 12 := sz.2.1
  have : 0 < card U := by omega
  simp only [hr, Refine.SeedEngine.orOrder, fits, if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨i2, hi2⟩
  step as ⟨narrow, hn⟩
  step with code_f H hp as ⟨code, hc⟩
  step with turns_spec carried small fits as ⟨turns, ht⟩
  rw [show (if o.online = 0#u32 then ok U else ok o.online : Result U32) = ok (guardsOf o.online U) by unfold guardsOf; split <;> rfl,
    bind_tc_ok, hn, hi2, guarded_eq, bind_tc_ok]
  obtain ⟨b1, r00, r0⟩ := Option.bind_eq_some_iff.1 r0
  obtain ⟨⟨⟨⟩, _⟩, r01, rfl⟩ := Option.map_eq_some_iff.1 r0
  step with (H.builder h64).2.1 t ((Profile.of p).parties U (guardsOf o.online U)) (by have : t.f.val = p.f.val := hf.2.2.1; omega) b1 r00 as ⟨c0, hb⟩
  have hU : b1.preparers = U := by
    obtain ⟨_, _, r0⟩ := Option.bind_eq_some_iff.1 r00
    obtain ⟨_, _, r0⟩ := Option.bind_eq_some_iff.1 r0
    cases r0; rfl
  rw [guard_preparers r01, hU] at r1
  subst hb
  step with (H.lanes h64).2.2.2.2.1 code _ U hc hp.known as ⟨d, hd⟩
  step with ((H.builder h64).2.2 c0).1 p (guardsOf o.online U) _ r01 as ⟨c, hb⟩
  subst hb
  step with all_sources_f H hd hp ho r1 ((congrArg nats (dv turns)).trans ht) (by simp [Yedoma.turns]) as ⟨v, c1, d1, g1, g2, g3, g4, g5⟩
  subst g1 g2
  step with (H.deal h64 d1 D1 g3 c1).2.1 false 1#usize _ _ r2 as ⟨d2, c2, g6, g7⟩
  subst g7
  step with gates_f H r3 (f := p.f) (n := o.gates) rfl rfl f12 ho.counts.2.2.2.1 as ⟨gv, c3, g8, g9⟩
  subst g9
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  step with all_drawn_f H g6 hc hp.known (all := v.slice) r4 (show v.val.length ≤ 11 by simpa [slotsOf] using g4) g5 as ⟨xd, c4, s2, k1, k2, k3, k4, k5, k6, k7, k8⟩
  subst k1 k2 k3
  dsimp only at run
  rw [run_ite] at run
  split
  case isFalse n => rw [if_neg (show ¬ (drawnOf xd).steady = true from n)] at run; cases run; cases last; simp [Refine.SeedEngine.Matches]
  rw [if_pos (show (drawnOf xd).steady = true from ‹_›)] at run
  replace run := run_bind.1 run
  obtain ⟨all2, u5, r5, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨D3, u6, r6, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨⟨all3, counts⟩, u7, r7, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨pw, u8, r8, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨_, _, q1, run⟩ := run
  cases run_get.1 q1
  cases run
  step as ⟨b2, hb2⟩
  have mid : (if b2 = true then ok ((⟨s2⟩ : alloc.vec.Vec _), xd.nonces) else ok (⟨s2⟩, 0#usize)) ⦃ a n =>
      a = ⟨s2⟩ ∧ n.val = if NamesNew (.of o) then (drawnOf xd).nonces else 0 ⦄ := by
    split
    · next t => rw [if_pos (hb2.1 t)]; exact spec_of_eq rfl ⟨rfl, rfl⟩
    · next t => rw [if_neg (mt hb2.2 t)]; exact spec_of_eq rfl ⟨rfl, rfl⟩
  step with mid as ⟨a1, after, e2, ha⟩
  subst e2
  have k6 : xd.digits.val < late := k6
  have : after.val < late := by rw [ha]; split; exacts [k7, by simp [late]]
  have : late + 2 ≤ Usize.max := by have := h64; unfold Refine.SeedEngine.Words64 at this; simp [late]; scalar_tac
  step as ⟨i3, hi3⟩
  step with differences_f H hp ho (all := s2) r5 ha k5 as ⟨c5, s4, m1, m2, m3, m4⟩
  subst m1 m2
  step as ⟨i4, hi4⟩
  step as ⟨b4, hb4⟩
  have e5 : (UScalar.cast_fromBool .Usize (decide (¬ b4 = true))).val = if 0 < (Profile.of p).leaders then 0 else 1 := by
    simp only [← hb4]; cases b4 <;> simp
  have : (UScalar.cast_fromBool .Usize (decide (¬ b4 = true))).val ≤ 1 := by rw [e5]; split <;> omega
  step as ⟨i6, hi6⟩
  step with (H.deal h64 d2 D2 g6 c5).2.1 true i6 _ _ (by rw [hi6, hi4, e5, ha]; exact r6) as ⟨d3, c6, m5, m6⟩
  subst m6
  have lack : rule.LACKING ⦃ _ => True ⦄ := by unfold rule.LACKING; step*
  step with lack as ⟨i7⟩
  rw [show (0#u64 &&& i7 != 0#u64) = false by simp]
  step with all_slots_f H m5 hp ho r7 (by simp [slotsOf] at m3 k4; omega) m4 k8 as ⟨cn, c7, s6, m7, m8, m9⟩
  subst m8
  step as ⟨i9, hi9⟩
  step with all_powers_f H r8 (counts := cn.deref) (r := i9) (by rw [dv]; exact m7) (by simp [hi9, hi3, drawnOf]) as ⟨pv, c8, m10, m11⟩
  subst m11
  have cl {α : Type} (I : core.clone.Clone α) (h : ∀ x, I.clone x = ok x) (v : alloc.vec.Vec α) : alloc.vec.CloneVec.clone I v = ok v := by
    obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := I.clone) (s := v.slice) fun x _ => h x)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  have clone : items.Order.Insts.CoreCloneClone.clone o = ok o := by
    unfold items.Order.Insts.CoreCloneClone.clone
    rw [cl _ (fun _ => rfl), cl _ (fun _ => rfl), cl _ fun x => by
      obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec items.Named.Insts.CoreCloneClone x fun _ _ => rfl)
      exact e]
    simp [lift]
  obtain ⟨_, fin, rfl⟩ := Option.map_eq_some_iff.1 last
  obtain ⟨res, fin', rfl⟩ := Option.map_eq_some_iff.1 fin
  have fin : yedoma.seed_engine.program.Program.finish c8.program = ok res := returns_eq_some.1 fin'
  simp only [clone, fin, bind_tc_ok]
  cases res with
  | Err e => simp [outcome, Except.map, Refine.SeedEngine.Matches,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok P =>
    simp only [bind_tc_ok]
    refine spec_of_eq rfl ⟨⟨m5, ?_⟩, rfl⟩
    simp [← m9, ← m10, ← g8, Builder.of, nats, ha, hi3, drawnOf, Array.make]
end Refine.Yedoma.Proof.Laying

theorem Refine.Yedoma.Proof.layoutFollows_of (deal : Deal.DealBuilds) (lanes : Deal.OnLanes) (orders : OnOrders) : LayoutFollows :=
  fun h _ _ t U _ carried rules ho =>
    Laying.new_f ⟨h, builderFollows, deal, lanes, piecesFollow, linesFollow, sortFollows, orders⟩ t U carried rules ho
