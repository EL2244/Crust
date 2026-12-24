import Refine.SeedEngineFirm.Proof.Party.Tail
import Refine.SeedEngineFirm.Proof.Message
/-! # Firm parties: the claim on send -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {r : run.Run} {x : Member} {k : keys.Keys}

theorem vectors_keeps {w a} (g : x.vectors w = .ok a) : a.2 = { x with mem := a.2.mem, lists := a.2.lists } := by
  simp only [Member.vectors] at g
  have g := (need_bind.1 g).2
  split at g <;> rw [← halts_pure.1 g]
theorem ready_keeps {y : Member} (g : x.prepare = .ok (.ok (), y)) : y.plan = x.plan ∧ y.done = x.done ∧ y.stage = .Prepared ∧ y.views = x.views ∧
    y.me = x.me ∧ y.phase = x.phase ∧ (x.On k → y.On k) := by
  simp only [Member.prepare] at g
  obtain ⟨⟨e, z⟩, g1, g⟩ := halts_bind.1 g
  split at g
  · rename_i c; exact absurd (Prod.mk.inj (halts_pure.1 g)).1 c
  rename_i c
  obtain rfl : e = .ok () := not_not.1 c
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := prepare_keeps g1
  obtain ⟨u, g2, g⟩ := halts_bind.1 g
  obtain ⟨m, -, g⟩ := halts_bind.1 g
  obtain ⟨-, rfl⟩ := Prod.mk.inj (halts_pure.1 g)
  have fold {α : Type} (f : Member → α → Halts Member) (h : ∀ a i b, f a i = .ok b → b = { a with works := b.works }) (l : List α) :
      ∀ a b, l.foldlM f a = .ok b → b = { a with works := b.works } := by
    induction l with
    | nil => intro a b e; rw [← halts_pure.1 e]
    | cons i l ih =>
      intro a b e
      rw [List.foldlM_cons] at e
      obtain ⟨c, e1, e⟩ := halts_bind.1 e
      rw [ih c b e, h a i c e1]
  have k := fold _ (fun a c b => fold _ (fun _ _ _ => weigh_keeps) _ a b) _ _ _ g2
  rw [k]
  exact ⟨a1, a2, a5, rfl, a3, rfl, fun o => ⟨o.1.trans a3.symm, o.2.1.trans a4.symm, a1 ▸ o.2.2.1, o.2.2.2.trans a6.symm⟩⟩

theorem round_spec (O : Others) (B : Below) (W : Words64) {X : Ext} {aes} (A : Aes X aes) (L : Aligns X) (F : FirmOk x.plan) (R : Acts r x)
    (E : Either k) (fit : x.On k) (ph : x.phase ≠ .Joining) {a} (g : x.round aes k = .ok a) :
    run.firm.Run.round_firm r k ⦃ o r' => Ends Same o r' a ⦄ := by
  have um := umax W
  have d := R.view.2.2.1
  have dr : x.done < 256 := lt_of_le_of_lt R.bounds.2.1 F.kind.2.2.2.2.2
  simp only [Member.round] at g
  unfold run.firm.Run.round_firm
  step as ⟨n, hn⟩
  have hn : n.val = x.done + 1 := by rw [hn, d]
  have ready : run.firm.Run.ready_firm r = if rounds x.plan < x.done + 1 then ok (.Err .Order, r) else
      if decide (x.stage ≠ .Prepared) then run.Run.prepare r else ok (.Ok (), r) := by
    obtain ⟨n', e1, h1⟩ := spec_imp_exists (Usize.add_spec (x := r.done) (y := 1#usize) (by simp; omega))
    obtain ⟨t, e2, h2⟩ := spec_imp_exists (rounds_spec r.plan)
    simp only [run.firm.Run.ready_firm, e1, e2, bind_tc_ok, stageNe_eq, R.view.2.1, nums, h1, h2, d]
    rw [R.fixed.1]
  rw [ready]
  by_cases c : rounds x.plan < x.done + 1
  · rw [if_pos c, halts_pure] at g
    subst g
    simp only [if_pos c, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair, Take.passed_on, spec_ok]
    exact ⟨rfl, R.remains⟩
  have lt : x.done < rounds x.plan := by omega
  rw [if_neg c, ite_bind] at g
  obtain ⟨⟨e1, y⟩, g1, g⟩ := halts_bind.1 g
  rw [if_neg c]
  refine spec_bind (Pₘ := fun u => Ends Done u.1 u.2 (e1, y) ∧ (e1 = .ok () → y.plan = x.plan ∧ y.done = x.done ∧ y.stage = .Prepared ∧
    y.views = x.views ∧ y.me = x.me ∧ y.phase = x.phase ∧ y.On k)) ?_ ?_
  · by_cases s : x.stage = .Prepared
    · rw [if_pos s, halts_pure] at g1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj g1
      simpa [s] using ⟨⟨trivial, R⟩, fit⟩
    · rw [if_neg s] at g1
      rw [if_pos (by simpa using s)]
      exact spec_mono (prepare_spec O B W F R g1) fun _ h => ⟨h, fun c => by
        subst c; obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ready_keeps (k := k) g1; exact ⟨a1, a2, a3, a4, a5, a6, a7 fit⟩⟩
  rintro ⟨o, r1⟩ ⟨E1, k1⟩
  cases o <;> cases e1 <;> simp only [Ends] at E1
  swap
  · obtain rfl := halts_pure.1 g
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair, Take.passed_on, spec_ok]
    exact E1
  obtain ⟨p1, d1, s1, v1, m1, h1, f1⟩ := k1 rfl
  have R1 := E1.2
  have F1 : FirmOk y.plan := p1 ▸ F
  have ew : x.words aes k (x.done + 1) = y.words aes k n.val := by simp only [Member.words, p1, v1, m1, hn]
  rw [ew] at g
  obtain ⟨⟨e2, z⟩, g2, g⟩ := halts_bind.1 g
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair]
  step with words_spec B W A F1 R1 E f1 n (by rw [p1]; omega) (by omega) (worded_pos W F1 (by rw [p1]; omega)) as ⟨w, H⟩
  step with places_firm_spec W B F1 R1 n (by omega) (by rw [p1]; omega) w.deref (fun i hi => by
    rw [d1, ← hn] at hi ⊢
    rw [deref_val]
    have li : i < w.val.length := by rw [H.1, asks, List.length_append]; omega
    exact ⟨li, by simpa [getElem!_pos w.val i li] using H.2.2.1 i hi⟩) g2 as ⟨o, r2, E2, own⟩
  have k2 := vectors_keeps g2
  cases o <;> cases e2 <;> simp only [Ends] at E2
  swap
  · obtain rfl := halts_pure.1 g
    simp only [bind_tc_ok, Take.passed_on, spec_ok]
    exact E2
  rename_i out b
  obtain ⟨ol, lo⟩ := own b rfl
  obtain ⟨⟨e3, u⟩, g3, g⟩ := halts_bind.1 g
  have same : bytes out.val = b := E2.1
  simp only at k2
  have p2 : z.plan = y.plan := by rw [k2]
  simp only [bind_tc_ok]
  rw [← hn] at g3
  step with put_tail_spec O B W A L (p2 ▸ F1) E2.2 E (by rw [k2]; exact f1) n w.deref (by rw [p2, deref_val]; exact H) out
    (by rwa [← same, bytes_length] at lo) g3 as ⟨o, r3, msg, E3, k3⟩
  cases o <;> cases e3 <;> simp only [Ends] at E3
  swap
  · obtain rfl := halts_pure.1 g
    simp only [bind_tc_ok, Take.passed_on, spec_ok]
    exact E3
  rename_i rest
  obtain rfl := halts_pure.1 g
  obtain ⟨hm, R3⟩ := E3
  rw [same] at hm
  obtain ⟨⟨s, es, S⟩, dd⟩ := R3.firm
  replace k3 : u = { z with mem := u.mem, works := u.works, tally := u.tally } := k3
  have st : u.stage = .Prepared := by rw [k3, k2]; exact s1
  have du : u.done = x.done := by rw [k3, k2]; exact d1
  have pu : u.plan = x.plan := by rw [k3, p2, p1]
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := R3.logs
  have ls : s.sent.val.length = u.sent.length := by rw [← S.logs.2.1, List.length_map]
  have := l6 (.inr st)
  simp only [bind_tc_ok]
  step
  simp only [run.firm.Run.state_mut, es, bind_tc_ok, Std.uncurry_apply_pair, vec_clone]
  step as ⟨v, hv⟩
  have R4 : Acts { r3 with stage := .Sent, firm := some { s with sent := v } } { u with stage := .Sent, sent := u.sent ++ [b ++ rest] } :=
    ⟨R3.fixed, ⟨R3.view.1, rfl, R3.view.2.2⟩, R3.store, R3.link, R3.waiting, R3.tables, R3.panels,
      ⟨R3.bounds.1, R3.bounds.2.1, fun _ => ⟨by rw [du, pu]; exact lt, by rw [k3]; exact ol⟩⟩, R3.unused, R3.names, R3.seals,
      ⟨⟨_, rfl, S.fixed, ⟨S.logs.1, by simp [hv, S.logs.2.1, hm], S.logs.2.2⟩, S.tally, S.works⟩, dd⟩, R3.crew,
      ⟨l1, l2, l3, by simp, by simp; omega, nofun, l7⟩, fun j => absurd j (by rw [k3, k2]; exact h1 ▸ ph)⟩
  have q3 : r3.plan = x.plan := R3.fixed.1.trans pu
  simp only [q3]
  step with ((B.reads x.plan).2.2.2.2.2 n).2.2.2.1 as ⟨o, ho⟩
  rw [← hn, ← ho, ← q3]
  simp only [core.option.Option.is_some, Option.isSome_map]
  split <;> rename_i c1
  swap
  · rw [if_neg fun c => c1 c.1]; exact (spec_ok _).2 ⟨hm, R4⟩
  step with (B.reads r3.plan).2.1 as ⟨au, ha⟩
  split <;> rename_i c2
  · rw [if_pos ⟨c1, ha.1 c2⟩]
    step with close_spec R4 as ⟨r5, R5⟩
    exact ⟨hm, R5⟩
  · rw [if_neg fun c => c2 (ha.2 c.2)]; exact (spec_ok _).2 ⟨hm, R4⟩

theorem sendsFirm (O : Others) (B : Below) : SendsFirm := by
  intro W X aes A L k r x a E F R g
  obtain ⟨⟨s, es, S⟩, dd⟩ := R.firm
  have um := umax W
  simp only [run.Run.send, es, core.option.Option.is_some, Option.isSome_some, if_true, run.firm.Run.send_firm, phase_eq R, bind_tc_ok,
    phaseEq_eq, phaseNe_eq, stageEq_eq, R.view.2.1]
  step with fits_spec W R.remains k as ⟨b, hb⟩
  unfold Member.send at g
  have no (g : (pure (.error .Order, x) : Halts (Member.Move Bytes)) = .ok a) : (ok (.Err .Order, r) :
      Result (core.result.Result (alloc.vec.Vec U8) Abort × run.Run)) ⦃ o r' => Matches Same o a.1 ∧ Acts r' a.2 ⦄ := by
    obtain rfl := halts_pure.1 g
    exact (spec_ok _).2 ⟨rfl, R⟩
  split <;> rename_i c
  swap
  · rw [if_pos (hb.not.1 c)] at g; exact no g
  rw [if_neg (not_not.2 (hb.1 c))] at g
  have live (n : x.now ≠ .Stopped) : x.now = x.phase := by
    unfold Member.now at n ⊢; split <;> simp_all
  by_cases lk : x.now = .Locked ∧ x.stage = .Ready
  · rw [if_pos lk, halts_pure] at g
    subst g
    have jv := (B.commits W).1
    simp only [lk.1, lk.2, decide_true, if_true, run.firm.Run.state, es, bind_tc_ok]
    step as ⟨i, hi⟩
    step with secret_spec R es i as ⟨u, hu⟩
    step as ⟨v, hv⟩
    simp only [lift, bind_tc_ok]
    step as ⟨w, hw⟩
    obtain ⟨l1, l2, l3, l4, l5, -, l7⟩ := R.logs
    exact ⟨by show bytes w.val = _; rw [hw, to_slice_val, hv, hu, hi, jv]; rfl, R.fixed, ⟨R.view.1, rfl, R.view.2.2⟩, R.store, R.link, R.waiting,
      R.tables, R.panels, ⟨R.bounds.1, R.bounds.2.1, nofun⟩, R.unused, R.names, R.seals,
      ⟨⟨s, rfl, S.fixed, S.logs, S.tally, S.works⟩, dd⟩, R.crew, ⟨l1, l2, l3, l4, l5, nofun, l7⟩, R.joining⟩
  rw [if_neg lk] at g
  by_cases j : x.now = .Joining
  · rw [if_pos j, halts_pure] at g
    subst g
    simp only [j, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, decide_true, if_true]
    step with reveal_spec R as ⟨o, r1, E1⟩
    have k1 := reveal_keeps (x := x)
    generalize x.reveal = c at *
    obtain ⟨e, y⟩ := c
    rcases o with out | _ <;> cases e <;> simp only [Ends] at E1
    swap
    · simp only [bind_tc_ok]; exact ends_spec (a := (.error _, y)) E1
    obtain ⟨same, R1⟩ := E1
    obtain ⟨⟨u, eu, U⟩, d1⟩ := R1.firm
    obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := R1.logs
    have : 0 < u.sent.val.length := by rw [← U.logs.2.1, List.length_map] at l4; exact l4
    simp only [vec_clone, state_mut_eq eu, bind_tc_ok, Std.uncurry_apply_pair, bind_assoc_eq]
    obtain ⟨⟨_, back⟩, e5, -, eb⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec u.sent 0#usize this)
    simp only [alloc.vec.Vec.index_mut_slice_index, e5, bind_tc_ok, Std.uncurry_apply_pair]
    refine ends_spec (r := { r1 with firm := some { u with sent := back out } }) (o := .Ok out)
      (a := (.ok _, { y with sent := y.sent.set 0 _ })) ⟨same, R1.fixed, R1.view, R1.store, R1.link, R1.waiting, R1.tables, R1.panels, R1.bounds, R1.unused,
      R1.names, R1.seals, ⟨⟨_, rfl, U.fixed, ⟨U.logs.1, ?_, U.logs.2.2⟩, U.tally, U.works⟩, d1⟩, R1.crew,
      ⟨l1, l2, l3, by simpa using l4, by simpa using l5, by simpa using l6, l7⟩, by simpa using R1.joining⟩
    simp [eb, ← U.logs.2.1, List.map_set, show bytes out.val = _ from same]
  rw [if_neg j] at g
  by_cases w : x.now = .Working
  · rw [if_pos w] at g
    obtain ⟨b, g', rfl⟩ := halts_map.1 g
    simp only [w, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, ne_eq, not_true_eq_false]
    step with round_spec O B W A L F R E (hb.1 c) (by rw [← live (by simp [w]), w]; nofun) g' as ⟨o, r1, E1⟩
    exact ends_spec E1
  · rw [if_neg w] at g
    by_cases l : x.now = .Locked
    · simpa [l, show x.stage ≠ .Ready from fun c => lk ⟨l, c⟩] using no g
    · simpa [l, j, w] using no g

end Refine.SeedEngineFirm.Proof
