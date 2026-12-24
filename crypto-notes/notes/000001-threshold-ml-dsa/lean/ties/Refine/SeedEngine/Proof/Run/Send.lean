import Refine.SeedEngine.Proof.Run.Prepare
import Refine.SeedEngine.Proof.Run.Round
import Refine.SeedEngine.Proof.Run.Verdict
import Refine.SeedEngine.Proof.Run.Finish
/-! # A run: settle and send -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof
variable {r : run.Run} {x : Party}

theorem finishes_holds : Finishes := fun W r x h R => by
  refine ⟨?_, stop_spec R.remains, finish_spec W h.plain R⟩
  unfold run.Run.settle Party.settle
  step with runForm_spec W h.plain R as ⟨o, r1, E⟩
  exact ends_spec E

theorem prepared_spec (O : Others) (W : Words64) (h : RunOk x.plan) (R : Runs r x) (k : keys.Keys) {a : Move Unit}
    (e : (if ¬ x.On k then pure (.error .Order, x) else if x.stage = .Prepared then pure (.ok (), x) else x.prepare) = .ok a) :
    run.Run.prepared r k ⦃ o r' => Ends (fun _ _ => True) o r' a ⦄ := by
  unfold run.Run.prepared
  step with runFits_spec W R k as ⟨b, hb⟩
  split <;> rename_i c
  swap
  · rw [if_pos (hb.not.1 c), halts_pure] at e
    subst e
    exact (spec_ok _).2 ⟨rfl, R.remains⟩
  rw [if_neg (not_not.2 (hb.1 c))] at e
  rw [if_neg (by simp [R.fixed.1, h.batch]), stageNe_eq, bind_tc_ok]
  split <;> rename_i d
  · exact prepare_spec O W h R (by rwa [if_neg (by simpa [R.view.2.1] using d)] at e)
  · rw [if_pos (by simpa [R.view.2.1] using d), halts_pure] at e
    subst e
    exact (spec_ok _).2 ⟨trivial, R⟩

theorem drop_spec {P s m} (S : Stands P s m) (d : Usize) (v : alloc.vec.Vec (alloc.vec.Vec Usize)) (hd : d.val < v.val.length)
    (n : Usize) (hn : n.val = (v.val[d.val]).val.length) (l : List ℕ) (hl : nats (v.val[d.val]).val = l) (lt : ∀ w ∈ l, w < P.nodes.val.length) :
    run.Run.message_loop ⟨0#usize, n⟩ d s v ⦃ s' => Stands P s' { m with points := fun w => if w ∈ l then .none else m.points w } ⦄ := by
  unfold run.Run.message_loop
  refine index_loop _ (fun i s' => Stands P s' { m with points := fun w => if w ∈ l.take i then .none else m.points w }) _ _ _ _ (by simp)
    (by simpa using S) ?_ ?_
  · intro i it it' s' hi e I
    have ll : l.length = n.val := by rw [← hl, nats_length, hn]
    simp only [run.Run.message_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    subst hu
    step as ⟨w, hw⟩
    have ew : l[i.val] = w.val := by simp [← hl, hw, nats]
    have := lt _ (ew ▸ List.getElem_mem _)
    have lp := I.points.1
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, ?_⟩
    have := I.set_point (w := w.val) (d := .None) (v := .none) (isVec_none.2 rfl) (a := s'.points.set w .None) (by simp)
    rw [hback]
    convert this using 2
    funext j
    rw [List.take_add_one, List.getElem?_eq_getElem (ll ▸ hi), ew]
    by_cases c : j = w.val <;> simp [c]
  · intro it it' s' e I
    simp only [run.Run.message_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by rw [← hl, nats_length, hn])] at I
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem round_keeps {k e z} (g : x.round k = .ok (e, z)) : z.plan = x.plan ∧ z.done = x.done := by
  simp only [Party.round, need_bind] at g
  obtain ⟨-, g⟩ := g
  split at g
  · cases halts_pure.1 g; exact ⟨rfl, rfl⟩
  obtain ⟨_, -, g⟩ := draws_bind.1 g
  split at g
  · cases halts_pure.1 g; exact ⟨rfl, rfl⟩
  · cases g
theorem next_keeps {aes k e z} (g : (if x.done = rounds x.plan then x.verdict aes k else x.sealedRound k) = .ok (e, z)) :
    z.plan = x.plan ∧ z.done = x.done := by
  split at g
  · simp only [Party.verdict, need_bind, draws_bind, halts_pure] at g
    obtain ⟨-, _, -, _, -, g⟩ := g
    obtain ⟨-, rfl⟩ := Prod.mk.inj g
    split <;> exact ⟨rfl, rfl⟩
  · obtain ⟨⟨u, y⟩, g', e⟩ := halts_map.1 g
    cases u <;> cases e
    · exact round_keeps g'
    · rw [seal_frame]; exact round_keeps (z := y) g'

theorem next_spec (O : Others) (W : Words64) {X : seed_engine.Ext} {aes : Cipher} (A : Aes X aes) (L : Aligns X) (h : RunOk x.plan)
    (R : Runs r x) {k : keys.Keys} (F : Paired k) (fit : x.On k) (hs : x.stage = .Prepared) {a : Move Bytes}
    (e : (if x.done = rounds x.plan then x.verdict aes k else x.sealedRound k) = .ok a) :
    run.Run.next r k ⦃ o r' => Ends Same o r' (a.1, { a.2 with stage := if x.done = rounds x.plan then .Verdict else .Sent }) ⦄ := by
  unfold run.Run.next
  step as ⟨n, hn⟩
  have ec : r.done = n ↔ x.done = rounds x.plan := by rw [← R.view.2.2.1, ← R.fixed.1, ← hn]; simp [nums]
  split <;> rename_i c
  · rw [if_pos (ec.1 c)] at e ⊢
    step with verdict_message O W A L h R F fit hs e as ⟨o, r1, E⟩
    exact E
  · rw [if_neg (ec.not.1 c)] at e ⊢
    step with round_message O W h R F fit (lt_of_le_of_ne R.bounds.2.1 (ec.not.1 c)) e as ⟨o, r1, E⟩
    obtain ⟨e1, z⟩ := a
    cases o <;> cases e1 <;> simp only [Ends] at E <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on] <;> refine (spec_ok _).2 ⟨E.1, ?_⟩
    · exact E.2
    · have G := E.2
      exact ⟨G.fixed, G.view, G.publics, G.coins, G.waiting, G.tables, G.panels, G.bounds, G.unused, G.seals⟩

theorem sendsMessages_of (O : Others) : SendsMessages := by
  intro W X aes A L r x k e x' h R F g
  obtain ⟨a, g, ea⟩ := halts_map.1 g
  have key : run.Run.message r k ⦃ o r' => Ends Same o r' a ⦄ := by
    simp only [Party.message, ite_bind] at g
    have g : ∃ a1, (if ¬ x.On k then pure (.error .Order, x) else if x.stage = .Prepared then pure (.ok (), x) else x.prepare) = .ok a1 ∧
        match a1.1 with
        | .error e => a = (.error e, a1.2)
        | .ok _ => x.On k ∧ ∃ b, (if x.done = rounds x.plan then a1.2.verdict aes k else a1.2.sealedRound k) = .ok b ∧
          a = (b.1, { b.2 with stage := if x.done = rounds x.plan then .Verdict else .Sent
                               mem.points := fun w => if w ∈ dropsAt x.plan x.done then .none else b.2.mem.points w }) := by
      split at g <;> rename_i c
      · exact ⟨_, if_pos c, (halts_pure.1 g).symm⟩
      obtain ⟨⟨e1, y⟩, g1, g⟩ := halts_bind.1 g
      refine ⟨_, (if_neg c).trans g1, ?_⟩
      cases e1
      · exact (halts_pure.1 g).symm
      · obtain ⟨b, g2, g⟩ := halts_bind.1 g
        exact ⟨not_not.1 c, b, g2, (halts_pure.1 g).symm⟩
    obtain ⟨⟨e1, y⟩, g1, g⟩ := g
    unfold run.Run.message
    step with prepared_spec O W h R k g1 as ⟨o, r1, E⟩
    cases o <;> cases e1 <;> simp only [Ends] at E <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    swap
    · subst g; exact (spec_ok _).2 E
    obtain ⟨fit, ⟨e2, z⟩, g2, rfl⟩ := g
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ : y.plan = x.plan ∧ y.done = x.done ∧ y.me = x.me ∧ y.setup = x.setup ∧ y.stage = .Prepared ∧
        y.print = x.print := by
      rw [if_neg (not_not.2 fit)] at g1
      split at g1
      · cases halts_pure.1 g1; exact ⟨rfl, rfl, rfl, rfl, ‹_›, rfl⟩
      · exact prepare_keeps g1
    rw [← k1, ← k2] at g2 ⊢
    obtain ⟨j1, j2⟩ := next_keeps g2
    step with next_spec O W A L (k1 ▸ h) E.2 F (by rwa [Party.On, k1, k3, k4, k6]) k5 g2 as ⟨o, r2, E⟩
    cases o <;> cases e2 <;> simp only [Ends] at E <;> simp only [bind_tc_ok]
    swap
    · have G := E.2
      simp only [bind_tc_ok, Take.passed_on]
      refine (spec_ok _).2 ⟨E.1, ?_⟩
      exact ⟨G.fixed, G.view, G.publics, G.coins, G.waiting, G.tables, G.panels, G.bounds, G.unused, G.seals⟩
    have G := E.2
    have ed : r2.done.val = z.done := G.view.2.2.1
    have bd : z.done ≤ rounds z.plan := G.bounds.2.1
    have et : r2.dropped.val.map (nats ·.val) = (List.range (rounds z.plan + 1)).map (dropsAt z.plan) := G.tables.1
    have ld : r2.done.val < r2.dropped.val.length := by have := congrArg List.length et; simp at this; omega
    step as ⟨v, hv⟩
    step with drop_spec G.store r2.done r2.dropped ld v.len (by simp [hv]) (dropsAt z.plan z.done)
      (by simpa [ld, ← ed, ed ▸ Nat.lt_succ_of_le bd] using congrArg (·[r2.done.val]?) et)
      (fun w hw => List.mem_range.1 (List.mem_filter.1 hw).1) as ⟨s, hs⟩
    step
    rw [← j1, ← j2] at *
    refine ⟨E.1, ?_⟩
    exact ⟨G.fixed, G.view, hs, G.link, G.claims, G.coins, G.waiting, G.tables, G.panels, G.bounds, G.unused, G.seals⟩
  unfold run.Run.send
  rw [if_neg (by simp [R.seals.1])]
  step with key as ⟨o, r1, E⟩
  have := ends_spec E
  rwa [ea] at this

end Refine.SeedEngine.Batch.Proof
