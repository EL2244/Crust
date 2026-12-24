import Refine.SeedEngineFirm.Proof.Party.Hand
/-! # Firm parties: form, settle and prepare -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {r : run.Run} {x : Member}

theorem form_waiting (R : Acts r x) : x.form.waiting.length = x.waiting.length ∧
    ∀ l ∈ x.form.waiting, l.length ≤ x.plan.nodes.val.length ∧ ∀ w ∈ l, w < x.plan.nodes.val.length ∧ Local (node x.plan w).op := by
  refine ⟨by simp [Party.form], fun l hl => ?_⟩
  rcases List.mem_or_eq_of_mem_set hl with c | rfl
  · exact R.waiting.2.2.2 l c
  have A := R.waits
  have old := R.waiting.2.2.2 x.waiting[x.done]! (by rw [getElem!_pos x.waiting _ A.done]; exact List.getElem_mem _)
  have len (l : List ℕ) (a : Mem × List ℕ) : (l.foldl (formStep x.plan x.me) a).2.length ≤ a.2.length + l.length := by
    induction l generalizing a with
    | nil => simp
    | cons w l ih =>
      refine (ih _).trans ?_
      unfold formStep
      split <;> simp <;> omega
  exact ⟨(len _ _).trans (by simpa using old.1), fun w hw => (formStep_mem _ _ hw).elim nofun (old.2 w)⟩

theorem form_spec (W : Words64) (F : FirmOk x.plan) (R : Acts r x) :
    run.Run.form r ⦃ o r' => Ends Done o r' (if x.stage = .Ready then (.ok (), x.on x.form) else (.error .Order, x)) ⦄ := by
  refine spec_mono ((R.core F).form W F.toFramed R.view.2.1 R.waits) ?_
  rintro ⟨o, r'⟩ h
  by_cases c : x.stage = .Ready <;> simp only [c, if_true, if_false] at h ⊢
  · obtain ⟨rfl, e, S, w⟩ := h
    obtain ⟨⟨s, e', T⟩, d⟩ := R.firm
    obtain ⟨f1, f2⟩ := form_waiting R
    rw [e]
    exact ⟨trivial, R.fixed, R.view, S, R.link, ⟨w, f1 ▸ R.waiting.2.1, f1 ▸ R.waiting.2.2.1, f2⟩, ⟨fun u => f1 ▸ R.tables.1 u, R.tables.2⟩,
      R.panels, R.bounds, R.unused, R.names, R.seals, ⟨⟨s, e', T.fixed, T.logs, T.tally, T.works⟩, d⟩, R.crew, R.logs, R.joining⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, R.remains⟩

theorem settle_spec (W : Words64) (F : FirmOk x.plan) (R : Acts r x) :
    run.Run.settle r ⦃ o r' => Matches Done o x.settle.1 ∧ Acts r' x.settle.2 ⦄ := by
  unfold run.Run.settle
  step with form_spec W F R as ⟨o, r1, E⟩
  exact ends_spec E

theorem link_rules {P : Plan} (F : FirmOk P) : (P.link.isSome → P.run = false ∧ LinkOk P) ∧ ∀ l ∈ P.link, l.after.val + 4 ≤ rounds P := by
  cases c : P.run
  · have B := F.batch c
    exact ⟨fun h => ⟨rfl, by have := B.link; rw [if_pos h] at this; exact this.1⟩, fun l hl => (B.flow.link l hl).1.trans B.flow.weighed.2⟩
  · simp [(F.online c).unlinked.1]

theorem idle_loops (F : FirmOk x.plan) (R : Acts r x) :
    run.Run.prepare_loop ⟨0#usize, r.claims.len⟩ r = ok r ∧ run.after.Run.prepare_active r = ok r := by
  have c : r.plan.checks.len = 0#usize := UScalar.eq_of_val_eq (by simp [R.fixed.1, F.kind.2.2.2.2.1])
  have a : r.active.len = 0#usize := UScalar.eq_of_val_eq (by simp [R.unused.2.2.2.2.1])
  have b : r.claims.len = 0#usize := UScalar.eq_of_val_eq (by simp [R.unused.1])
  have idle (body : Span × run.Run → Result (ControlFlow (Span × run.Run) run.Run))
      (h : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (.done y)) : loop body (⟨0#usize, 0#usize⟩, r) = ok r := by
    obtain ⟨_, e, q⟩ := spec_imp_exists (index_loop body (fun _ y => y = r) (fun y => y = r) 0#usize 0#usize r le_rfl rfl (by simp)
      fun it it' y e q => by rw [h it it' y e]; exact (spec_ok _).2 ⟨_, rfl, q⟩)
    exact q ▸ e
  unfold run.after.Run.prepare_active run.after.Run.prepare_active_loop0 run.after.Run.prepare_active_loop1 run.Run.prepare_loop
  simp only [a, b, c]
  rw [idle _ fun it it' y e => by simp [run.Run.prepare_loop.body, e], idle _ fun it it' y e => by simp [run.after.Run.prepare_active_loop0.body, e]]
  simp only [bind_tc_ok, a, true_and]
  exact idle _ fun it it' y e => by simp [run.after.Run.prepare_active_loop1.body, e]

theorem prepare_spec (O : Others) (B : Below) (W : Words64) (F : FirmOk x.plan) (R : Acts r x) {a : Member.Move Unit} (e : x.prepare = .ok a) :
    run.Run.prepare r ⦃ o r' => Ends Done o r' a ⦄ := by
  unfold run.Run.prepare
  simp only [Member.prepare] at e
  obtain ⟨b, g, e⟩ := halts_bind.1 e
  simp only [Party.prepare, ite_bind] at g
  have bad {u y} (g : b = (.error u, y)) : a = (.error u, x.on y) := by
    subst g; rw [if_pos nofun, halts_pure] at e; exact e.symm
  step with form_spec W F R as ⟨o, r1, E⟩
  by_cases c : x.stage = .Ready
  swap
  · rw [if_pos c, halts_pure] at g
    rw [if_neg c] at E
    rw [bad g.symm]
    cases o <;> simp only [Ends] at E
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 E
  rw [if_neg (not_not.2 c)] at g
  rw [if_pos c] at E
  cases o <;> simp only [Ends] at E
  have R1 := E.2
  have F1 : FirmOk (x.on x.form).plan := F
  obtain ⟨lw, ew⟩ := R1.waits.at (R1.core F1)
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at g ⊢
  step as ⟨v, hv⟩
  step as ⟨t, ht⟩
  have eb : t = true ↔ x.form.waiting[x.form.done]! = [] := by rw [ht, hv, ← ew]; simp [nats]
  split <;> rename_i d
  swap
  · rw [if_pos (eb.not.1 d), halts_pure] at g
    rw [bad g.symm]
    exact (spec_ok _).2 ⟨rfl, R1.remains⟩
  rw [if_neg (not_not.2 (eb.1 d))] at g
  obtain ⟨⟨e1, z⟩, g1, g⟩ := halts_bind.1 g
  have lr := link_rules F
  have := cap_eq; have := F.kind.2.2.2.2.2
  step with Core.step_link (x := x.form) O W F.toFramed (fun h => (lr.1 h).2) (fun l hl => by have := lr.2 l hl; omega) (R1.core F1) R1.link g1
    as ⟨o, r2, St⟩
  obtain ⟨e2, M, k, S2, L2⟩ := St
  have R2 : Acts r2 (x.on z) := by
    obtain ⟨⟨s, e', T⟩, d⟩ := R1.firm
    simp only at k
    rw [e2, k]
    exact ⟨R1.fixed, R1.view, S2, by rw [k] at L2; exact L2, R1.waiting, R1.tables, R1.panels, R1.bounds, R1.unused, R1.names, R1.seals,
      ⟨⟨s, e', T.fixed, T.logs, T.tally, T.works⟩, d⟩, R1.crew, R1.logs, R1.joining⟩
  cases o <;> cases e1 <;> simp only [Matches] at M
  swap
  · rw [if_pos nofun, halts_pure] at g
    rw [bad g.symm]
    simp only [bind_tc_ok, Take.passed_on]
    exact (spec_ok _).2 ⟨M, R2.remains⟩
  have keep := link_keeps g1
  have F2 : FirmOk (x.on z).plan := keep.1 ▸ F1
  rw [if_neg (by simp)] at g
  simp only [bind_tc_ok] at g ⊢
  step with (R2.core F2).complete F2.toFramed R2.waits R2.tables.2 (by rw [keep.2.2.1, keep.2.2.2.1]; exact eb.1 d) as ⟨b1, hb1⟩
  split <;> rename_i d1
  swap
  · rw [if_pos (hb1.not.1 d1), halts_pure] at g
    rw [bad g.symm]
    exact (spec_ok _).2 ⟨rfl, R2.remains⟩
  rw [if_neg (not_not.2 (hb1.1 d1))] at g
  obtain ⟨u, g2, g5⟩ := halts_bind.1 g
  clear g
  have zu : u = z := by
    have n : z.coins = none := R2.unused.2.2.2.1
    split at g2 <;> simp only [Party.weighRows, n, halts_pure] at g2 <;> exact g2.symm
  subst zu
  obtain ⟨-, g⟩ := need_bind.1 g5
  have nc : u.claims = [] := R2.unused.2.1
  rw [halts_pure, nc, List.zip_nil_right, List.foldl_nil] at g
  subst g
  rw [if_neg (by simp)] at e
  obtain ⟨y, g3, e⟩ := halts_bind.1 e
  obtain ⟨m, g4, e⟩ := halts_bind.1 e
  obtain rfl := halts_pure.1 e
  have bt : run.Run.batch r2 = ok r2 := by
    obtain ⟨p, ep, -⟩ := spec_imp_exists ((R2.core F2).prepares F2.toFramed)
    simp only [run.Run.batch, ep, bind_tc_ok]
    split <;> simp [R2.unused.2.2.1]
  have st : u.stage = .Ready := by simp only at k; rw [k]; exact c
  have R3 : Acts { r2 with stage := .Prepared } (x.on { u with stage := .Prepared }) := by
    obtain ⟨⟨s, e', T⟩, d⟩ := R2.firm
    obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := R2.logs
    exact ⟨R2.fixed, ⟨R2.view.1, rfl, R2.view.2.2⟩, R2.store, R2.link, R2.waiting, R2.tables, R2.panels, ⟨R2.bounds.1, R2.bounds.2.1, nofun⟩,
      R2.unused, R2.names, R2.seals, ⟨⟨s, e', T.fixed, T.logs, T.tally, T.works⟩, d⟩, R2.crew, ⟨l1, l2, l3, l4, l5, fun _ => l6 (.inl st), l7⟩,
      R2.joining⟩
  have P := prepare_firm_spec B W (x := x.on { u with stage := .Prepared }) F2 R3 (by
    have p : u.plan = x.plan := keep.1
    rw [← nc, ← p] at g3; exact g3) g4
  simp only [bt, (idle_loops F2 R2).1, (idle_loops F2 R2).2, bind_tc_ok]
  have same : (do let y ← run.firm.Run.prepare_firm r2; ok ((.Ok (), { y with stage := .Prepared }) : core.result.Result Unit Abort × run.Run)) =
      (do let y ← run.firm.Run.prepare_firm { r2 with stage := .Prepared }; ok (.Ok (), y)) := by
    obtain ⟨⟨s, e', -⟩, -⟩ := R2.firm
    simp only [run.firm.Run.prepare_firm, e', bind_assoc_eq, bind_tc_ok]
  rw [same]
  exact spec_bind P fun _ A => (spec_ok _).2 ⟨trivial, A.1⟩

end Refine.SeedEngineFirm.Proof
