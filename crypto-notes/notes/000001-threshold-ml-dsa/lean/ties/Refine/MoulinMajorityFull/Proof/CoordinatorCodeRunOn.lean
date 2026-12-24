import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRun
open Rust moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : MoulinMajority.Setup} {ρ : Rels} {A : Coordinator} {h : Session G} [X : MoulinMajority.Rust.Ext]

theorem run_on_ref (law : Courses X ρ) (e : CoordinatorIs ρ A h) (none' : h.round = none) (y : Option Inbound)
    (first : y.isSome ↔ h.opened ≠ 0) (lg0 : ∀ L ∈ h.log, L.commons.length = h.opened) :
    Ref X.toTables (A.run_on y) (h.runOn (y.map (cargoAt h.job.task (h.opened - 1)))) fun r z => CoordinatorIs ρ r.2 z.2 ∧ z.2.whole = h.whole ∧
      r.2.readers = A.readers ∧ match r.1 with | .Ok _ => z.1 = true ∧ (z.2.t = h.t ∨ z.2.t = h.t.afterCommit) | .Err _ => z.1 = false ∧ z.2.t = h.t ∧ z.2.live = false := by
  unfold Coordinator.run_on Session.runOn
  have st := e.steps
  cases hs : A.steps with
  | none =>
    rw [hs] at st
    rw [if_pos (by simp [st])]
    refine ref_pure ?_
    simp only [core.option.Option.take, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame, spec_ok]
    simpa [st] using (hs ▸ e : CoordinatorIs ρ { A with steps := none } h)
  | some s =>
    rw [hs] at st
    obtain ⟨live, cr, now, job, tape, held, noted, inq, len, rdy⟩ := st
    have sl : s.tape.length = h.opened - 1 := by rw [← len, ← tape]; simp [cargosOf]
    rw [if_neg (by simp [live])]
    refine ref_onTape fun cl => ?_
    have tp : h.tape ++ (y.map (cargoAt h.job.task (h.opened - 1))).toList = cargosOf h.job.task (s.tape ++ y.toList) := by
      rw [cargos_append, tape, sl]
    have tl : (cargosOf h.job.task (s.tape ++ y.toList)).length = h.opened := by
      cases y <;> simp [cargosOf, sl] at first ⊢ <;> omega
    rw [tp] at cl ⊢
    have c := course_run law cr rfl job y cl
    have fd := e.fresh live
    have k := exec_line X.toTables h.job.run.run _ (taped_bare ((cargosOf h.job.task (s.tape ++ y.toList)).map Cargo.got)) rfl rfl
    generalize exec X.toTables h.job.run.run _ = out at c k ⊢
    obtain ⟨ex, l⟩ := out
    simp only [core.option.Option.take, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, bind_tc_ok]
    have jn (f : plan.Finding) (few : (toldOf f).blamed.length ≤ 128) : coordinator.join A.found f ⦃ r => toldOf r = Told.join {} (toldOf f) ⦄ := by
      have z : toldOf A.found = {} := e.found.trans fd
      rw [← z]
      refine join_spec _ _ ?_
      have : A.found.cheaters.val.length = 0 := by simpa [toldOf, nats] using congrArg (·.blamed.length) z
      simp [toldOf, nats] at few; scalar_tac
    rcases lo : l.out with _ | m
    · rcases ex with (x | d) | _ | _ <;> simp only [lo] at c ⊢
      · obtain ⟨⟨r, s'⟩, hr, es, lf, x, rfl⟩ := spec_imp_exists (c (by simp))
        have gr := join_grows (s'.held.map toldOf) {}
        generalize ez : (s'.held.map toldOf).foldl Told.join {} = z at lf gr
        have nz := nil_join z gr.2.2.1 gr.2.2.2
        have k : (l.left = none ∧ h.found = z) ∨ (l.left = some (some (stow z)) ∧ h.found.join z = z) := by
          rw [lf, fd]; split_ifs with n
          exacts [.inl ⟨rfl, n.symm⟩, .inr ⟨rfl, nz⟩]
        rw [hr]
        rcases k with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [a, unstow_stow, b, bind_tc_ok, uncurry_apply_pair] <;> split_ifs with few
        any_goals exact ref_failure
        all_goals
          refine ref_pure (spec_bind (left_spec s' (ez ▸ few)) ?_)
          rintro ⟨f, s₂⟩ ⟨ef, -⟩
          rw [ez] at ef
          refine spec_bind (jn f (ef ▸ few)) fun f₁ e₁ => ?_
          rw [ef, nz] at e₁
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame, bind_tc_ok, spec_ok]
          exact ⟨⟨e.group, e.whole, rfl, e.round, e.done, e.ready, e.last, e.opened, e.log, e.inquiry, e₁, e.noted, e.failed, e.parties,
            ⟨e.small.1, by simp [gr.2.2.1]; omega⟩, gr.2.2.2, nofun, e.begun, fun _ _ => nofun, e.logs, e.fields⟩, by simp⟩
      · obtain ⟨⟨r, s'⟩, hr, es, z0, lf, o, rfl, dn, dt⟩ := spec_imp_exists (c (by simp))
        rw [hr]
        cases o <;> cases d <;> first | exact dn.elim | skip
        all_goals
          simp only [lf, bind_tc_ok, uncurry_apply_pair]
          try (split_ifs with dt'; swap; exact ref_failure)
          refine ref_pure (spec_bind (left_spec s' (by rw [z0]; simp)) ?_)
          rintro ⟨f, s₂⟩ ⟨ef, -⟩
          rw [z0] at ef
          refine spec_bind (jn f (by rw [ef]; simp)) fun f₁ e₁ => ?_
          rw [ef, ← show h.found = Told.join {} {} from fd] at e₁
          simp only [bind_tc_ok, spec_ok]
        · exact ⟨⟨e.group, e.whole, rfl, e.round, .some trivial, .some ⟨dn, ‹_›⟩, e.last, e.opened, e.log, e.inquiry, e₁, e.noted, e.failed,
            e.parties, e.small, e.silent, nofun, e.begun, fun _ _ => nofun, e.logs, e.fields⟩, by simp⟩
        · exact ⟨⟨e.group, e.whole, rfl, e.round, .some dn, e.ready, e.last, e.opened, e.log, e.inquiry, e₁, e.noted, e.failed,
            e.parties, e.small, e.silent, nofun, e.begun, fun _ _ => nofun, e.logs, e.fields⟩, by simp⟩
      all_goals exact ref_failure
    · rcases ex with ex | _ | _ <;> simp only [lo] at c ⊢
      case spent => cases lo.symm.trans k
      all_goals
        obtain ⟨⟨r, s'⟩, hr, es, z0, lf, b, n, rfl, rfl⟩ := spec_imp_exists (c (by simp))
        simp only [lf, unstow_stow]
        cases hb : boardOf h.job.task n b with
        | none => exact ref_failure
        | some B =>
          dsimp only
          by_cases sd : B.Sound (if B.kept then h.t.afterCommit else h.t) ∧ h.opened = B.n
          rw [if_pos sd]
          swap; rw [if_neg sd]; swap
          swap; · exact ref_failure
          rw [hr]; simp only [bind_tc_ok, uncurry_apply_pair]
          refine ref_pure (spec_bind (left_spec s' (by rw [z0]; simp)) ?_)
          rintro ⟨f, s₂⟩ ⟨ef, rfl⟩
          rw [z0] at ef
          refine spec_bind (jn f (by rw [ef]; simp)) fun f₁ e₁ => ?_
          rw [ef, ← show h.found = Told.join {} {} from fd] at e₁
          simp only [bind_tc_ok]
          refine spec_bind (board_keeps (A := { A with steps := some { s' with held := [] }, found := f₁ })
            (h := { h with tape := cargosOf h.job.task (s.tape ++ y.toList), live := true })
            ⟨e.group, e.whole, rfl, e.round, e.done, e.ready, e.last, e.opened, e.log, e.inquiry, e₁, e.noted, e.failed, e.parties, e.small, e.silent,
              nofun, e.begun, fun _ _ => nofun, e.logs, e.fields⟩ rfl rfl none' fd (by rw [es]; exact cr) now (by rw [es]; exact job) (by rw [es])
            rfl noted inq rdy tl lg0 (boardOf_eq.1 hb) sd.1 sd.2) fun A' r => (spec_ok _).2 ⟨r.1, rfl, r.2, trivial, ?_⟩
          simp only [Session.board]; split_ifs; exacts [.inr rfl, .inl rfl]
end Refine.MoulinMajorityFull.Coordinator
