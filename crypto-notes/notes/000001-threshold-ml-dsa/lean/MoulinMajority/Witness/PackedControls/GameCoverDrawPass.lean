import MoulinMajority.Proof.EarlyDith
import MoulinMajority.Witness.PackedControls.GameCoverPass
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common

abbrev μD (T : Table Gc) (δ : Party Gc → ℕ → Pair) : Mode Gc (Laws Uc) :=
  fixedC (mode' Task.plan Uc true (·.redraw Task.plan) Gc.maxRuns) T δ

variable {T : Table Gc} {δ : Party Gc → ℕ → Pair}
theorem enter_draw : (μD T δ).enter = Uc.enter := by rw [fixedC_enter]; rfl

theorem Uc_run (e : Entry Gc) (s : Uc.σ) : StateT.run (Uc.enter e : Laws Uc (Response Gc)) s =
    PMF.pure (.quiet, ((if s.1 e.party = none ∧ e.transcript.task.receivers = ∅ then Function.update s.1 e.party (some e.out) else s.1), s.2)) := rfl

theorem pick_run {β : Type} (P : PMF β) (s : Uc.σ) : StateT.run (Uc.pick P) s = P.map (·, s) := rfl
theorem fun_run {β : Type} (g : Uc.σ → PMF (β × Uc.σ)) (s : Uc.σ) : StateT.run (g : Laws Uc β) s = g s := rfl
theorem pmf_map_pure' {α β : Type} (f : α → β) (a : α) : f <$> PMF.pure a = PMF.pure (f a) := PMF.pure_map f a
theorem lose_eq (s : Uc.σ) : Uc.lose s = (s.1, true) := rfl

theorem pass_later (μ : Mode Gc (Laws Uc)) (henter : μ.enter = Uc.enter) (w : World Gc) (a : PrepRun Gc) (κ : PrepResult Gc)
    (s : Uc.σ) {I : SessionId Gc} (v : Party Gc → OutputShares) (hI : a.transcript.sid = some I) (hp : w.committed = [(I, v)])
    (hnew : a.transcript.task.receivers = ∅) (hnew' : a.transcript.afterCommit.task.receivers = ∅) :
    (World.commit w μ a κ).run s = PMF.pure ((.quiet, w),
      ((if s.1 a.party = none then Function.update s.1 a.party (some (outOf w a κ v)) else s.1), s.2)) := by
  obtain ⟨runs, tags, tables, passed⟩ := w
  simp only at hp
  subst hp
  simp only [World.commit, hI, Option.elim, List.lookup, beq_self_eq_true, Option.isSome_some, if_true, pure_bind, henter]
  rw [StateT.run_map, StateT.run, Uc_enter]
  refine (PMF.pure_map _ _).trans ?_
  simp [outOf, hnew, hnew']
  rfl

theorem first_unsound (w : World Gc) (a : PrepRun Gc) (κ : PrepResult Gc) (h : ¬ w.Sound Task.plan a.transcript) :
    (μD T δ).firstCommit w a κ = fun s => pure (0, Uc.lose s) := by
  rw [fixedC_first]
  show (if true ∧ ¬ w.Sound Task.plan a.transcript then _ else _) = _
  rw [if_pos ⟨rfl, h⟩]
theorem first_sound (w : World Gc) (a : PrepRun Gc) (κ : PrepResult Gc) (h : w.Sound Task.plan a.transcript)
    (hidx : w.index a.transcript = some 0) :
    (μD T δ).firstCommit w a κ = Uc.pick ((w.redraw Task.plan a κ).bind fun aim => (unif (Table Gc)).bind fun π =>
      PMF.pure (w.added a κ aim π)) := by
  rw [fixedC_first]
  show (if true ∧ ¬ w.Sound Task.plan a.transcript then _ else if ∃ n ∈ w.index a.transcript, n < Gc.maxRuns then _ else _) = _
  rw [if_neg (fun h' => h'.2 h), if_pos ⟨0, hidx, by decide⟩]
  rfl

theorem pass_first_draw (w : World Gc) (a : PrepRun Gc) (κ : PrepResult Gc) (s : Uc.σ) {I : SessionId Gc} (hI : a.transcript.sid = some I)
    (hp : w.committed = []) (hidx : w.index a.transcript = some 0) (hnew : a.transcript.task.receivers = ∅) (hnew' : a.transcript.afterCommit.task.receivers = ∅) :
    (World.commit w (μD T δ) a κ).run s =
      if w.Sound Task.plan a.transcript then
        (w.redraw Task.plan a κ).bind fun aim => (unif (Table Gc)).bind fun π =>
          PMF.pure ((.quiet, { w with committed := [(I, w.added a κ aim π)] }),
            ((if s.1 a.party = none then Function.update s.1 a.party (some (outOf w a κ (w.added a κ aim π))) else s.1), s.2))
      else PMF.pure ((.quiet, { w with committed := [(I, 0)] }),
        ((if s.1 a.party = none then Function.update s.1 a.party (some (outOf w a κ 0)) else s.1), true)) := by
  obtain ⟨runs, tags, tables, passed⟩ := w
  simp only at hp
  subst hp
  have hw (p p' : List (SessionId Gc × (Party Gc → OutputShares))) : (⟨runs, tags, tables, p⟩ : World Gc).own a =
      (⟨runs, tags, tables, p'⟩ : World Gc).own a := rfl
  by_cases hs : (⟨runs, tags, tables, []⟩ : World Gc).Sound Task.plan a.transcript
  · rw [if_pos hs]
    simp only [World.commit, hI, Option.elim, List.lookup, Option.isSome_none, Bool.false_eq_true, if_false,
      first_sound _ _ _ hs hidx, enter_draw, List.nil_append]
    rw [StateT.run_bind, StateT.run_map]
    simp only [pick_run, StateT.run_map, Uc_run, pmf_map_pure', early_pmf_bind, early_pmf_pure,
      PMF.monad_map_eq_map, PMF.map_bind, PMF.bind_map, PMF.pure_map, PMF.pure_bind, PMF.bind_bind, Function.comp_def,
      outOf, hnew, hnew', and_true, List.lookup, beq_self_eq_true, Option.getD_some, hw _ [], Uc_enter]
    refine congrArg _ (funext fun aim => congrArg _ (funext fun π => ?_))
    exact PMF.pure_map _ _
  · rw [if_neg hs]
    simp only [World.commit, hI, Option.elim, List.lookup, Option.isSome_none, Bool.false_eq_true, if_false,
      first_unsound _ _ _ hs, enter_draw, List.nil_append]
    rw [StateT.run_bind, StateT.run_map]
    simp only [fun_run, StateT.run_map, Uc_run, pmf_map_pure', early_pmf_bind, early_pmf_pure, PMF.map_bind,
      PMF.pure_map, PMF.pure_bind, Function.comp_def, outOf, hnew, hnew', and_true, List.lookup, beq_self_eq_true,
      Option.getD_some, Pi.zero_apply, add_zero, hw _ [], lose_eq, Uc_enter, PMF.monad_map_eq_map]
    exact PMF.pure_map _ _
end MoulinMajority.Packed.Ablation.Game.Cover
