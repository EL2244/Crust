import MoulinHelped.Witness.PackedControls.GameCoverFacts
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common

abbrev μR (T : Table Gc) (δ : Party Gc → ℕ → Pair) : Mode Gc (Laws Uc) :=
  fixedC (mode' Task.plan Uc false (·.redraw Task.plan) 0) T δ

def outOf (w : World Gc) (a : PrepRun Gc) (κ : PrepResult Gc) (v : Party Gc → OutputShares) : OutputShares :=
  κ.out a.party (w.own a) + Pi.single .pad (padOver a.party (a.transcript.task.padSet a.party) (w.own a).streams .online) + v a.party

variable {T : Table Gc} {δ : Party Gc → ℕ → Pair}
theorem first_real (w : World Gc) (a : PrepRun Gc) (κ : PrepResult Gc) : (μR T δ).firstCommit w a κ = pure 0 := by
  rw [fixedC_first]
  simp [mode']

theorem enter_real : (μR T δ).enter = Uc.enter := by rw [fixedC_enter]; rfl
theorem Uc_enter (e : Entry Gc) (s : Uc.σ) : Uc.enter e s =
    PMF.pure (.quiet, ((if s.1 e.party = none ∧ e.transcript.task.receivers = ∅ then Function.update s.1 e.party (some e.out) else s.1), s.2)) := rfl

theorem pass_real (w : World Gc) (a : PrepRun Gc) (κ : PrepResult Gc) (s : Uc.σ) {I : SessionId Gc} (hI : a.transcript.sid = some I)
    (hp : w.committed = [] ∨ w.committed = [(I, 0)]) (hnew : a.transcript.task.receivers = ∅) (hnew' : a.transcript.afterCommit.task.receivers = ∅) :
    (World.commit w (μR T δ) a κ).run s = PMF.pure ((.quiet, { w with committed := [(I, 0)] }),
      ((if s.1 a.party = none then Function.update s.1 a.party (some (outOf w a κ 0)) else s.1), s.2)) := by
  obtain ⟨runs, tags, tables, passed⟩ := w
  have hw (p p' : List (SessionId Gc × (Party Gc → OutputShares))) : (⟨runs, tags, tables, p⟩ : World Gc).own a =
      (⟨runs, tags, tables, p'⟩ : World Gc).own a := rfl
  simp only at hp
  rcases hp with rfl | rfl
  · simp only [World.commit, hI, Option.elim, List.lookup, Option.isSome_none, Bool.false_eq_true, if_false, first_real,
      map_pure, pure_bind, enter_real, List.nil_append]
    rw [StateT.run_map, StateT.run, Uc_enter]
    refine (PMF.pure_map _ _).trans ?_
    simp [outOf, hnew, hnew', hw _ []]
    rfl
  · simp only [World.commit, hI, Option.elim, List.lookup, beq_self_eq_true, Option.isSome_some, if_true, pure_bind,
      enter_real]
    rw [StateT.run_map, StateT.run, Uc_enter]
    refine (PMF.pure_map _ _).trans ?_
    simp [outOf, hnew, hnew']
    rfl
end MoulinHelped.Packed.Ablation.Game.Cover
