-- Counterpart under static corruption: `MoulinMajority.Proof.PostForms`.
import MoulinMajority.Adaptive.Static.Proof.PostSplit
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {k : ℕ} {f₁ f₂ : First U} {w : World G} {s : U.σ}

variable {β γ : Type}
theorem run_eq (p : Laws U β) (s : U.σ) : StateT.run p s = p s := rfl
theorem post_run_map (f : β → γ) (p : Laws U β) (s : U.σ) : (f <$> p) s = (p s).map fun y => (f y.1, y.2) := rfl
theorem post_run_pure (b : β) (s : U.σ) : (pure b : Laws U β) s = PMF.pure (b, s) := rfl
theorem post_run_bind (p : Laws U β) (f : β → Laws U γ) (s : U.σ) : (p >>= f) s = (p s).bind fun y => f y.1 y.2 := rfl
theorem form_after (y : OnlineMove G) : Nonempty (MoveForm ρ U k f₁ f₂ (.online y) w s) :=
  ⟨⟨_, U.after y s, fun _ ζ => ζ.1, fun _ _ => w, fun ζ => ζ.2, fun ω _ => ⟨by
    simp only [step, answer, run_eq, post_run_map, PMF.map_comp]; rfl, by simp only [step, answer, run_eq, post_run_map, PMF.map_comp]; rfl⟩, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
theorem form_look : Nonempty (MoveForm ρ U k f₁ f₂ .look w s) :=
  ⟨⟨Unit, .pure (), fun _ _ => (w.tags, w.runs.length), fun _ _ => w, fun _ => s, fun ω _ => ⟨by
    simp only [step, answer, run_eq, post_run_pure, PMF.pure_map, put_tags, put_length], by simp only [step, answer, run_eq, post_run_pure, PMF.pure_map, put_tags, put_length]⟩, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
theorem put_starts (ω : Draw G) (j : Party G) (t : Task G) (b : Bool) : (w.put k ω).Starts j t b ↔ w.Starts j t b := by
  simp only [World.Starts, put_runs, List.length_map, List.countP_map, Function.comp_def, putRun_dg, putRun_seat]
theorem put_begun (ω : Draw G) (j : Party G) (t : Task G) : (w.put k ω).begun ρ j t = (w.begun ρ j t).put k ω := by
  simp only [World.begun, World.put, List.map_append, List.map_cons, List.map_nil]
  congr 2
  simp [World.index, Transcript.sid]
theorem form_start (j : Party G) (t : Task G) : Nonempty (MoveForm ρ U k f₁ f₂ (.start j t) w s) := by
  refine ⟨⟨Unit, .pure (), fun _ _ => if w.Starts j t (U.takes t j s) then .sent {} else .quiet,
    fun _ _ => if w.Starts j t (U.takes t j s) then w.begun ρ j t else w, fun _ => s, fun ω _ => ?_, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
  have e (f : First U) : step ρ ((withFirst ρ f).given k ω) (.start j t) (w.put k ω, s) =
      PMF.pure (if w.Starts j t (U.takes t j s) then .sent {} else .quiet,
        (if w.Starts j t (U.takes t j s) then w.begun ρ j t else w).put k ω, s) := by
    simp only [step, run_eq, answer_start, post_run_bind]
    show ((PMF.pure (U.takes t j s, s)).bind _).map _ = _
    simp only [PMF.pure_bind, post_run_pure, PMF.pure_map, put_starts]
    split_ifs <;> simp only [put_begun]
  exact ⟨by rw [e, PMF.pure_map], by rw [e, PMF.pure_map]⟩
theorem putRun_unwait (ω : Draw G) (a : PrepRun G) : w.putRun k ω { a with wait := none } = { w.putRun k ω a with wait := none } := by
  unfold World.putRun World.Drew; split_ifs <;> rfl
theorem put_unwait (ω : Draw G) {c : ℕ} {a : PrepRun G} :
    ({ w with runs := w.runs.set c { a with wait := none } } : World G).put k ω =
      { w.put k ω with runs := (w.put k ω).runs.set c { w.putRun k ω a with wait := none } } := by
  show World.mk _ _ _ _ = World.mk _ _ _ _
  congr 1
  refine (put_runs ({ w with runs := w.runs.set c { a with wait := none } } : World G) k ω).trans ?_
  show (w.runs.set c _).map (w.putRun k ω) = (w.put k ω).runs.set c _
  rw [List.map_set, putRun_unwait, put_runs]
theorem form_stop (hw : w.Tidy ρ) (c : ℕ) : Nonempty (MoveForm ρ U k f₁ f₂ (.abort c) w s) := by
  cases hc : w.runs[c]? with
  | none =>
    refine ⟨⟨Unit, .pure (), fun _ _ => .quiet, fun _ _ => w, fun _ => s, fun ω _ => ?_, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
    have e (f : First U) : step ρ ((withFirst ρ f).given k ω) (.abort c) (w.put k ω, s) = PMF.pure (.quiet, w.put k ω, s) := by
      simp only [step, run_eq, answer_stop, post_put_get, hc, Option.map_none, post_run_pure, PMF.pure_map]
    exact ⟨by rw [e, PMF.pure_map], by rw [e, PMF.pure_map]⟩
  | some a =>
    refine ⟨⟨Unit, .pure (), fun ω _ => if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧
        ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then .disclosed ((w.put k ω).own (w.putRun k ω a)).streams (w.putRun k ω a).own.2
        else .quiet, fun _ _ => { w with runs := w.runs.set c { a with wait := none } }, fun _ => s, fun ω _ => ?_,
      fun _ _ ω ω' _ _ sh _ => ⟨?_, rfl⟩⟩⟩
    · have e (f : First U) : step ρ ((withFirst ρ f).given k ω) (.abort c) (w.put k ω, s) = PMF.pure (
          if a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit then
            .disclosed ((w.put k ω).own (w.putRun k ω a)).streams (w.putRun k ω a).own.2 else .quiet,
          ({ w with runs := w.runs.set c { a with wait := none } } : World G).put k ω, s) := by
        simp only [step, run_eq, answer_stop, post_put_get, hc, Option.map_some, post_run_pure, PMF.pure_map, put_unwait, putRun_wait,
          putRun_dg, putRun_log]
        split_ifs <;> first | rfl | (exfalso; contradiction)
      exact ⟨by rw [e, PMF.pure_map], by rw [e, PMF.pure_map]⟩
    · split_ifs with hcond
      · by_cases hi : w.index a.transcript = some k
        · refine absurd (.inl ⟨{ a with wait := none }, ?_, hi, .inl ⟨rfl, fun hl => ?_⟩⟩) sh
          · have hlt : c < w.runs.length := (List.getElem?_eq_some_iff.1 hc).1
            exact List.mem_of_getElem? (by simp [hlt] : (w.runs.set c { a with wait := none })[c]? = _)
          · obtain ⟨y, hy, hs⟩ := locked_head hw hc hl
            exact hcond.2.2.2 y hy hs
        · rw [put_own w k ω hw.tables a hi, put_own w k ω' hw.tables a hi, putRun_own2, putRun_own2,
            if_neg fun d => hi d.2.1, if_neg fun d => hi d.2.1]
      · rfl
end MoulinMajority.Adaptive
