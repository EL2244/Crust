import NistP.Small.Rust.AnyWatch
/-! # Under the drivers for all values of cpu and all lengths there are calls that end -/
namespace NistP.Small.Watch
open NistP.Edge NistP.Small.Text NistP.Small.Taint NistP.Small.Rust

variable (b : Build) (cpu a n : ℕ)
/-- The ways of function a, with cpu in the word for CPU; in sign with the least and the greatest length of the case. -/
def anyWays : List (Far × List (ℕ × ℕ × UInt8) × ℕ) :=
  let c := 8 * curveAt (b.D cpu) a n
  (if a = 2 then [least (b.D cpu) n, n] else [0]).flatMap fun k => (ways a).map fun w =>
    (w.1, (c + 8 * 109, 1, .ofNat cpu) :: (c + 8 * 109 + 1, 1, .ofNat (cpu / 256)) :: (c + 8 * 109 + 2, 1, .ofNat (cpu / 65536)) :: (c + 8 * 139, 1, .ofNat k) :: w.2.1, w.2.2)
/-- The program has the function f, and there are calls of it that succeed and calls that fail in each way. -/
def Going (f : String) (nIn nOut : ℕ) (P : Program) : Prop := (P.funcs.lookup f).isSome ∧ ∀ w ∈ anyWays b cpu a n, Goes P f nIn nOut w.1 w.2.1 w.2.2
/-- For the programs of AnyWatched and of AnySteady -/
def AnyGoes := Going b cpu a n (name a n) (inputs (b.D cpu) a n) (size (b.D cpu) a)
def AnyEnds := Going b cpu a n s!"fastp_call{a}_{n}" (steadyIn (b.D cpu) a n) (steadyOut (b.D cpu) a)

theorem ways_ne : anyWays b cpu a n ≠ [] := by unfold anyWays; by_cases h : a = 2 <;> simp [h, ways]
theorem defined {P l} {j : Step.Job} (w : Step.Walks P l) (hj : j ∈ l) : (P.funcs.lookup j.f).isSome := by
  obtain ⟨m, k, w⟩ := w
  obtain ⟨_, g, n, _, e, -, -⟩ := w j hj
  have look : (j.aim.env P.data.length m (Step.table m k P.funcs)).look = Step.lookIn m (Step.table m k P.funcs) := by cases j.aim <;> rfl
  unfold Step.Job.first Step.begin Step.calling at e
  rw [look] at e
  rcases h : Step.lookIn m (Step.table m k P.funcs) j.f with _ | _ | F
  · simp [h] at e
  · simp only [h] at e
    repeat' split at e
    all_goals simp_all
    all_goals (rename_i q; repeat' split at q) <;> simp_all
  · rw [(Step.look_ok h).1]; rfl
theorem going {b cpu a n f nIn nOut P} (h : Step.Walks P ((anyWays b cpu a n).map (Step.going P f nIn nOut))) : Going b cpu a n f nIn nOut P :=
  ⟨let ⟨_, hw⟩ := List.exists_mem_of_ne_nil _ (ways_ne b cpu a n); defined h (List.mem_map_of_mem hw), fun _ hw => h.goes (List.mem_map_of_mem hw)⟩

abbrev goings (x : ℕ × ℕ × Mode) (P : Program) : List Step.Job := (anyWays b cpu x.1 x.2.1).map (Step.going P (name x.1 x.2.1) (inputs (b.D cpu) x.1 x.2.1) (size (b.D cpu) x.1))
abbrev endsOf (x : ℕ × ℕ) (P : Program) : List Step.Job := (anyWays b cpu x.1 x.2).map (Step.going P s!"fastp_call{x.1}_{x.2}" (steadyIn (b.D cpu) x.1 x.2) (steadyOut (b.D cpu) x.1))
theorem any_goes {b cpu l P} (h : Step.All l P (goings b cpu)) : ∀ x ∈ l, AnyGoes b cpu x.1 x.2.1 (P x) := fun x hx => going (h x hx)
theorem any_ends {b cpu l P} (h : Step.All l P (endsOf b cpu)) : ∀ x ∈ l, AnyEnds b cpu x.1 x.2 (P x) := fun x hx => going (h x hx)

def halted (f : String) : Program := ⟨[(f, ⟨2, 2, .stop⟩)], []⟩
theorem halted_stuck {f X args m v m' s} : ¬ Runs (halted f) X f args m v m' s := fun r => by
  obtain ⟨k, r⟩ := runs_iff.1 r
  cases k <;> by_cases c : args.length = 2 <;> simp [run, halted, eval, stuck, see, need, closing, bind_run, tryCatch_run, act_run, c, -bind_pure_comp] at r
/-- STATUS: a program that is stuck at once meets AnyWatched and AnySteady, and is not Going. -/
theorem halted_any (mode f nIn nOut) : AnyWatched b cpu a n mode (halted (name a n)) ∧ AnySteady b cpu a n (halted s!"fastp_call{a}_{n}") ∧ ¬ Going b cpu a n f nIn nOut (halted f) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r => (halted_stuck r).elim, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r => (halted_stuck r).elim,
    fun h => let ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (ways_ne b cpu a n); let ⟨_, _, r⟩ := h.2 w hw; halted_stuck r⟩

end NistP.Small.Watch
