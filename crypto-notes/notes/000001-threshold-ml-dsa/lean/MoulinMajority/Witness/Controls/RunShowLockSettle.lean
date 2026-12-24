import MoulinMajority.Witness.Controls.RunShowLockPlan
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {U : Above G3}

theorem pass_skip (μ : Mode G3 (Laws U)) (hfirst : ∀ v b κ, μ.firstCommit (skipW v) b κ = μ.firstCommit v b κ) (v : World G3)
    (b : PrepRun G3) (κ : PrepResult G3) :
    (skipW v).commit μ b κ = (fun y => (y.1, skipW y.2)) <$> v.commit μ b κ := by
  cases hr : b.transcript.sid with
  | none => rw [pass_none (h := hr), pass_none (h := hr), map_pure]
  | some I =>
    rw [pass_eq (h := hr), pass_eq (h := hr)]
    by_cases hl : (v.committed.lookup I).isSome = true
    · have hl' : ((skipW v).committed.lookup I).isSome = true := hl
      simp only [World.firstAt, if_pos hl, if_pos hl', pure_bind, map_eq_pure_bind, LawfulMonad.bind_assoc]
      try rfl
    · have hl' : ¬ ((skipW v).committed.lookup I).isSome = true := hl
      simp only [World.firstAt, if_neg hl, if_neg hl', hfirst, map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind]
      try rfl

theorem settle_skip (μ : Mode G3 (Laws U)) (hfirst : ∀ v b κ, μ.firstCommit (skipW v) b κ = μ.firstCommit v b κ) (w : World G3)
    (c : ℕ) (a : PrepRun G3) (ha : a.wait = none) (f : PreCommit G3 (PrepResult G3)) (hf : FirstNoLock f) :
    (skipW w).settle μ c a (skipLock f) = (fun y => (y.1, skipW y.2)) <$> w.settle μ c a f := by
  have hs (b : PrepRun G3) (hb : b.wait = none) : skipRun b = b := by
    rcases b with ⟨_, _, _, _, _ | _, _⟩ <;> simp_all [skipRun]
  cases f with
  | done κ =>
    simp only [skipLock, settle_done]
    have e : ({ skipW w with runs := (skipW w).runs.set c { a with result := some κ } } : World G3) =
        skipW { w with runs := w.runs.set c { a with result := some κ } } := by
      simp only [skipW, List.map_set]; rw [hs { a with result := some κ } ha]
    rw [e, pass_skip μ hfirst]
  | fail => simp only [skipLock, settle_fail, map_pure, skipW, List.map_set, hs _ ha]
  | send m k =>
    have hm := hf m k rfl
    have e : skipLock (.send m k : PreCommit G3 (PrepResult G3)) = .send m fun r l => skipLock (k r l) := by
      show (if m.step matches .commit then skipLock (k {} 0) else .send m fun r l => skipLock (k r l)) = _
      exact if_neg hm
    rw [e, settle_fly, settle_fly, map_pure]
    simp only [World.flown, skipW, List.map_set, skipRun, Option.map_some]
    rfl
  | ask x k => exact x.elim
end MoulinMajority.Ablation.Game
