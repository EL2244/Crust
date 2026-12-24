import LowerBounds.Generic.Count.Proof.Guess
/-! # Witnesses: the factor is reached, and the count of honest parties cannot be raised

The scheme below accepts one fixed mark on every message, so its games can be computed. -/
noncomputable section
namespace LowerBounds.Generic.Count
open Classical Finset Function Common
open scoped BigOperators ENNReal

/-- A scheme whose one valid signature is `true`. -/
abbrev mark : Scheme := ⟨Unit, Unit, Bool, pure ((), ()), fun _ _ => pure (some true), fun _ _ s => pure (s = true)⟩

/-- Of two honest parties, it forges for the first and asks nothing. -/
def first : Forger mark 2 := ⟨∅, fun _ _ => pure ([], fun i => if i = 0 then some true else none)⟩
/-- It asks the one party, and outputs the answer. -/
def echo : Forger mark 1 := ⟨∅, fun _ _ => do
  let s ← call (R := fun _ => Option Bool) ((0 : Fin 1), ([] : Bytes))
  pure ([], fun _ => s)⟩

theorem keys_mark (N : ℕ) : (each N fun _ => mark.keygen) = pure fun _ => ((), ()) := each_pure _

theorem first_nonempty : first.corruptᶜ.Nonempty := ⟨0, by simp [first]⟩

theorem accepts_mark {N : ℕ} (T : ℕ) (pk : Fin N → Unit) (m : Bytes) (σ : Fin N → Option Bool) :
    accepts mark T pk m σ = pure (T ≤ #{i | σ i = some true}) := by
  have e : (fun i => (σ i).elim (pure False) (mark.verify (pk i) m)) = fun i => (pure (σ i = some true) : Game Prop) := by
    funext i; cases σ i <;> simp
  rw [accepts, e, each_pure]
  exact congrArg (fun n => (pure (T ≤ n) : Game Prop)) (congrArg card (Finset.ext fun i => by simp))

theorem adv_first (i : Fin 2) : adv mark (toStock mark false first i) = if i = 0 then 1 else 0 := by
  simp only [adv, toStock, serve_seq, ev_bind, ev_pure]
  show ev (pure (_, [])) _ = _
  rw [ev_pure]
  show ev (pure (_, [])) _ = _
  rw [ev_pure]
  show ev (pure (_, [])) _ = _
  rw [ev_pure]
  by_cases h : i = 0 <;> simp [h]

/-- At `N - f = 2` the forger wins surely and the reduction that guesses forges with chance one half. -/
theorem factor_reached : Env.closed.Pr (game mark 1 (1 - #first.corrupt) first) = 1 ∧
    mark.euf Env.closed (guess mark false first first_nonempty) = 1 / 2 := by
  constructor
  · rw [Pr_eq, game, keys_mark, ev_bind, ev_pure, ev_bind]
    show (ev (pure (_, [])) _).toReal = 1
    rw [ev_pure]
    simp only [accepts_mark, ev_bind, ev_pure]
    rw [ind_pos]
    · simp
    · exact ⟨card_pos.2 ⟨0, by simp⟩, by simp [first]⟩
  · have h := adv_guess mark false first first_nonempty
    have c : first.corruptᶜ = univ := by simp [first]
    simp only [adv_first] at h
    rw [show #first.corruptᶜ = 2 by rw [c]; rfl, show (∑ i ∈ first.corruptᶜ, if i = 0 then (1 : ℝ≥0∞) else 0) = 1 by
      rw [c]; simp] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_mul] at h'
    rw [euf_eq]
    norm_num at h' ⊢
    linarith

/-- With one more honest party allowed, the forger wins surely and no reduction forges. -/
theorem count_needed : Env.closed.Pr (game mark 1 (1 - #echo.corrupt + 1) echo) = 1 ∧
    ∑ i ∈ echo.corruptᶜ, mark.euf Env.closed (toStock mark false echo i) = 0 := by
  constructor
  · rw [Pr_eq, game, keys_mark, ev_bind, ev_pure, ev_bind]
    simp only [echo, serve_seq, serve_call, answer, notMem_empty, if_false, ev_bind, ev_map, ev_pure]
    show (ev (pure (_, _)) _).toReal = 1
    rw [ev_pure]
    simp only [accepts_mark, ev_pure]
    rw [ind_pos]
    · simp
    · exact ⟨card_pos.2 ⟨0, by simp⟩, (card_le_univ _).trans_lt (by simp)⟩
  · refine sum_eq_zero fun i _ => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [euf_eq]
    simp only [adv, toStock, echo, serve_seq, ev_bind, ev_map, ev_pure, via_bind, via_call, relay,
      notMem_empty, if_false, if_true, serve_call, SigScheme.oracle, via_pure]
    show (ev (pure (_, _)) _).toReal = 0
    rw [ev_pure]
    show (ev (pure (_, _)) _).toReal = 0
    rw [ev_pure]
    show (ev (pure (_, _)) _).toReal = 0
    rw [ev_pure]
    simp

end LowerBounds.Generic.Count
