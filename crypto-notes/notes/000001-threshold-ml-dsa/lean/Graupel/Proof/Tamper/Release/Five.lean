import Graupel.Proof.Release.Sums
import Graupel.Proof.Tamper.Five
import Graupel.Proof.Tamper.Release.Plan
open Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation: the noisy sums as requests, for a caller that is shown the keys -/
noncomputable section
namespace Graupel.Tamper.Release
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
open Graupel.Proof.Up.Held (Ends)
open Graupel.Proof.Sign (Top)
open Graupel.Release (shown first_shown fix_showing asksPart asks_eq)
namespace Five
variable {α D : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (C : Sign.Caps) (H : ℕ) (v : Ends E α)
  (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E)
/-- The noisy sums, with the move on the dealer's keys. -/
abbrev sums := late (Graupel.Release.asks R C H v) Up.Held.Call.isOra any false fun (d : D) s => pure (pass d s.1, low d s.1, s.2)
theorem chance_sums (law B) : (floods (Top.dist E) R.most H law).chance ((sums R C H v pass low).run B) =
    Game.chance (late ((Graupel.Release.asks R C H v).comp (floods (Top.dist E) R.most H law)) Up.Held.Call.isOra any false
      fun d s => pure (pass d s.1.1, (low d s.1.1, s.1.2), s.2)) B :=
  chance_box _ (floods (Top.dist E) R.most H law) (fun b _ => b) (fun _ _ => rfl) (fun _ => rfl) _ B
theorem five_le (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) {e : ℝ} (pos : 0 ≤ e)
    (rare : chance (Two.Actual.keys E) (fun κ => ∃ d, pass d κ ∧ ¬ R.Exact (low d κ)) ≤ .ofReal e) (B) :
    (game (Graupel.Release.held R C H v) Up.Held.Call.isOra fun d s => (pass d s.1, low d s.1, s.2)).chance B ≤
      (floods (Top.dist E) R.most H SumRequest.real).chance ((sums R C H v pass low).run B) + e := by
  have := @Up.Sums.top_countable E
  rw [chance_sums]
  refine (late_compare (ν := Top.dist E) (.self (Graupel.Release.held R C H v)) (asksPart R C H SumRequest.real v) B
    ((fun κ => decide (∃ d, pass d κ ∧ ¬ R.Exact (low d κ))) <$> start E) (fun g => shown ((Up.Held.held R C H v).fix g) (·.1))
    (fun g => shown (flooded C R H SumRequest.real g v) (·.1.1)) (fun g => fix_showing (Up.Held.held R C H v) (·.1) g)
    (fun _ => asks_eq ..) (fun _ d s => (pass d s.1, low d s.1, s.2))
    (floodMove R C H v pass low _) (fun _ => .rfl) (fun _ => .rfl) fun g => ?_).trans (add_le_add_right ?_ _)
  · rw [fixed_map, map_true]
    refine ((first_shown ..).trans (held_first ..)).trans_le (le_of_le_of_eq ?_
      (congrArg (· + _) ((first_shown ..).trans (flooded_first ..)).symm))
    rw [← Hyb.avg_add]
    refine Hyb.avg_mono _ fun κ => ?_
    by_cases bad : ∃ d, pass d κ ∧ ¬ R.Exact (low d κ)
    · refine (since_le_one (fun _ _ => PMF.coe_le_one _ _) _).trans ?_
      simp [bad, indB]
    refine le_trans (early_all (M := shown ((Up.Held.held R C H v).fix g) (·.1))
      (M' := shown (flooded C R H SumRequest.real g v) (·.1.1)) (fun x F F' hx le => ?_) (fun d q h => ⟨h, ?_⟩) _) le_self_add
    · rcases x with _ | ⟨z | _ | _ | _ | _, r, off⟩ | _ <;> try cases hx
      exact ((held_host ..).trans ((val_sum ..).trans (val_ora reads_still ..))).trans_le ((le _).trans_eq (flooded_ora ..).symm)
    · exact held_le H g v fitted listed fits cap (not_not.1 fun n => bad ⟨d, h, n⟩) q
  · refine ENNReal.toReal_le_of_le_ofReal pos (le_of_eq_of_le ?_ rare)
    rw [lazy_map, chance, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1; ext κ; simp
end Five
theorem hop5 : Hop5 := fun _ _ _ _ _ fits _ pos rare B => Five.five_le _ _ _ _ _ _ fits le_rfl pos rare B
end Graupel.Tamper.Release
