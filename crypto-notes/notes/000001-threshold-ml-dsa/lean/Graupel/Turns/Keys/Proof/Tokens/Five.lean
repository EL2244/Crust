import Graupel.Proof.IdealKeygen.Ranged
import Graupel.Proof.IdealKeygen.Waits
import Graupel.Turns.Keys.Proof.Tokens.Plan
import Graupel.Turns.Whole.Proof.Pass.Sums
open Common.Hop Graupel.Proof Graupel.Proof.Up
/-! # After key generation, Graupel with tokens: the bounds on phases, and the noisy sums as requests -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Sign (Top)
open Graupel.Proof.Two Graupel.Proof.Two.Up.Tokens.Held
open Graupel.Release (shown first_shown fix_showing)
open Graupel.Tamper (Change any early_all)
open Graupel.IdealKeygen (chance_boxed' twice_compare worth_mapped ahead_all ahead_le_one)

theorem ranged : Ranged := fun E Z o C ε pos right => by
  cases o
  swap; · exact IdealKeygen.ranged E (Z.f + 1) Z.N C ε pos right
  refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_) (Tamper.ranged E (Z.f + 1) Z.N C ε pos right)
  rintro κ ⟨c, κ', m, h⟩
  obtain ⟨k, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  cases (PMF.mem_support_pure_iff ..).1 m'
  exact h
section
variable {α D D₀ : Type} {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) {C : Sign.Caps} (H : ℕ) (v : Up.Held.Ends E α)
  (pass : D → Up.Keys E → Bool) (low : D → Up.Keys E → Up.Keys E) (μ : D₀ → Up.Keys E → PMF (Up.Keys E))
theorem flooded_ora (law g z r off κ c F) : avg ((flooded C R H law g v).host (.sum (.ora z) r off) ((κ, Up.Tokens.Held.State.start), c)) F =
    F (g z, (κ, Up.Tokens.Held.State.start), c) :=
  (flooded_host ..).trans ((val_sum ..).trans (Up.Tokens.val_ora (Up.Held.reads_up R.most g H law) ..))
theorem five_le (fits : Fits R) (cap : C.tries ≤ 2 ^ 60) {e : ℝ} (pos : 0 ≤ e)
    (rare : Graupel.chance (Two.Actual.keys E) (fun κ => ∃ c, ∃ k ∈ (μ c κ).support, ∃ d, pass d k ∧ ¬ R.Exact (low d k)) ≤ .ofReal e) (B) :
    let L := Whole.Pass.held R C H v; let L' := Whole.Pass.asks R C H v
    Game.chance (IdealKeygen.keyed pass low μ (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Call.isOra id id fun _ _ s => s) B ≤
      (floods (Top.dist E) R.most H SumRequest.real).chance ((IdealKeygen.keyed pass low μ (ν := L'.ν) (f := L'.first) (h := L'.host) (l := L'.last)
        Call.isOra id id fun _ _ s => s).run B) + e := by
  intro L L'
  have := @Up.Sums.top_countable E
  refine le_of_le_of_eq ?_ (congrArg (· + e) (chance_boxed' (no := any) L' (floods (Top.dist E) R.most H SumRequest.real) (fun b _ => b)
    (fun _ _ => rfl) (fun _ => rfl) (fun d s => (pass d s.1, low d s.1, s.2)) id (fun c _ s => μ c s.1) (fun κ s => (κ, κ, s.2)) B).symm)
  refine le_trans (b := _ + (lazy (Top.dist E) ((fun κ => decide (∃ c, ∃ k ∈ (μ c κ).support, ∃ d, pass d k ∧ ¬ R.Exact (low d k))) <$>
    Two.Up.start E) (fun _ => none) true).toReal) ?_ (add_le_add_right ?_ _)
  refine twice_compare (ν := Top.dist E) B
    ((fun κ => decide (∃ c, ∃ k ∈ (μ c κ).support, ∃ d, pass d k ∧ ¬ R.Exact (low d k))) <$> Two.Up.start E)
    _ _ (Δ := L) (Δ' := L'.comp (floods (Top.dist E) R.most H SumRequest.real)) (.self L) (Whole.Pass.asksPart R C H SumRequest.real v)
    (fun g => worth_mapped (M := shown ((Up.Tokens.Held.held R C H v).fix g) (·.1)) (fix_showing (Up.Tokens.Held.held R C H v) (·.1) g) rfl
      (fun d s => (pass d s.1, low d s.1, s.2)) _ _ _ .rfl .rfl .rfl .rfl B)
    (fun g => worth_mapped (M := shown (flooded C R H SumRequest.real g v) (·.1.1)) (Whole.Pass.asks_eq ..) rfl
      (fun d s => (pass d s.1.1, (low d s.1.1, s.1.2), s.2)) _ _ _ .rfl .rfl .rfl .rfl B) fun g => ?_
  · rw [fixed_map, map_true]
    refine ((first_shown ..).trans (held_first ..)).trans_le (le_of_le_of_eq ?_
      (congrArg (· + _) ((first_shown ..).trans (flooded_first ..)).symm))
    rw [← Hyb.avg_add]
    refine Hyb.avg_mono _ fun κ => ?_
    by_cases bad : ∃ c, ∃ k ∈ (μ c κ).support, ∃ d, pass d k ∧ ¬ R.Exact (low d k)
    · refine (ahead_le_one (fun _ _ => PMF.coe_le_one _ _) _).trans ?_
      rw [decide_eq_true bad]; exact le_add_self
    refine le_trans (ahead_all (M := shown ((Up.Tokens.Held.held R C H v).fix g) (·.1))
      (M' := shown (flooded C R H SumRequest.real g v) (·.1.1)) (fun x F F' hx le => ?_) (fun _ => rfl) (fun c k m => ⟨rfl, fun q => ?_⟩) _)
      le_self_add
    swap
    refine early_all (M := shown ((Up.Tokens.Held.held R C H v).fix g) (·.1)) (M' := shown (flooded C R H SumRequest.real g v) (·.1.1))
      (fun x F F' hx le => ?_) (fun d q h => ⟨h, ?_⟩) _
    swap; · exact held_le H g v fits cap (not_not.1 fun n => bad ⟨c, k, m, d, h, n⟩) q
    all_goals
      rcases x with _ | ⟨z | _ | _ | _ | _ | _ | _, r, off⟩ | _ <;> try cases hx
      exact ((held_host ..).trans ((val_sum ..).trans (Up.Tokens.val_ora reads_still ..))).trans_le ((le _).trans_eq (flooded_ora ..).symm)
  · refine ENNReal.toReal_le_of_le_ofReal pos (le_of_eq_of_le ?_ rare)
    rw [lazy_map, Graupel.chance, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1; ext κ; simp
end
theorem hop5 : Hop5 := fun E _ Z o C fits _ pos rare B => five_le (C := caps) (rosters E Z C) 0 Graupel.Release.given Change.passes
  Change.low (low o) fits le_rfl pos rare B
end Graupel.Turns.Keys.WithTokens
