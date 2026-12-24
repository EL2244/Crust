import Graupel.Proof.GRunGame
import Graupel.Proof.GammaPlaces
open Common.Hop Common.Hop.Key
noncomputable section
namespace Graupel.Proof.Gamma
open Classical Function Common
open Graupel.Proof.Games
open Graupel.Proof.Games.Lifted (fixed_bind fixed_map fixed_sample)
open Common.Hop (val)
open Graupel.Proof.Figures (coin)
open Common.Hop (val_ret val_draw val_ask)
open Graupel.Proof.Sign (Engine flags)
open Graupel.Rejection (slope)
open scoped ENNReal
variable (E : Engine) (N : ℕ)

abbrev Caller := Prog Challenge (fun _ => Option (Fin P4 × Bool)) Bool
def host (c : Challenge) (s : (Fin 128 → ℝ) × ℕ) : PMF (Option (Fin P4 × Bool) × (Fin 128 → ℝ) × ℕ) :=
  if s.2 < N ∧ GoodChallenge c then (E.flag s.1 c).map fun v => (some v, s.1, s.2 + 1) else .pure (none, s)
def worth (P : Caller) (r : Fin 128 → ℝ) (n : ℕ) : ℝ≥0∞ := val (host E N) (fun b _ => indB b) P (r, n)
theorem flags_eq (law B) : (flags E law N).chance B = (avg law fun r => worth E N (B ()) r 0).toReal := by
  refine (chance_on ..).trans (congrArg _ ?_)
  rw [Run.lazy_empty, play, Lifted.fixed_bind, bind_true, Lifted.fixed_map, fixed_sample, Key.avg_map]
  refine congrArg _ (funext fun r => (fixed_run _ _ (fun b _ => pure b) _ _).trans ?_)
  refine congrArg₂ (val · · (B ()) (r, 0)) (funext fun c => funext fun s => ?_) (funext fun b => funext fun _ => ?_)
  · simp only [host]
    split_ifs
    · rw [Lifted.fixed_map, fixed_sample]
    · rfl
  · show (PMF.pure b : PMF Bool) true = _
    cases b <;> simp [indB]
def shows (c : Challenge) (l : Fin P4) (b : Bool) (r : Fin 128 → ℝ) : ℝ≥0∞ :=
  coin (E.g l * Real.exp (-Rejection.slope * ∑ k, autocorrelation c k * r k)) b
variable {E N}
theorem worth_ret (b r n) : worth E N (.ret b) r n = indB b := val_ret ..
theorem worth_draw {β : Type} (q : PMF β) (k r n) : worth E N (.draw q k) r n = avg q fun b => worth E N (k b) r n := val_draw ..
theorem worth_skip {c n} (h : ¬ (n < N ∧ GoodChallenge c)) (k r) : worth E N (.ask c k) r n = worth E N (k none) r n := by
  rw [worth, val_ask, host, if_neg h, avg_pure]; rfl
theorem worth_ask {c n} (h : n < N ∧ GoodChallenge c) (k r) : worth E N (.ask c k) r n =
    avg E.P0 fun l => ∑' b, shows E c l b r * worth E N (k (some (l, b))) r (n + 1) := by
  rw [worth, val_ask, host, if_pos h, Key.avg_map, Engine.flag, avg_bind']
  exact congrArg _ (funext fun l => Key.avg_map ..)
theorem worth_le_one (P r n) : worth E N P r n ≤ 1 := by
  induction P generalizing n with
  | ret b => rw [worth_ret]; cases b <;> simp [indB]
  | draw q k ih => rw [worth_draw]; exact (avg_mono _ fun b => ih b n).trans (Key.avg_const ..).le
  | ask c k ih =>
    by_cases h : n < N ∧ GoodChallenge c
    · rw [worth_ask h]
      exact (avg_mono _ fun l => (avg_mono (coin _) fun b => ih _ _).trans (Key.avg_const ..).le).trans (Key.avg_const ..).le
    · rw [worth_skip h]; exact ih ..
theorem mean_ne_top (law : PMF (Fin 128 → ℝ)) (P n) : avg law (fun r => worth E N P r n) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_mono _ fun _ => worth_le_one ..).trans (Key.avg_const ..).le)
theorem mean_ask {c n} (h : n < N ∧ GoodChallenge c) (k) (μ : PMF (Fin 128 → ℝ)) (w : (Fin 128 → ℝ) → ℝ≥0∞) :
    avg μ (fun r => w r * worth E N (.ask c k) r n) =
      avg E.P0 fun l => ∑' b, avg μ fun r => w r * shows E c l b r * worth E N (k (some (l, b))) r (n + 1) := by
  simp only [worth_ask h, ← avg_scale]
  rw [avg_comm]
  refine congrArg _ (funext fun l => ?_)
  simp only [avg, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem adapt (μ ν : PMF (Fin 128 → ℝ)) (F : ℝ≥0∞) (Good : ℕ → ((Fin 128 → ℝ) → ℝ≥0∞) → Prop)
    (last : ∀ n w, n ≤ N → Good n w → avg μ w ≤ F * avg ν w)
    (step : ∀ n w c l b, GoodChallenge c → Good n w → Good (n + 1) fun r => w r * shows E c l b r) (P : Caller) :
    ∀ n w, n ≤ N → Good n w → avg μ (fun r => w r * worth E N P r n) ≤ F * avg ν fun r => w r * worth E N P r n := by
  induction P with
  | ret b =>
    intro n w hn hw
    cases b
    · simp only [worth_ret, indB, Bool.false_eq_true, if_false, mul_zero, Key.avg_const, le_refl]
    · simpa only [worth_ret, indB, if_true, mul_one] using last n w hn hw
  | draw q k ih =>
    intro n w hn hw
    have e (μ) : avg μ (fun r => w r * worth E N (.draw q k) r n) = avg q fun b => avg μ fun r => w r * worth E N (k b) r n := by
      simp only [worth_draw, ← avg_scale]; exact avg_comm ..
    rw [e, e, ← avg_scale]
    exact avg_mono _ fun b => ih b n w hn hw
  | ask c k ih =>
    intro n w hn hw
    by_cases h : n < N ∧ GoodChallenge c
    · rw [mean_ask h, mean_ask h, ← avg_scale]
      refine avg_mono _ fun l => ?_
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun b => ih _ _ _ h.1 (step n w c l b h.2 hw)
    · simp only [worth_skip h]; exact ih _ n w hn hw
end Graupel.Proof.Gamma
