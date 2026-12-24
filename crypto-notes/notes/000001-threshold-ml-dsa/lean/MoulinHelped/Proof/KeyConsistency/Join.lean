import Common.Hops.Proof.LawVal
import Moulin.Proof.Signer.Whole.KeyTable
import MoulinHelped.Proof.KeyConsistency.Plan
open Common.Hop
noncomputable section
namespace MoulinHelped
set_option exponentiation.threshold 400
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal

theorem broken_outer (G : Setup) : Outer (inconsistent (G := G)) := fun _ _ _ => rfl

theorem fixed_broken_le (engine : EarlyOpeningsForPrograms) (ends : Ends) (above : KeyAbove) (G : Setup) (A : Adversary G Unit) (ok : G.Ok)
    (g : Oracles) (h : G.maxKeys = 0 ∨ Up.Good g) : fixed g ((game inconsistent).play A) true ≤
      (G.maxRuns / 2 ^ 336 + G.maxKeys * (3 / 2 ^ 148)) + G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ)) := by
  obtain ⟨uok, e⟩ := ends G Unit g inconsistent A ok (broken_outer G)
  rw [e]
  exact (engine G Unit (later G g) (paid g inconsistent) (A ()) (GameState.init.2, false) ok uok).trans
    (add_le_add (above G g A ok h) le_rfl)

theorem half_le : (2 : ℝ) ^ (-329.2 : ℝ) ≤ 7 / 8 * (1 / 2 ^ 329) := by
  have e : (2 : ℝ) ^ (-329.2 : ℝ) = 2 ^ (0.8 : ℝ) / 2 ^ 330 := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub two_pos]; norm_num
  have b : (2 : ℝ) ^ (0.8 : ℝ) ≤ 1.75 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (0.8 : ℝ)), ← Real.rpow_mul (by norm_num),
      show (0.8 : ℝ) * (5 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [e]
  calc (2 : ℝ) ^ (0.8 : ℝ) / 2 ^ 330 ≤ 1.75 / 2 ^ 330 := div_le_div_of_nonneg_right b (by positivity)
    _ = 7 / 8 * (1 / 2 ^ 329) := by norm_num

theorem keyWhole_join (engine : EarlyOpeningsForPrograms) (ends : Ends) (above : KeyAbove) : KeyConsistent := fun G A ok => by
  have e : (game (G := G) inconsistent).chance A = (lazy Ora.law ((game inconsistent).play A) (fun _ => none) true).toReal := by
    have := chance_on Ora.law (pure ((), GameState.init)) (host (mode realHooks fun _ _ _ => pure 0)) (fun a z => inconsistent a z.2) A
    rw [← play_on] at this
    exact this
  set D : ℝ≥0∞ := (G.maxRuns / 2 ^ 336 + G.maxKeys * (3 / 2 ^ 148)) + G.maxRuns * .ofReal (2 ^ (-329.2 : ℝ)) with hD
  have bound : lazy Ora.law ((game inconsistent).play A) (fun _ => none) true ≤ D + (if G.maxKeys = 0 then 0 else 1 / 2 ^ 148) := by
    by_cases z : G.maxKeys = 0
    · have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
      have := lazy_le Ora.law ((game inconsistent).play A) (pure false) (pure false) 0 D fun g =>
        (fixed_broken_le engine ends above G A ok g (.inl z)).trans (by rw [zero_mul, zero_add]; exact le_add_self)
      rw [if_pos z, add_zero]
      refine this.trans (le_of_eq ?_)
      rw [show lazy Ora.law (pure false : X Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply, if_neg nofun]
      simp
    · rw [if_neg z]
      exact Up.rarely _ D fun g good => fixed_broken_le engine ends above G A ok g (.inr good)
  have fin : D + (if G.maxKeys = 0 then 0 else 1 / 2 ^ 148) ≠ ⊤ := by
    split_ifs <;> simp [hD, ENNReal.div_eq_top, ENNReal.mul_eq_top]
  have real := ENNReal.toReal_mono fin bound
  rw [← e] at real
  refine real.trans ?_
  have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
  have h := half_le
  have w : (0 : ℝ) ≤ G.maxRuns / 2 ^ 169 := by positivity
  by_cases z : G.maxKeys = 0
  · simp only [z, if_true, add_zero, hD, Nat.cast_zero, zero_mul, checkError] at real ⊢
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, add_zero,
      zero_div]
    nlinarith
  · have one : (1 : ℝ) ≤ G.maxKeys := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z
    simp only [z, if_false, hD, checkError]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    nlinarith
end MoulinHelped
