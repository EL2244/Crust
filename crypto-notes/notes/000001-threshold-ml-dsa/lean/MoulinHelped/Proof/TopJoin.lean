import Common.Hops.Proof.LawVal
import MoulinHelped.Model.Steps
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
namespace MoulinHelped
set_option exponentiation.threshold 400
open Classical Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem opens_of (stops : CheckSound) (redraws : Redraws) : EarlyOpenings := by
  intro G α ρ U pay A s ok hρ hU
  have up (k : ℕ) : worth ρ (mode' ρ U true (·.redraw ρ) 0) pay A s ≤ worth ρ (mode' ρ U true (·.redraw ρ) k) pay A s := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (redraws G α ρ U pay A s ok hρ hU k)
  exact (stops G α ρ U pay A s ok hρ hU _).trans (add_le_add (up _) le_rfl)

theorem outer_verdict {G} (onMu : Bool) : Outer (G := G) (adversaryWins onMu) := by
  intro a s runs
  cases a <;> rfl

theorem host_holds : OraclesForwarded := fun _ _ _ _ _ => rfl

theorem terms_le (nb : ℕ) : (((nb : ℝ≥0∞) / 2 ^ 335 + nb / 2 ^ 169) + nb * ENNReal.ofReal (2 ^ (-329.2 : ℝ))).toReal ≤
    (nb : ℝ) / 2 ^ 329 + nb / 2 ^ 169 := by
  have h5 : (2 : ℝ) ^ (-329.2 : ℝ) = 2 ^ (-329 : ℝ) * 2 ^ (-0.2 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hs : (2 : ℝ) ^ (-0.2 : ℝ) ≤ 63 / 64 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hp : (2 : ℝ) ^ (-329 : ℝ) = 1 / 2 ^ 329 := by
    rw [Real.rpow_neg (by norm_num), show ((329 : ℝ)) = ((329 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have n0 : (0 : ℝ) ≤ nb := Nat.cast_nonneg _
  have e0 : (0 : ℝ) ≤ 2 ^ (-329.2 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have t (k : ℕ) : (nb : ℝ≥0∞) / 2 ^ k ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨t _, t _⟩) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top),
    ENNReal.toReal_add (t _) (t _), ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal e0, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofNat, h5, hp]
  have a : (nb : ℝ) / 2 ^ 335 ≤ nb / 2 ^ 329 * (1 / 64) := by
    rw [div_mul_div_comm, mul_one]; exact div_le_div_of_nonneg_left n0 (by positivity) (by norm_num)
  have b : (nb : ℝ) * (1 / 2 ^ 329 * 2 ^ (-0.2 : ℝ)) ≤ nb / 2 ^ 329 * (63 / 64) := by
    rw [← mul_assoc, mul_one_div]; exact mul_le_mul_of_nonneg_left hs (by positivity)
  linarith

theorem simulated_of (engine : EarlyOpeningsForPrograms) (ends : Ends) (upper : Simulation) : Simulated := by
  intro G A ok
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set d : ℝ≥0∞ := ((G.maxRuns : ℝ≥0∞) / 2 ^ 335 + G.maxRuns / 2 ^ 169) + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((game (adversaryWins true)).play A) true ≤
      ENNReal.ofReal (samplerFactor G) * fixed g ((idealGame G.caps).play ((simulator G).run A)) true +
        fixed g (pure false : X Bool) true + d := by
    obtain ⟨hU, he⟩ := ends G Win g (adversaryWins true) A ok (outer_verdict true)
    rw [he]
    refine (engine G Win (later G g) (paid g (adversaryWins true)) (A ()) _ ok hU).trans
      ((add_le_add (upper G g A ok) le_rfl).trans (le_of_eq ?_))
    rw [fixed_pure, PMF.pure_apply, if_neg (by decide), hd]
    ring
  have l := lazy_le Ora.law _ _ _ _ d fix
  rw [chance_eq, chance_eq]
  have r0 : 0 ≤ samplerFactor G := (Real.exp_pos _).le
  have lf : lazy Ora.law (pure false : X Bool) (fun _ => none) true = 0 := by
    rw [show (pure false : X Bool) = .ret false from rfl, lazy_ret, PMF.pure_apply, if_neg (by decide)]
  rw [lf, add_zero] at l
  have dt : d ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity),
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)⟩,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩
  have m := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := samplerFactor G)) (PMF.apply_ne_top (lazy Ora.law
    ((idealGame G.caps).play ((simulator G).run A)) fun _ => none) true)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨m, dt⟩) l
  rw [ENNReal.toReal_add m dt, ENNReal.toReal_mul, ENNReal.toReal_ofReal r0] at this
  refine this.trans ?_
  rw [add_comm]
  exact add_le_add (terms_le G.maxRuns) le_rfl
end MoulinHelped
