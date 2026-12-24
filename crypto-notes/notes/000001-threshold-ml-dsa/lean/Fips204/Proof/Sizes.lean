import Fips204.Statement.Sizes
import Fips204.Proof.Derived.Size
import Fips204.Proof.Claims
/-! # The terms of the losses at every admitted bound -/
noncomputable section
namespace Fips204.Sizes
open Finset Common Common.Ladder Fips204.Count
open scoped ENNReal
set_option exponentiation.threshold 1000
variable {G : Bytes → ℕ → Fin 256} {b : Bound}

theorem keyFails_above (hb : b.Admitted) : keyFails b ≤ 11 / 2 ^ 256 := by
  have h := keyFails_le b
  have e := (Count.boundedExact ml65 (.inr (.inl rfl)) b 1024 [] hb.2.2.1).1
  have r := ((Count.rare.2.2.2 b.bounded hb.1.2.1).1)
  have e' : boundedOn ml65 b 1024 [] none ≤ 1 / 2 ^ 256 := by
    rw [e]; convert r using 2
    funext _; rfl
  have t : ENNReal.ofReal (keyFails b) ≤ ENNReal.ofReal (11 / 2 ^ 256) := by
    refine h.trans ((show 11 * boundedOn ml65 b 1024 [] none ≤ 11 * (1 / 2 ^ 256) by gcongr).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp [div_eq_mul_inv]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 t
theorem ballFails_above (hb : b.Admitted) : ballFails b ≤ 1 / 2 ^ 340 := by
  rw [ballFails_eq]
  have l : 221 ≤ b.ball := hb.1.1
  have e := (Count.ballExact ml65 (.inr (.inl rfl)) b 1024 [] (by omega) (hb.2.1.trans (by omega))).1
  have e' : ballOn ml65 b 1024 [] none ≤ 1 / 2 ^ 340 := by rw [e]; exact (Count.rare.1 b.ball l).2.1
  calc (ballOn ml65 b 1024 [] none).toReal ≤ ((1 : ℝ≥0∞) / 2 ^ 340).toReal := ENNReal.toReal_mono (by simp) e'
    _ = 1 / 2 ^ 340 := by simp
theorem matrixFails_above (hb : Bound.least.Le b) : matrixFails G b ≤ matrixFails G Bound.least := by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) ((unif Rho).toOuterMeasure.mono fun rho h => ?_)
  · rw [PMF.toOuterMeasure_apply, ← (unif Rho).tsum_coe]
    exact ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x
  · cases e : expandA ml65 ⟨fun _ _ => 0, G⟩ Bound.least (List.ofFn rho) with
    | none => exact e
    | some A => exact absurd ((expandA_keeps _ _ _ hb _ e).symm.trans h) (Option.some_ne_none _)
theorem loss_above {qH qS : ℕ} (hb : b.Admitted) (hH : qH ≤ 2 ^ 128) (hS : qS ≤ 2 ^ 64) :
    loss G b qH qS b.tries ≤ matrixFails G b + 7 / 2 ^ 129 := by
  have hk := keyFails_above hb
  have hf := ballFails_above hb
  have b0 : 0 ≤ ballFails b := ENNReal.toReal_nonneg
  have H : (qH : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hH
  have S : (qS : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hS
  have T : (b.tries : ℝ) ≤ 13107 := by exact_mod_cast hb.2.2.2
  rw [loss]
  have t : (11 : ℝ) / 2 ^ 256 + (2 ^ 64) ^ 2 / 2 ^ 256 + ((2 ^ 64) * 13107 + 2 ^ 128 + 1) * (1 / 2 ^ 340) +
      (2 ^ 128 + 2 ^ 64 + 1) * (2 / 2 ^ 256 + (11 + 2 ^ 64) / 2 ^ 512) ≤ 7 / 2 ^ 129 := by norm_num
  calc _ ≤ matrixFails G b + 11 / 2 ^ 256 + (2 ^ 64) ^ 2 / 2 ^ 256 + ((2 ^ 64) * 13107 + 2 ^ 128 + 1) * (1 / 2 ^ 340) +
        (2 ^ 128 + 2 ^ 64 + 1) * (2 / 2 ^ 256 + (11 + 2 ^ 64) / 2 ^ 512) := by gcongr
    _ ≤ _ := by linarith
theorem tiny : (1 : ℝ) / 2 ^ 6142 ≤ 1 / 2 ^ 900 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
theorem stockLoss_above {L qH qS : ℕ} (hL : L ≤ 13107) (hH : qH ≤ 2 ^ 128) (hS : qS ≤ 2 ^ 64) :
    stockLoss L qH qS - 1 / 2 ^ 395 ≤ 1 / 2 ^ 255 := by
  have H : (qH : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hH
  have S : (qS : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hS
  have T : (L : ℝ) ≤ 13107 := by exact_mod_cast hL
  have e := tiny
  simp only [stockLoss]
  rw [div_eq_mul_one_div _ ((2 : ℝ) ^ 6142)]
  have e0 : (0 : ℝ) ≤ 1 / 2 ^ 6142 := by positivity
  generalize (1 : ℝ) / 2 ^ 6142 = ε at e e0
  have t : 2 * (13107 * 2 ^ 64) * (2 ^ 128 + (2 * 13107 + 2) * 2 ^ 64 + 4) * ((1 : ℝ) / 2 ^ 900) +
      (2 ^ 128 + (2 * 13107 + 2) * 2 ^ 64 + 4) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 255 := by norm_num
  have u : 2 * ((L : ℝ) * qS) * (qH + (2 * L + 2) * qS + 4) * ε + (qH + (2 * L + 2) * qS + 4) ^ 2 / 2 ^ 512 ≤
      2 * (13107 * 2 ^ 64) * (2 ^ 128 + (2 * 13107 + 2) * 2 ^ 64 + 4) * ((1 : ℝ) / 2 ^ 900) +
      (2 ^ 128 + (2 * 13107 + 2) * 2 ^ 64 + 4) ^ 2 / 2 ^ 512 := by gcongr
  linarith
theorem lossSizeAbove : LossSizeAbove := fun G b qH qS hb hH hS => by
  have l := loss_above (G := G) hb hH hS
  have s := stockLoss_above hb.2.2.2 hH hS
  have t : (7 : ℝ) / 2 ^ 129 + 1 / 2 ^ 255 ≤ 1 / 2 ^ 126 := by norm_num
  have u : (0 : ℝ) ≤ 1 / 2 ^ 255 := by positivity
  exact ⟨by linarith, by linarith, matrixFails_above hb.1⟩

theorem root {x y : ℝ} (hy : 0 ≤ y) (e : x ≤ y ^ 2) : √x ≤ y := Real.sqrt_le_iff.2 ⟨hy, e⟩
variable {q d h N : ℕ}
/-- The inner term, up to 2^192 for depth times queries. -/
theorem inner_above (hb : b.Admitted) (hq : d * q ≤ 2 ^ 192) (hh : h ≤ 2 ^ 128) (hN : N ≤ 2 ^ 64) :
    inner G b q d h N ≤ matrixFails G b + 5 / 2 ^ 129 := by
  have hk := keyFails_above hb
  have hf := ballFails_above hb
  have b0 : 0 ≤ ballFails b := ENNReal.toReal_nonneg
  have Q : (d : ℝ) * q ≤ 2 ^ 192 := by exact_mod_cast hq
  have H : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
  have S : (N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
  have T : (b.tries : ℝ) ≤ 13107 := by exact_mod_cast hb.2.2.2
  have r3 : √(((N : ℝ) * (2 * b.tries + 1) + 5 + h) * ballFails b) ≤ 1 / 2 ^ 100 := root (by positivity)
    ((by gcongr : _ ≤ ((2 : ℝ) ^ 64 * (2 * 13107 + 1) + 5 + 2 ^ 128) * (1 / 2 ^ 340)).trans (by norm_num))
  have r4 : √((d : ℝ) * q * ballFails b) ≤ 1 / 2 ^ 74 :=
    root (by positivity) ((by gcongr : _ ≤ (2 : ℝ) ^ 192 * (1 / 2 ^ 340)).trans (by norm_num))
  rw [inner]
  have t : (11 : ℝ) / 2 ^ 256 + (2 ^ 64) ^ 2 / 2 ^ 256 + (2 ^ 64 + 1) * 2 ^ 64 / 2 ^ 512 +
      (2 ^ 64 + 2 + 2 ^ 128) * (1 / 2 ^ 256 + (2 ^ 64 + 1) / 2 ^ 512) + (1 / 2 ^ 100 + 2 * (1 / 2 ^ 74)) ^ 2 ≤ 5 / 2 ^ 129 := by
    norm_num
  calc _ ≤ matrixFails G b + 11 / 2 ^ 256 + (2 ^ 64) ^ 2 / 2 ^ 256 + (2 ^ 64 + 1) * 2 ^ 64 / 2 ^ 512 +
      (2 ^ 64 + 2 + 2 ^ 128) * (1 / 2 ^ 256 + (2 ^ 64 + 1) / 2 ^ 512) + (1 / 2 ^ 100 + 2 * (1 / 2 ^ 74)) ^ 2 := by gcongr
    _ ≤ _ := by linarith
/-- The second part of the outer term, up to 2^192 for depth times queries. -/
theorem outer_above (hq : d * q ≤ 2 ^ 192) (hN : N ≤ 2 ^ 64) : outer q d N ≤ 2 * √(d * q / 2 ^ 256) + 3 / 2 ^ 128 := by
  have Q : (d : ℝ) * q ≤ 2 ^ 192 := by exact_mod_cast hq
  have S : (N : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
  have r2 : √((d : ℝ) * q * (N + 1) / 2 ^ 512) ≤ 3 / 2 ^ 129 :=
    root (by positivity) ((by gcongr : _ ≤ (2 : ℝ) ^ 192 * (2 ^ 64 + 1) / 2 ^ 512).trans (by norm_num))
  rw [outer]
  have : (2 : ℝ) * (3 / 2 ^ 129) = 3 / 2 ^ 128 := by norm_num
  linarith
theorem seed_le {k : ℕ} (hq : d * q ≤ 2 ^ (2 * k)) : √((d : ℝ) * q / 2 ^ 256) ≤ 2 ^ k / 2 ^ 128 := by
  have Q : (d : ℝ) * q ≤ 2 ^ (2 * k) := by exact_mod_cast hq
  refine root (by positivity) ?_
  rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  gcongr
theorem quantumSizeAbove : QuantumSizeAbove := fun G b q d h N hb hq hh hN => by
  have hq' : d * q ≤ 2 ^ 192 := hq.trans (by norm_num)
  have i := inner_above (G := G) hb hq' hh hN
  have o := outer_above hq' hN
  have s := seed_le (k := 64) hq
  have t : (5 : ℝ) / 2 ^ 129 ≤ 1 / 2 ^ 126 := by norm_num
  have u : (2 : ℝ) * (2 ^ 64 / 2 ^ 128) + 3 / 2 ^ 128 ≤ 1 / 2 ^ 62 := by norm_num
  exact ⟨by linarith, by linarith⟩
theorem admits : Admits := by
  refine ⟨?_, ?_, fun n hn => ?_⟩ <;> simp only [Bound.Admitted, Bound.Le, Bound.least] <;> omega
end Fips204.Sizes
