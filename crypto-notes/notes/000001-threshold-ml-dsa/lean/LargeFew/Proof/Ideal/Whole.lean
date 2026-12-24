import LargeFew.Proof.Ideal.Vault
import LargeFew.Proof.Ideal.Adapt
import LargeFew.Proof.Ideal.Counts
import Common.Ladder.Main

/-! # The theorem over the ideal steps, from the rules of use -/
noncomputable section
namespace LargeFew.Ideal
open Common Common.KeyOnly Real
open MoulinCores (bits smoothFactor)
open MoulinCores.Join
open LargeTables (loss)

theorem forger_eq {p : Profile} (C Cs Q) (A : Adversary p (Bytes × Sig)) :
    toNma (LargeTables.bare p.makers) (Prod.fst <$> adapted C Cs Q A) = forger C Cs Q A := by
  funext k; rw [forger, adapted, Functor.map_map]
theorem endTerm_nonneg {p : Profile} (C Cs Q) (A : Adversary p (Bytes × Sig)) (h m : ℕ) : 0 ≤ endTerm C Cs Q A h m := by
  have := bits_pos 512
  have : 0 ≤ World.rom.nma65 true (forger C Cs Q A) := ENNReal.toReal_nonneg
  unfold endTerm; positivity
/-- There is a holder, since each attempt has a maker. -/
theorem holders_pos {p : Profile} (ok : p.Ok) : 1 ≤ p.N :=
  (p.maker ⟨∅, 0, ∅, 0, 0, 0, ∅, ∅, ∅⟩ 0 ⟨0, by have := ok.base.sizes.2.2; exact Nat.lt_of_lt_of_le (Nat.succ_pos _) this⟩).pos
theorem power_small {n : ℕ} (hn : n ≤ 258 * 2 ^ 65) : smoothFactor ^ n ≤ exp (1 / 2 ^ 34) := by
  have h : (n : ℝ) ≤ 258 * 2 ^ 65 := by exact_mod_cast hn
  refine (smoothFactor_pow_le n).trans (exp_le_exp.2 ?_)
  calc (n : ℝ) / 2 ^ 108 ≤ 258 * 2 ^ 65 / 2 ^ 108 := by gcongr
    _ ≤ _ := by norm_num
theorem exp_small : exp (1 / 2 ^ 34 : ℝ) ≤ 1.001 := by
  refine (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem unforgeable_of (use : OneUse) (keeps : StepKeeps) : Unforgeable := by
  intro p C Cs Q A h m ok hQ calls
  obtain ⟨c1, c2⟩ := stepCounts p C Cs Q A h m calls
  have v := stepVault p.makers Q (adapted C Cs Q A) h m ok.1.base hQ (fun H k => keeps p C Cs Q A H k ok) (stepTells p C Cs Q A) c1 c2
  rw [forger_eq] at v
  have a := stepAdapt use p C Cs Q A h m ok calls
  have one := holders_pos ok.1
  have big := ok.1.holders
  have s1 := one_le_smoothFactor
  have g1 : smoothFactor ^ ((p.N - 1) * Q) ≤ 1.001 := (power_small (Nat.mul_le_mul (by omega) hQ)).trans exp_small
  have g2 : smoothFactor ^ ((p.N - 1) * Q) * smoothFactor ^ Q ≤ 2 := by
    rw [← pow_add]
    refine ((power_small ?_).trans exp_small).trans (by norm_num)
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul (by omega) hQ
  have g3 : smoothFactor ^ ((p.N - 1) * Q) * smoothFactor ^ (3 * Q) = smoothFactor ^ ((p.N + 2) * Q) := by
    rw [← pow_add, ← add_mul, show p.N - 1 + 3 = p.N + 2 by omega]
  have luck : p.makers.luck = bits 512 := by
    rw [LargeTables.Profile.luck, bits_ofNat, show Fintype.card p.makers.Toss = 2 ^ 512 by simp only [Fintype.card_pi_const, ZMod.card], Nat.cast_pow, Nat.cast_ofNat]
  have y := endTerm_nonneg C Cs Q A h m
  rw [luck] at v
  change _ ≤ _ + _ * _ * endTerm C Cs Q A h m ^ _ at v
  rw [← g3, floor]
  generalize endTerm C Cs Q A h m ^ (1 - 1 / 256 : ℝ) = Y at v ⊢
  have g0 : 0 ≤ smoothFactor ^ ((p.N - 1) * Q) := by positivity
  generalize smoothFactor ^ ((p.N - 1) * Q) = G at a g0 g1 g2 ⊢
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have up (x y : ℝ) (n : ℕ) (e : y = x + n) : bits y = bits x / 2 ^ n := e ▸ bits_add x n
  have b215 := bits_pos 215; have b489 := bits_pos 489; have b255 := bits_pos 255; have b166 := bits_pos 166
  have k1 : bits 217 + G * (bits 217 + bits 299) ≤ bits 215 := by
    rw [up 215 217 2 (by norm_num), up 215 299 84 (by norm_num)]; nlinarith
  have k2 : G * ((h + 2 ^ 18 * (m + 1)) * (m + 1) * bits 490 + 32 * m * bits 512) ≤ (h + 2 ^ 18 * (m + 1)) * (m + 1) * bits 489 := by
    have w : 32 * (m : ℝ) ≤ (h + 2 ^ 18 * (m + 1)) * (m + 1) := by nlinarith [mul_nonneg hm hh, mul_nonneg hm hm]
    rw [up 489 490 1 (by norm_num), up 489 512 23 (by norm_num)]
    generalize ((h : ℝ) + 2 ^ 18 * (m + 1)) * (m + 1) = n at w ⊢
    have n0 : 0 ≤ n := le_trans (by positivity) w
    calc _ ≤ 1.001 * (n * (bits 489 / 2 ^ 1) + n * (bits 489 / 2 ^ 23)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg n0 b489.le]
  have k3 : G * (m * bits 256) ≤ m * bits 255 := by
    rw [up 255 256 1 (by norm_num)]; nlinarith [mul_nonneg hm b255.le]
  have k4 : G * (smoothFactor ^ Q * (Q * bits 166)) ≤ 2 * Q * bits 166 := by
    rw [← mul_assoc, mul_assoc 2]; gcongr
  have := mul_le_mul_of_nonneg_left v g0
  nlinarith

theorem factor_le {N Q : ℕ} (hN : N ≤ 256) (hQ : Q ≤ 2 ^ 65) : smoothFactor ^ ((N + 2) * Q) * exp (Q * loss) ≤ 2 ^ (0.19 : ℝ) := by
  have h : (Q : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hQ
  have h1 : (Q : ℝ) * loss ≤ 0.1312 :=
    calc (Q : ℝ) * loss ≤ Q * (0.1312 / 2 ^ 65) := mul_le_mul_of_nonneg_left LargeTables.Signer.Join.loss_le (Nat.cast_nonneg _)
      _ ≤ 2 ^ 65 * (0.1312 / 2 ^ 65) := by gcongr
      _ = _ := by norm_num
  calc _ ≤ exp (1 / 2 ^ 34) * exp (Q * loss) := by gcongr; exact power_small (Nat.mul_le_mul (by omega) hQ)
    _ ≤ _ := by
      rw [← exp_add, rpow_def_of_pos two_pos]
      have := log_two_gt_d9
      refine exp_le_exp.2 ?_
      norm_num at *; linarith
theorem inNumbers (h₀ : Unforgeable) : InNumbers := by
  intro p C Cs Q A h m a ok hQ calls
  refine (h₀ p C Cs Q A h m ok hQ calls).trans (add_le_add_right ?_ _)
  have y := endTerm_nonneg C Cs Q A h m
  calc _ ≤ 2 ^ (0.19 : ℝ) * (2 ^ (a / 256) * max (endTerm C Cs Q A h m) (bits a)) :=
        mul_le_mul (factor_le ok.1.holders hQ) (LargeTables.Signer.Join.power_le y) (by positivity) (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add two_pos]
theorem toLattices (h₀ : InNumbers) : ToLattices := by
  intro p C Cs Q A h m a ok hQ hA
  have k := (Ladder.Main.keyOnlyForgery .rom true Stock.key 55 (forger C Cs Q A)).1 Ladder.Main.worlds.1.1
  refine (h₀ p C Cs Q A h m a ok hQ hA).trans ?_
  gcongr
  unfold endTerm MoulinTables.latticeTerm
  linarith

end LargeFew.Ideal
