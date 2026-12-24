import Common.Tools.GaussTail
import Graupel.Proof.Lem.Rejection
import Graupel.Proof.SignWitKey
open Common Common.Hop Graupel.Proof Graupel.Proof.Figures Graupel.Proof.Hops Graupel.Proof.Signer Graupel.Rejection Graupel.Witness
noncomputable section

namespace Graupel.Proof.Plan.Wit
open Classical Finset Mldsa.LawG.VG Common Graupel.Proof.Hops.Core
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Sign
open Graupel.Proof.Run (host worth chance_eq)
open scoped ENNReal
set_option synthInstance.maxSize 2048

theorem open_fails_at {C : Caps} {E : Engine} (hb : 0 < C.blocks) (ht : 0 < C.tries) (s : Pair) (γ : Gamma)
    (g : ∀ l, E.g l * Real.exp (-Rejection.slope * ∑ k, autocorrelation Ball.chal k * E.rounding s γ k) ≤ 6 / 10) :
    2 ^ (0.115 : ℝ) * (completes C (opened E) ((opened E).mock ((opened E).rounding s γ))).chance
      (fun _ => once Ball.chal) ^ (1 - 1 / 450 : ℝ) + 2 ^ (-136.7 : ℝ) <
      (completes C (opened E) ((opened E).shot s γ)).chance fun _ => once Ball.chal := by
  refine not_le.1 fun key => ?_
  rw [chance_once hb ht, chance_once hb ht] at key
  have mock (b) : Common.avg ((opened E).mock ((opened E).rounding s γ) b 0 Ball.chal (7884, 1314) 0)
      (fun v => indB (bit (some v) == some true)) ≤ .ofReal (6 / 10) := by
    rw [Engine.mock, avg_bind', Engine.flag, avg_bind']
    refine (avg_mono fun l => ?_).trans (Core.avg_const ..).le
    simp only [Core.avg_map, avg_shown]
    rw [Bridge.avg_ind, Figures.coin, Mldsa.Rime.coin_true]
    exact (min_le_left ..).trans (ENNReal.ofReal_le_ofReal (g l))
  have low := ENNReal.toReal_le_of_le_ofReal (by norm_num) ((avg_mono (p := each 1 fun _ => (opened E).dist)
    fun b => mock (b 0)).trans (Core.avg_const ..).le)
  have all (b) : Common.avg ((opened E).shot s γ b 0 Ball.chal (7884, 1314) 0) (fun v => indB (bit (some v) == some true)) = 1 :=
    avg_shown _ true _ _
  simp only [all, Core.avg_const, ENNReal.toReal_one] at key
  have a : (2 : ℝ) ^ (0.115 : ℝ) ≤ 2 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have a' : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1.42 := by rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.2 (by norm_num)
  have b : (6 / 10 : ℝ) ^ (1 - 1 / 450 : ℝ) ≤ 0.62 := by
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (show (19 / 20 : ℝ) ≤ _ by norm_num)).trans ?_
    refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (19 / 20 : ℝ) * (20 : ℕ) = (19 : ℕ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have d : (2 : ℝ) ^ (-136.7 : ℝ) ≤ 2 ^ (-10 : ℤ) := by
    rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have := key.trans (add_le_add (mul_le_mul (a.trans a') ((Real.rpow_le_rpow ENNReal.toReal_nonneg low (by norm_num)).trans b)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by norm_num)) d)
  norm_num at this
end Graupel.Proof.Plan.Wit

namespace Graupel.Lem.Witness
open Classical Finset MeasureTheory
open scoped ENNReal
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000

section
open Graupel.Lem.Rejection Graupel.Proof.Sign Graupel.Proof.Plan Graupel.Proof.Plan.Wit Graupel.Proof.Sign.Wit
theorem weight_le (k : Fin 128) : |(autocorrelation Ball.chal k : ℝ)| ≤ 12 := by
  by_cases h : k = 0
  · subst h; norm_num [autocorrelation]
  · exact_mod_cast cok_chal.2.2.1 k h
theorem tilt_small {s : Pair} {Γ : Gamma} (hΓ : Γ ∈ (roundedGamma (gammaCentre s)).support) :
    -Rejection.slope * ∑ k, (autocorrelation Ball.chal k : ℝ) * ((Γ k : ℝ) - gammaCentre s k) ≤ 1 / 1000 := by
  have r (k) : |(Γ k : ℝ) - gammaCentre s k| ≤ 27 := cut_meets (each_meets hΓ k)
  have S : |∑ k, (autocorrelation Ball.chal k : ℝ) * ((Γ k : ℝ) - gammaCentre s k)| ≤ 128 * (12 * 27) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (12 * 27) fun k _ => ?_).trans (by simp))
    rw [abs_mul]; exact mul_le_mul (weight_le k) (r k) (abs_nonneg _) (by norm_num)
  have sl : Rejection.slope ≤ 1 / 10 ^ 10 := by norm_num [Rejection.slope]
  have sp : 0 ≤ Rejection.slope := by norm_num [Rejection.slope]
  have n := neg_abs_le (∑ k, (autocorrelation Ball.chal k : ℝ) * ((Γ k : ℝ) - gammaCentre s k))
  calc -Rejection.slope * ∑ k, (autocorrelation Ball.chal k : ℝ) * ((Γ k : ℝ) - gammaCentre s k)
      ≤ Rejection.slope * |∑ k, (autocorrelation Ball.chal k : ℝ) * ((Γ k : ℝ) - gammaCentre s k)| := by nlinarith
    _ ≤ 1 / 10 ^ 10 * (128 * (12 * 27)) := mul_le_mul sl S (abs_nonneg _) (by norm_num)
    _ ≤ 1 / 1000 := by norm_num
theorem unit_ne : unit ≠ 0 := fun e => by
  have := congrFun (congrArg Prod.fst e) 0
  simp [unit] at this

theorem openTestFailsAtKey : OpenTestFailsAtKey := fun P₀ g hg => by
  obtain ⟨Γ, hΓ⟩ := (roundedGamma (gammaCentre unit)).support_nonempty
  have ex : Real.exp (1 / 1000) ≤ 1.01 := by
    refine (Real.exp_bound' (n := 3) (by norm_num) (by norm_num) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h := open_fails_at (C := ⟨1, 1, 0⟩) (E := { certified with P0 := P₀, g := g }) one_pos one_pos unit Γ
    fun l => by
      have e := tilt_small hΓ
      calc g l * Real.exp (-Rejection.slope * ∑ k, (autocorrelation Ball.chal k : ℝ) * ((Γ k : ℝ) - gammaCentre unit k))
          ≤ 0.5675 * Real.exp (1 / 1000) := by
            by_cases h0 : 0 ≤ g l
            · exact mul_le_mul (hg l) (Real.exp_le_exp.2 e) (Real.exp_pos _).le (by norm_num)
            · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 h0)) (Real.exp_pos _).le) (by positivity)
        _ ≤ 6 / 10 := by nlinarith
  refine ⟨unit, unit_keyed, unit_ne, Γ, hΓ, fun _ => Wit.once Ball.chal, ?_⟩
  have e (answer : Answer) :
      attempts 1 1 answer = completes ⟨1, 1, 0⟩ (opened { certified with P0 := P₀, g := g }) answer := by
    unfold attempts completes
    congr 1
    funext x s
    rcases x with nb | x
    · rfl
    · dsimp only
      rw [attemptsHost]
      cases h : s.1[x.no]? <;> (erw [h]; try rfl)
  rw [e, e, show (449 / 450 : ℝ) = 1 - 1 / 450 by norm_num]
  exact h

theorem each_same {β : Type} {M : Type → Type} [Monad M] (n : ℕ) (p : Fin n → M β) :
    each n p = Common.each n p := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, Common.each, ih]

def bitOnce : Unit → Prog Challenge (fun _ : Challenge => Option (Fin P4 × Bool)) Bool :=
  fun _ => .ask Ball.chal fun v => .ret (v.elim false Prod.snd)
open Common Graupel.Proof.Hops.Core in
theorem flag_once (E : Engine) (law : PMF (Fin 128 → ℝ)) : (Sign.flags E law 1).chance bitOnce =
    (Common.avg law fun r => Common.avg E.P0 fun l =>
      min (.ofReal (E.g l * Real.exp (-Rejection.slope * ∑ k, autocorrelation Ball.chal k * r k))) 1).toReal := by
  refine (Sign.flags_eq ⟨0, 1, 0⟩ E law bitOnce).trans (congrArg _ (congrArg _ (funext fun r => ?_)))
  rw [bitOnce, Hop.val_ask]
  simp only [flagLaw, if_pos (show (0 : ℕ) < 1 ∧ GoodChallenge Ball.chal from ⟨one_pos, cok_chal⟩), Core.avg_map,
    Hop.val_ret, Option.elim]
  rw [Engine.flag, avg_bind']
  refine congrArg _ (funext fun l => ?_)
  rw [Core.avg_map]
  rw [Bridge.avg_ind, Figures.coin, Mldsa.Rime.coin_true]

theorem normal_mgf (bits : ℕ) : Common.mean (gridGaussian bits) (fun r =>
    .ofReal (Real.exp (-Rejection.slope * ∑ k, (autocorrelation Ball.chal k : ℝ) * r k))) ≤
      .ofReal (Real.exp (128 * (2 * Rejection.slope ^ 2 * 144))) := by
  have e (r : Fin 128 → ℝ) : ENNReal.ofReal (Real.exp (-Rejection.slope * ∑ k, (autocorrelation Ball.chal k : ℝ) * r k)) =
      ∏ k, ENNReal.ofReal (Real.exp (-Rejection.slope * (autocorrelation Ball.chal k : ℝ) * r k)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => (Real.exp_pos _).le, ← Real.exp_sum, Finset.mul_sum]
    simp only [mul_assoc]
  simp only [e]
  unfold gridGaussian
  rw [each_same]
  refine (Common.Gauss.mean_each_prod _ (fun k x => ENNReal.ofReal (Real.exp (-Rejection.slope *
    (autocorrelation Ball.chal k : ℝ) * x)))).trans_le ?_
  have one (k : Fin 128) : Common.mean (PMF.map (fun z : ℝ => z / 2 ^ bits) (gauss (2 * 2 ^ bits) >>= fun a => pure (a : ℝ)))
      (fun r => ENNReal.ofReal (Real.exp (-Rejection.slope * (autocorrelation Ball.chal k : ℝ) * r))) ≤
      .ofReal (Real.exp (2 * Rejection.slope ^ 2 * 144)) := by
    simp only [Common.mean_map, Common.mean_bind', Common.mean_pure']
    have h := Common.Gauss.mgf_le (s := 2 * 2 ^ bits) (by positivity) (-Rejection.slope * (autocorrelation Ball.chal k : ℝ) / 2 ^ bits)
    have p : (0 : ℝ) < 2 ^ bits := by positivity
    refine le_trans (le_of_eq ?_) (h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
    · refine congrArg _ (funext fun z => ?_); congr 2; field_simp
    · have w := weight_le k
      have w2 : (autocorrelation Ball.chal k : ℝ) ^ 2 ≤ 144 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) w 2).trans (by norm_num)
      have : (-Rejection.slope * (autocorrelation Ball.chal k : ℝ) / 2 ^ bits) ^ 2 * (2 * 2 ^ bits) ^ 2 / 2 =
          2 * Rejection.slope ^ 2 * (autocorrelation Ball.chal k : ℝ) ^ 2 := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left w2 (by positivity)
  refine (Finset.prod_le_prod' fun k _ => le_trans (le_of_eq rfl) (one k)).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  norm_num

theorem fixedErrorFails : FixedErrorFails := fun P₀ g hg => by
  let ρ : Fin 128 → ℝ := fun k => if k = 0 then -(10 ^ 11) else 0
  refine ⟨ρ, bitOnce, fun bits => ?_⟩
  have fe (law : PMF (Fin 128 → ℝ)) : Rejection.flags P₀ g law 1 = Sign.flags { certified with P0 := P₀, g := g } law 1 := rfl
  have av {α : Type} (p : PMF α) (f : α → ℝ≥0∞) : Common.avg p f = Common.mean p f := rfl
  rw [fe, fe, flag_once, flag_once]
  simp only [av]
  have sum_ρ : ∑ k, (autocorrelation Ball.chal k : ℝ) * ρ k = -(10 ^ 11) := by
    rw [Finset.sum_eq_single (0 : Fin 128) (fun k _ hk => by simp [ρ, hk]) (by simp)]
    simp [ρ, autocorrelation]
  have x15 : (3 / 2 : ℝ) ≤ Rejection.slope * 10 ^ 11 := by norm_num [Rejection.slope]
  have big : (1 : ℝ) ≤ 0.455 * Real.exp (Rejection.slope * 10 ^ 11) := by
    have e1 := Real.add_one_le_exp (Rejection.slope * 10 ^ 11)
    have e2 : (5 / 2 : ℝ) ≤ Real.exp (Rejection.slope * 10 ^ 11) := le_trans (by linarith) e1
    calc (1 : ℝ) ≤ 0.455 * (5 / 2) := by norm_num
      _ ≤ 0.455 * Real.exp (Rejection.slope * 10 ^ 11) := mul_le_mul_of_nonneg_left e2 (by norm_num)
  have one (l) : min (ENNReal.ofReal (g l * Real.exp (-Rejection.slope * ∑ k, (autocorrelation Ball.chal k : ℝ) * ρ k))) 1 = 1 := by
    rw [sum_ρ, show -Rejection.slope * -(10 ^ 11 : ℝ) = Rejection.slope * 10 ^ 11 by ring]
    refine min_eq_right (ENNReal.one_le_ofReal.2 (big.trans ?_))
    exact mul_le_mul_of_nonneg_right (hg l).1 (Real.exp_pos _).le
  simp only [Common.mean_pure, one, Common.mean_const, ENNReal.toReal_one]
  have le1 : Common.mean (gridGaussian bits) (fun r => Common.mean P₀ fun l => min (ENNReal.ofReal (g l *
      Real.exp (-Rejection.slope * ∑ k, (autocorrelation Ball.chal k : ℝ) * r k))) 1) ≤
      ENNReal.ofReal 0.5675 * ENNReal.ofReal (Real.exp (128 * (2 * Rejection.slope ^ 2 * 144))) := by
    refine le_trans (Common.mean_mono _ (g' := fun r => ENNReal.ofReal 0.5675 *
      ENNReal.ofReal (Real.exp (-Rejection.slope * ∑ k, (autocorrelation Ball.chal k : ℝ) * r k))) fun r _ => ?_) ?_
    · refine (Common.mean_mono _ (g' := fun _ => ENNReal.ofReal 0.5675 *
        ENNReal.ofReal (Real.exp (-Rejection.slope * ∑ k, (autocorrelation Ball.chal k : ℝ) * r k))) fun l _ =>
          (min_le_left _ _).trans ?_).trans (Common.mean_const ..).le
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hg l).2 (Real.exp_pos _).le)
    · rw [Common.mean_mul]; gcongr; exact normal_mgf bits
  have small : Real.exp (128 * (2 * Rejection.slope ^ 2 * 144)) ≤ 1.01 := by
    have : 128 * (2 * Rejection.slope ^ 2 * 144) ≤ 1 / 1000 := by norm_num [Rejection.slope]
    refine (Real.exp_le_exp.2 this).trans ((Real.exp_bound' (n := 3) (by norm_num) (by norm_num) (by norm_num)).trans ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have r := ENNReal.toReal_le_of_le_ofReal (by positivity) (le1.trans_eq (ENNReal.ofReal_mul (by norm_num)).symm)
  have a : (2 : ℝ) ^ (0.0001 : ℝ) ≤ 2 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have a' : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1.42 := by rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.2 (by norm_num)
  calc (2 : ℝ) ^ (0.0001 : ℝ) * _ ≤ 1.42 * (0.5675 * 1.01) :=
        mul_le_mul (a.trans a') (r.trans (mul_le_mul_of_nonneg_left small (by norm_num))) ENNReal.toReal_nonneg (by norm_num)
    _ < 1 := by norm_num
end
end Graupel.Lem.Witness
