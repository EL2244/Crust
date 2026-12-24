import ExactSeeds.Statement.Usual
import ExactSeeds.Proof.FurtherClose
import ExactSeeds.Proof.GameSizes
import ExactSeeds.Proof.Wide
import ExactSeeds.Proof.Kept
import ExactSeeds.Proof.RunsClaimsZero
import LowerBounds.Exact.Proof.Tuned
import Common.LowBits.Mean.Proof.Top
import Common.Threshold.Proof.MldsaUsual
/-! # Many passes under a random table, and Markov's inequality -/
set_option exponentiation.threshold 300
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common Common.Regularity Online Further MeasureTheory
open LowerBounds.Exact (law fixedHash)
open LowBits.Mean (tables)
open Common.Threshold.Witness (measurable_fixed lazy_eq_lintegral)
open Common.Threshold.Witness.GiveUp (lazy_map)
open scoped BigOperators ENNReal

namespace Usual
variable (L : ℕ) (a : Rho × Mat) (s : Pair) (msg : Bytes)
/-- The signer gives up. -/
def quits : Prog Bytes (fun _ => Out) Prop := (· = none) <$> Stock.sign (call (R := fun _ : Bytes => Out)) 55 L a s msg
theorem quits_fixed (H : Bytes → Out) : fixed H (quits L a s msg) True =
    law (Stock.attempt (fixedHash H) 55 a.2 s (muOf H (.of a (image a.2 s)) msg)) none ^ L := by
  rw [← LowerBounds.Exact.first_none, quits, LowBits.fixed_map, ← LowBits.fixed_via H (fun _ : Empty => ()), LowBits.sign_via,
    ← mean_ind_true, mean_map, ← Env.law_fixed, mean_ind]
  exact (PMF.toOuterMeasure_apply_singleton ..)
variable {L a s}
theorem quits_le (hL : 2 * L + 2 ≤ 2 ^ 80) (hk : LowBits.ShortKey s) (hu : ¬ LowBits.Unusual a s) :
    ∫⁻ H, fixed H (quits L a s msg) True ∂tables ≤ .ofReal 0.98 ^ L := by
  refine (lazy_eq_lintegral (fun _ : Bytes => unif Out) (quits L a s msg) True fun _ => none).symm.trans_le ?_
  have light : LowBits.Light (low (image a.2 s)) := not_lt.1 fun h => hu (.inl h)
  have hA : fine a.2 ≤ 1 / 2 ^ 190 := not_lt.1 fun h => hu (.inr h)
  rw [quits, lazy_map, lazy_eq_lawWith, ← mean_ind_true, mean_map, mean_map]
  refine (mean_lawWith_seq World.rom.env.answer _ (digest World.rom.hash (.of a (image a.2 s)) msg)
    (fun mu => firstSome (Stock.attempt World.rom.hash 55 a.2 s mu) L) _).trans_le (mean_le _ fun r hr => ?_)
  have few := LowBits.adds_digest LowBits.lazyRom _ msg _ 0 ⟨∅, le_rfl, fun x o h => by cases h⟩ r hr
  exact LowBits.Sharp.loop_none LowBits.lazyRom hA hk light r.1 L few (by omega)
theorem none_ge {α : Type} {p : PMF (Option α)} (h : (p.toOuterMeasure {x | x ≠ none}).toReal < 0.019) : .ofReal 0.981 ≤ p none := by
  have sum := congrArg ENNReal.toReal (mean_ind_add_not p (· = none))
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one, mean_ind, mean_ind] at sum
  rw [← PMF.toOuterMeasure_apply_singleton]
  refine (ENNReal.ofReal_le_iff_le_toReal (event_ne_top _ _)).2 ?_
  change (p.toOuterMeasure {none}).toReal + (p.toOuterMeasure {x | x ≠ none}).toReal = 1 at sum
  linarith
theorem ratio : (0.98 / 0.981 : ℝ) ^ (1000 * 256) ≤ 1 / 2 ^ 256 := by
  have a : (2 : ℝ) ≤ (1 + 1 / 980) ^ 1000 := le_trans (by norm_num) (one_add_mul_le_pow (by norm_num) 1000)
  rw [pow_mul, one_div, ← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [show (0.98 / 0.981 : ℝ) = (1 + 1 / 980)⁻¹ by norm_num, inv_pow]
  exact inv_anti₀ two_pos a
end Usual
open Usual

theorem usualRate : UsualRate := by
  intro a s msg h1 h2 hu
  let L := 1000 * 256
  have sub : Slow a s msg ⊆ {H | .ofReal 0.981 ^ L ≤ fixed H (quits L a s msg) True} := by
    rintro H ⟨mu, e, slow⟩
    obtain rfl : muOf H (.of a (image a.2 s)) msg = mu := Prog.ret.inj ((digest_fixedHash ..).symm.trans e)
    rw [Set.mem_ofPred_eq, quits_fixed]
    exact pow_le_pow_left' (none_ge slow) _
  refine (measure_mono sub).trans ((meas_ge_le_lintegral_div (measurable_fixed _ _).aemeasurable (pow_ne_zero _ (by simp; norm_num))
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).trans ((ENNReal.div_le_div_right (quits_le msg (by norm_num) ⟨h1, h2⟩ hu) _).trans ?_))
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_div_of_pos (pow_pos (by norm_num) _),
    ← div_pow]
  refine (ENNReal.ofReal_le_ofReal ratio).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

theorem usualClose : UsualClose := by
  intro f carry a s msg S k1 k2 hA hu
  refine le_trans (measure_mono ?_) (usualRate a s msg k1 k2 hu)
  refine fun H bad => by_contra fun n => bad fun mu named m e hn => ?_
  have p : 0.019 ≤ chance H a.2 s mu := not_lt.1 fun c => n ⟨mu, e, c⟩
  have arith {d x : ℝ} (hd : 0 ≤ d) (hx : x ≤ 1 / 2 ^ 80) (h : chance H a.2 s mu * d ≤ 0.195356 * design.delta + x) : d ≤ 1 / 2 ^ 67 := by
    have := mul_le_mul_of_nonneg_right p hd
    have := designDelta.2
    have e : (1 : ℝ) / 2 ^ 80 = 1 / 1024 / 2 ^ 70 := by norm_num
    have e' : (1 : ℝ) / 2 ^ 67 = 8 / 2 ^ 70 := by norm_num
    linarith
  have f0 := Terms.fine_nonneg a.2; have k0 := Terms.kept_nonneg a.2; have w0 := Terms.wide_nonneg S.B a.2
  rw [Further.Regular] at hA
  exact ⟨arith (statDist_nonneg _ _) (x := wide S.B a.2) (by linarith) (distribution H S a.2 s mu named k1 k2 hn),
    arith (statDist_nonneg _ _) (x := wide S.B a.2 + if S.carry then 2 * kept a.2 else 0) (by split_ifs <;> linarith)
      ((carried H S a.2 s mu named m k1 k2 hn).trans_eq (add_assoc _ _ _))⟩

theorem atBatches : AtBatches := by
  intro f carry N hf hN S
  have d0 : 0 ≤ S.σ.delta := designDelta.1
  have d1 : S.σ.delta ≤ 2 / 3 / 2 ^ 70 := designDelta.2
  have factor {n x y : ℝ} (h : (N : ℝ) ≤ n * 2 ^ 64) (n0 : 0 ≤ n) (hx : 1.2501 * (n * 2 ^ 64 * (2 / 3 / 2 ^ 70)) ≤ x) (x0 : 0 ≤ x) (x1 : x ≤ 1)
      (e : ∑ m ∈ range 6, x ^ m / m.factorial + x ^ 6 * (6 + 1) / ((6 : ℕ).factorial * 6) < y) : S.theta ^ N < y :=
    ((theta_pow_le S N d0 (d1.trans (by norm_num)) (mul_le_mul h d1 d0 (by positivity))).trans
      ((Real.exp_le_exp.2 hx).trans (by exact_mod_cast Real.exp_bound' x0 x1 (n := 6) (by norm_num)))).trans_lt e
  have hN' : (N : ℝ) ≤ 36 * 2 ^ 64 := by exact_mod_cast hN
  refine ⟨factor hN' (x := 0.4688) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ, Nat.factorial]),
    fun h => factor (n := 32) (by exact_mod_cast h) (x := 0.4168) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sum_range_succ, Nat.factorial]), ?_, fun h => ?_⟩
  · have hfine : 𝔼 A, fine A ≤ 1 / 2 ^ 250 := Common.Regularity.Main.meanFine.2.trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num)))
    refine (mean_term_le S N hfine (meanWide S.B (by show (f + 1) * 1023 ≤ _; omega)) meanKept).trans ?_
    show (N : ℝ) * (_ + if carry = true then _ else _) ≤ _
    cases carry <;> exact (mul_le_mul_of_nonneg_right hN' (by positivity)).trans (by norm_num)
  · have h' : (32 * 2 ^ 64 : ℝ) ≤ N := by exact_mod_cast h
    constructor
    · calc (1 : ℝ) / 2 ^ 118 = (32 * 2 ^ 64) ^ 2 / 2 ^ 256 := by norm_num
        _ ≤ _ := by gcongr; linarith [show (0 : ℝ) ≤ 2 ^ 38 by positivity]
    · calc _ ≤ ((36 : ℝ) * 2 ^ 64 + 2 ^ 38) ^ 2 / 2 ^ 256 := by gcongr
        _ ≤ _ := by norm_num
end ExactSeeds.Proof
