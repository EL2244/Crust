import Graupel.Proof.StockRate
import Graupel.Proof.Top.NumCosts
import Graupel.Proof.Top.NumGains
open Graupel.Proof.Commit
/-! # Graupel: the sizes of the terms in the bound over gains -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Real
open Common (Gains)
open Graupel.Proof.Two
open Graupel.Proof.Up (tests xa ea seals)
open Graupel.Proof.Actual (proved)
open Graupel.Proof.Sign (phi eCell eTau eName eSeed eSmooth eApart)

/-! ## Counts -/
/-- The calls besides the adversary's own, at the three places where the bound reads gains. -/
def nearMu (M : ℕ) : ℕ := 2 ^ 14 * (M + 2)
def nearSeal (M : ℕ) : ℕ := tests (sentWide M) + Up.own (sentWide M) + 1 * ownWide M
def nearSign (M : ℕ) : ℕ := Sign.own caps + 1 * (133 * (tests (sentWide M) + 4)) + 1 * (3 * (tests (sentWide M) + 2)) +
  1 * (3 * tests (sentWide M)) + 2 * (32 * (sentWide M + 2)) + 2 * ownWide M
theorem counts (M : ℕ) : 2 * nearMu M ≤ 2 ^ 21 * M + 2 ^ 66 ∧ 2 * nearSeal M ≤ 2 ^ 21 * M + 2 ^ 66 ∧
    tests (sentWide M) ≤ nearSeal M ∧ nearSign M ≤ 2 ^ 21 * M + 2 ^ 66 := by
  simp only [nearMu, nearSeal, nearSign, tests, Up.own, Sign.own, caps, sentWide, ownWide]; omega
theorem counts' (M : ℕ) : 2 * (nearMu M : ℝ) ≤ 2 ^ 21 * M + 2 ^ 66 ∧ 2 * (nearSeal M : ℝ) ≤ 2 ^ 21 * M + 2 ^ 66 ∧
    (tests (sentWide M) : ℝ) ≤ nearSeal M ∧ (nearSign M : ℝ) ≤ 2 ^ 21 * M + 2 ^ 66 := by exact_mod_cast counts M

/-! ## The terms on oracles -/
variable (v : Gains) (x e : ℕ → ℕ → ℝ) (M : ℕ)
theorem xa_eq : xa caps engine.toEngine (atWide v M) (shifted x M) (sentWide M) =
    v.hideX 1 (nearSeal M) (2 ^ 64 / 2 ^ 384) + x 1 (nearSeal M) := by
  have r : Proof.Commit.eSeed (seals caps engine.toEngine) = 2 ^ 64 / 2 ^ 384 := by simp [Proof.Commit.eSeed, caps]; norm_num
  rw [xa, r]; rfl
theorem ea_eq : ea caps engine.toEngine (atWide v M) (shifted e M) (sentWide M) =
    v.hideE 1 (nearSeal M) (2 ^ 64 / 2 ^ 384) + (2 ^ 67) ^ 2 / 2 ^ 385 + (max 0 (v.search 1 (nearSeal M) (2 ^ 64 / 2 ^ 512)) +
      2 ^ 67 * (tests (sentWide M) + 2 ^ 67) / 2 ^ 512) + e 1 (nearSeal M) := by
  have r : Proof.Commit.eSeed (seals caps engine.toEngine) = 2 ^ 64 / 2 ^ 384 := by simp [Proof.Commit.eSeed, caps]; norm_num
  have r' : eSeal (seals caps engine.toEngine) = 2 ^ 64 / 2 ^ 512 := by simp [eSeal, caps]; norm_num
  have m : (Fintype.card (Handle (seals caps engine.toEngine)) : ℝ) = 2 ^ 67 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_fin]; norm_num [caps]
  rw [ea, r, r', twoSeeds, twoSeals, m]; rfl
theorem xb_eq : Sign.xb caps (atSign v M) = v.freshX 2 (nearSign M) (2 ^ 60) eCell +
    2 * v.freshX 2 (nearSign M) (2 ^ 60) Lock.mass + v.hideX 2 (nearSign M) Sign.eSeed +
    (2 * v.freshX 2 (nearSign M) (2 ^ 64) eTau + v.freshX 2 (nearSign M) (2 ^ 64) eName) := rfl
theorem eb_eq : Sign.eb caps (atSign v M) = v.freshE 2 (nearSign M) (2 ^ 60) eCell +
    2 * v.freshE 2 (nearSign M) (2 ^ 60) Lock.mass + v.hideE 2 (nearSign M) Sign.eSeed +
    (2 * v.freshE 2 (nearSign M) (2 ^ 64) eTau + v.freshE 2 (nearSign M) (2 ^ 64) eName) + (2 * eSmooth + eApart) := rfl
theorem looping_nonneg : 0 ≤ looping v M := le_max_left ..
theorem looping_eq : looping v M = max 0 (v.search 2 (nearSign M) (1 / 2 ^ 512)) := rfl

/-! ## The constants -/
/-- The factors of the step from noisy sums to exact sums, for at most 128 parties, and of the split of the seed values. -/
theorem flood_le {N : ℕ} (h : N ≤ 128) : exp (Flood.lnR N 0) * splitFactor ≤ 1.048 := by
  have p : lockPlaces N ≤ 16384 := by unfold lockPlaces; split_ifs <;> omega
  have p' : (lockPlaces N : ℝ) ≤ 16384 := by exact_mod_cast p
  have n : (N : ℝ) ≤ 128 := by exact_mod_cast h
  have m : (N : ℝ) * (4097 + lockPlaces N) ≤ 128 * (4097 + 16384) := by gcongr
  have l : Flood.lnR N 0 ≤ 0.04671 := (Flood.lnR_le 0 rfl).trans (by push_cast; linarith)
  refine (mul_le_mul_of_nonneg_right ((exp_le_exp.2 l).trans
    (exp_bound' (n := 3) (by norm_num) (by norm_num) (by norm_num))) (sq_nonneg _)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]
theorem phi_le : phi ^ caps.tries ≤ 2 ^ (0.0001 : ℝ) := by
  have a : phi ≤ exp (1 / 2 ^ 238) := le_trans (by unfold phi; norm_num) (add_one_le_exp _)
  refine (pow_le_pow_left₀ (by unfold phi; norm_num) a _).trans ?_
  rw [← exp_nat_mul, rpow_def_of_pos two_pos]
  refine exp_le_exp.2 (le_trans ?_ (mul_le_mul_of_nonneg_right log_two_gt_d9.le (by norm_num)))
  norm_num [caps]
set_option exponentiation.threshold 600 in
/-- The rejection test's term, with a small term beside core and with room for 2 ^ (-150). -/
theorem rejection_le {core δ : ℝ} (h : 0 ≤ core) (δ0 : 0 ≤ δ) (small : δ ≤ 1 / 2 ^ 250) : phi ^ caps.tries * (proved.CG *
    (proved.eγ + proved.Fρ * keyTestRate⁻¹ * (core + δ)) ^ (1 - 1 / 450 : ℝ) + proved.est) + 1 / 2 ^ 150 ≤ rejection core := by
  have k : 0 ≤ keyTestRate⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
  have a : (2 : ℝ) ^ (0.0001 : ℝ) * 2 ^ (0.115 : ℝ) = 2 ^ (0.1151 : ℝ) := by rw [← rpow_add two_pos]; norm_num
  have b : (2 : ℝ) ^ (0.0001 : ℝ) * 2 ^ (-136.7 : ℝ) + 1 / 2 ^ 149 ≤ 2 ^ (-136.6 : ℝ) := by
    rw [← rpow_add two_pos]
    have u : (2 : ℝ) ^ (0.0001 + -136.7 : ℝ) ≤ 2 ^ (-136.65 : ℝ) := rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have := Flood.two_le (x := -136.65) (-137) 7 20 1.275 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have := Flood.le_two (x := -136.6) (-137) 2 5 1.319 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (add_le_add_left (u.trans (by assumption)) _).trans (le_trans (by norm_num) this)
  simp only [proved, rejection, zero_add, show (1 - 1 / 450 : ℝ) = 449 / 450 by norm_num, div_eq_mul_inv (2 ^ (0.0001 : ℝ) : ℝ)]
  have two {x : ℝ} (l : x ≤ 1) : (2 : ℝ) ^ x ≤ 2 := (rpow_le_rpow_of_exponent_le one_le_two l).trans_eq (rpow_one 2)
  have c : 2 ^ (0.0001 : ℝ) * keyTestRate⁻¹ * δ ≤ 2 ^ (-248 : ℝ) := by
    have r : keyTestRate⁻¹ ≤ 2 := (inv_anti₀ (by norm_num) Proof.Sign.Stock.rate).trans (by norm_num)
    refine (mul_le_mul (mul_le_mul (two (by norm_num)) r k zero_le_two) small δ0 (by norm_num)).trans (le_of_eq ?_)
    rw [rpow_neg zero_le_two]; norm_num
  have d : (2 ^ (0.0001 : ℝ) * keyTestRate⁻¹ * δ) ^ (449 / 450 : ℝ) ≤ 1 / 2 ^ 200 := by
    refine (rpow_le_rpow (by positivity) c (by norm_num)).trans ?_
    rw [← rpow_mul zero_le_two]
    exact (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans (Flood.two_small (k := 200) 200 (by norm_num))
  have y : (2 ^ (0.0001 : ℝ) * keyTestRate⁻¹ * (core + δ)) ^ (449 / 450 : ℝ) ≤
      (2 ^ (0.0001 : ℝ) * keyTestRate⁻¹ * core) ^ (449 / 450 : ℝ) + 1 / 2 ^ 200 := by
    rw [mul_add]
    exact (rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)).trans (add_le_add_right d _)
  refine (add_le_add_left (mul_le_mul_of_nonneg_right phi_le (by positivity)) _).trans ?_
  rw [mul_add (2 ^ (0.0001 : ℝ) : ℝ), ← mul_assoc, a]
  have z := mul_le_mul_of_nonneg_left y (rpow_nonneg zero_le_two (0.1151 : ℝ))
  have w := two (x := 0.1151) (by norm_num)
  rw [mul_add (2 ^ (0.1151 : ℝ) : ℝ)] at z
  linarith
theorem rejection_nonneg {core : ℝ} (h : 0 ≤ core) : 0 ≤ rejection core := by
  have k : 0 ≤ keyTestRate := ENNReal.toReal_nonneg
  unfold rejection; positivity
/-- A small term outside the power moves inside it, for a bound on a probability. -/
theorem fold {p a δ c Z θ : ℝ} (p1 : p ≤ 1) (a0 : 0 ≤ a) (δ0 : 0 ≤ δ) (Z0 : 0 ≤ Z) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (c1 : 1 ≤ c * θ)
    (h : p ≤ a + δ + (c * Z) ^ θ) : p ≤ a + (c * (Z + δ)) ^ θ := by
  have c0 : 0 < c := by by_contra n; nlinarith
  rcases le_total 1 (c * (Z + δ)) with w | w
  · exact p1.trans ((one_le_rpow w θ0.le).trans (le_add_of_nonneg_left a0))
  rcases δ0.eq_or_lt with rfl | δ1
  · simpa using h
  have W : 0 < c * (Z + δ) := by positivity
  have s : -1 ≤ -(δ / (Z + δ)) := neg_le_neg ((div_le_one (by positivity)).2 (by linarith))
  have u : c * Z = c * (Z + δ) * (1 + -(δ / (Z + δ))) := by field_simp; ring
  have b := rpow_one_add_le_one_add_mul_self s θ0.le θ1
  have f : c * (Z + δ) ≤ (c * (Z + δ)) ^ θ := self_le_rpow_of_le_one W.le w θ1
  have g : (c * Z) ^ θ ≤ (c * (Z + δ)) ^ θ * (1 + θ * -(δ / (Z + δ))) := by
    rw [u, mul_rpow W.le (by linarith)]; exact mul_le_mul_of_nonneg_left b (by positivity)
  have k : c * (Z + δ) * (θ * (δ / (Z + δ))) = c * θ * δ := by field_simp
  have l := mul_le_mul_of_nonneg_right f (show 0 ≤ θ * (δ / (Z + δ)) by positivity)
  nlinarith

/-! ## The lattice problems -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
theorem forge_le_one (mo : Moment) : forge F T N mo C A ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
theorem outer_nonneg (mo : Moment) : 0 ≤ advPrf F T N C A mo + advCollision F T N C A := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
theorem rows_nonneg : 0 ≤ advOpening F T N C A + advCircular F T N C A := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem low_nonneg : 0 ≤ advGenerator F T N C A + advLock F T N C A :=
  add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
theorem core_nonneg : 0 ≤ advForgery F T N C A := ENNReal.toReal_nonneg
theorem generator_eq {D} (h : Asks D (2 ^ 64)) : advantage generator D = Sign.gap (Sign.blocks engine.toEngine) D :=
  capped_advantage h
set_option exponentiation.threshold 600 in
theorem lock_eq {D} (h : Asks D (2 ^ 60 * 768 * 64)) : advantage lockLwe D = Lock.advantage (2 ^ 400) D := capped_advantage h
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
/-- The bound of the inner proof names the problems of the statement. -/
theorem Z2_eq (f rows y : ℝ) : Key.ended caps engine proved v f rows (central F T N C A) y = f * (rows +
    (√(Sign.eb caps v + (advLock F T N C A + advGenerator F T N C A) + phi ^ caps.tries * (proved.CG *
      (proved.eγ + proved.Fρ * keyTestRate⁻¹ * y) ^ (1 - 1 / 450 : ℝ) + proved.est)) + Sign.xb caps v) ^ 2) := by
  have c : advGenerator F T N C A = _ := generator_eq (asks_blocks F T N C A)
  have d : advLock F T N C A = _ := sum_congr rfl fun m _ => lock_eq (asks_lock F T N C A m)
  rw [c, d]; rfl
end Graupel
