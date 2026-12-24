import Graupel.Proof.Delivery.ZTailNonce
open Common
/-! # Graupel: a value of TA plus a value of TB has at most the exponential moments of a normal value

The even moments of the sum stay below those of a normal value of variance 8,147.62: by a computation up to order 40, and
above it because the sum is at most 339. -/
noncomputable section
namespace Graupel.Luck.Hint.Short
open Classical Finset Real Graupel.Proof.Games Graupel.Proof.Plan Graupel.Luck.ZTail
open scoped ENNReal Nat

/-- The sums of the even powers of the two tables. -/
def powersA : List ℤ := [769,
  932422,
  11557776286,
  211883109838702,
  3971502984707007646,
  74534701906773144575182,
  1398933278515022732878958206,
  26256566604742117443545475282862,
  492809480696448995447693985508303966,
  9249541115920271666407791010983668889742,
  173604637162412300372875574634616875056420926,
  3258385434834958340849665421375030053798000723822,
  61156636226312461598074573867415149263356082712685086,
  1147848905331492094053790578473761205210531896615821313102,
  21543976104166510014624005838859477971172902708904969628072446,
  404358887499100803609253427823917093926150963295646426940385185582,
  7589411959470622307684529741776991026293355940901121923245807340759006,
  142445673067304109013840291568708410878519618726907949345659679265231669262,
  2673562837800230820355557448279750171880833568472154404177755937779506953720766,
  50180100902672532264494468541468700183711012091929849298851804959448820051797692142,
  941830313842260758067883661499592378944297273201892421006358657313205253585505624333726]
def powersB : List ℤ := [769,
  5333088,
  102790357920,
  2955181735072608,
  102226549915494884640,
  3863241092221074951445728,
  152176267277189274362146265760,
  6109953752502344914645818461425248,
  247471176506980282649209491492849461280,
  10063472863463662292248413197622464647731168,
  409984862676883037048089114941066960924720631200,
  16716853120741556569833020816595709306658540268763488,
  681884195696936215002925559346173820365443629750813215520,
  27819234751435309353060387328498304674064186354906059885802208,
  1135053043367216346164352087534562571749908520261058004861961134240,
  46313124233635221863165222599049177389996109952951739594619329946207328,
  1889730600138718462717645015897526763316391013957366236121383173711245987360,
  77107992503969570734989992288598071508048873630816834822749350181214630370618848,
  3146303540431181662662287930836671947155768920240844811267511739360121406122688254880,
  128381559511181653438921411403845723665424919641368953392534741486308604904973642444156768,
  5238477129995453729411713768906180461876385912392882921980019848943757020516304554321762496800]
theorem powers_eq : ∀ k < 21, ∑ ω : ZP, step0 ω ^ (2 * k) = powersA.getD k 0 ∧ ∑ ω : ZP, step1 ω ^ (2 * k) = powersB.getD k 0 := by
  decide +kernel
theorem odd_power {T : ZP → ℤ} (odd : ∀ ω, T (-ω) = -T ω) {n : ℕ} (h : Odd n) : ∑ ω, T ω ^ n = 0 := by
  have := (Equiv.sum_comp (Equiv.neg ZP) fun ω => T ω ^ n).symm
  simp only [Equiv.neg_apply, odd, h.neg_pow, sum_neg_distrib] at this
  linarith
/-- The sum of the power n of TA + TB over both residues. -/
def pairPower (n : ℕ) : ℤ := ∑ ω : ZP × ZP, (step0 ω.1 + step1 ω.2) ^ n
theorem pairPower_eq {k : ℕ} (hk : k < 21) :
    pairPower (2 * k) = ∑ j ∈ range (k + 1), powersA.getD j 0 * powersB.getD (k - j) 0 * (2 * k).choose (2 * j) := by
  have e : pairPower (2 * k) = ∑ m ∈ range (2 * k + 1),
      (∑ ω, step0 ω ^ m) * (∑ ω, step1 ω ^ (2 * k - m)) * (2 * k).choose m := by
    rw [pairPower]
    simp only [add_pow]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => by rw [← sum_mul, sum_mul_sum, Fintype.sum_prod_type]
  rw [e, ← sum_filter_add_sum_filter_not _ Even, sum_eq_zero (s := filter (¬ Even ·) _) fun m hm => by
    rw [odd_power (fun ω => (tables_odd ω).1) (Nat.not_even_iff_odd.1 (mem_filter.1 hm).2), zero_mul, zero_mul], add_zero]
  symm
  refine sum_bij (fun j _ => 2 * j) (fun j hj => ?_) (fun a _ b _ h => by omega) (fun m hm => ?_) fun j hj => ?_
  · rw [mem_range] at hj; exact mem_filter.2 ⟨mem_range.2 (by omega), even_two_mul j⟩
  · obtain ⟨a, b, rfl⟩ := mem_filter.1 hm
    exact ⟨b, mem_range.2 (by have := mem_range.1 a; omega), by omega⟩
  · rw [mem_range] at hj
    rw [(powers_eq j (by omega)).1, ← Nat.mul_sub, (powers_eq (k - j) (by omega)).2]
theorem low_orders : ∀ k < 21, (∑ j ∈ range (k + 1), powersA.getD j 0 * powersB.getD (k - j) 0 * (2 * k).choose (2 * j)) *
    (k ! * 100 ^ k) ≤ 769 ^ 2 * 407381 ^ k * (2 * k)! := by decide +kernel
theorem high_orders (k : ℕ) (hk : 20 ≤ k) : 339 ^ (2 * k) * (k ! * 100 ^ k) ≤ 407381 ^ k * (2 * k)! := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have a : 339 ^ (2 * (k + 1)) * ((k + 1)! * 100 ^ (k + 1)) = 339 ^ (2 * k) * (k ! * 100 ^ k) * (11492100 * (k + 1)) := by
      rw [Nat.factorial_succ]; ring
    have b : 407381 ^ (k + 1) * (2 * (k + 1))! = 407381 ^ k * (2 * k)! * (407381 * (2 * (2 * k + 1)) * (k + 1)) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]; ring
    rw [a, b]
    exact Nat.mul_le_mul ih (Nat.mul_le_mul_right _ (by omega))
theorem pair_small : ∀ ω : ZP, |step0 ω| ≤ 137 ∧ |step1 ω| ≤ 202 := by decide +kernel
theorem all_orders (k : ℕ) : (pairPower (2 * k) : ℝ) / (2 * k)! ≤ 769 ^ 2 * (4073.81 ^ k / k !) := by
  have key : pairPower (2 * k) * (k ! * 100 ^ k) ≤ 769 ^ 2 * 407381 ^ k * (2 * k)! := by
    rcases lt_or_ge k 21 with h | h
    · rw [pairPower_eq h]; exact low_orders k h
    · have one (ω : ZP × ZP) : (step0 ω.1 + step1 ω.2) ^ (2 * k) ≤ 339 ^ (2 * k) := by
        rw [← (even_two_mul k).pow_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans
          (by linarith [(pair_small ω.1).1, (pair_small ω.2).2])) _
      have all : pairPower (2 * k) ≤ 769 ^ 2 * 339 ^ (2 * k) := by
        simpa [pairPower, sq, ZMod.card] using sum_le_card_nsmul univ _ _ fun ω _ => one ω
      have high : (339 : ℤ) ^ (2 * k) * (k ! * 100 ^ k) ≤ 407381 ^ k * (2 * k)! := by exact_mod_cast high_orders k (by omega)
      calc _ ≤ 769 ^ 2 * 339 ^ (2 * k) * (k ! * 100 ^ k : ℤ) := mul_le_mul_of_nonneg_right all (by positivity)
        _ ≤ _ := by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left high (by positivity)
  have real : (pairPower (2 * k) : ℝ) * (k ! * 100 ^ k) ≤ 769 ^ 2 * 407381 ^ k * (2 * k)! := by exact_mod_cast key
  rw [show (4073.81 : ℝ) = 407381 / 100 by norm_num, div_pow, div_div, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity), mul_comm (100 ^ k : ℝ)]
  exact real
theorem mean_real (f : ZP → ℝ) (h : ∀ ω, 0 ≤ f ω) :
    mean (unif ZP) (fun ω => .ofReal (f ω)) = .ofReal ((∑ ω, f ω) / 769) := by
  unfold mean
  simp only [PMF.uniformOfFintype_apply, tsum_fintype]
  rw [← mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => h _, ENNReal.ofReal_div_of_pos (by norm_num),
    ZMod.card, ENNReal.div_eq_inv_mul]
  norm_num
/-- A symmetric value whose even moments lie below those of a normal value. -/
theorem series_bound {Ω : Type} [Fintype Ω] (W : Ω → ℝ) (e : Ω ≃ Ω) (he : ∀ ω, W (e ω) = -W ω) {c v : ℝ}
    (h : ∀ k, (∑ ω, W ω ^ (2 * k)) / (2 * k)! ≤ c * (v ^ k / k !)) (μ : ℝ) : ∑ ω, exp (μ * W ω) ≤ c * exp (v * μ ^ 2) := by
  have turn : ∑ ω, exp (-(μ * W ω)) = ∑ ω, exp (μ * W ω) :=
    (sum_congr rfl fun ω _ => by rw [he, mul_neg]).trans (e.sum_comp fun ω => exp (μ * W ω))
  have even : ∑ ω, exp (μ * W ω) = ∑ ω, cosh (μ * W ω) := by
    simp only [cosh_eq, ← sum_div, sum_add_distrib, turn]; ring
  have normal := (NormedSpace.expSeries_div_hasSum_exp (v * μ ^ 2)).mul_left c
  rw [← exp_eq_exp_ℝ] at normal
  refine even.trans_le (hasSum_le (fun k => ?_) (hasSum_sum fun ω (_ : ω ∈ univ) => hasSum_cosh (μ * W ω)) normal)
  have := mul_le_mul_of_nonneg_left (h k) (pow_nonneg (sq_nonneg μ) k)
  simp only [mul_pow, ← sum_div, ← mul_sum, pow_mul μ]
  exact le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))
/-- The exponential moments of the two tables, multiplied. -/
theorem pair_mgf (μ : ℝ) : mean (unif ZP) (fun ω => .ofReal (exp (μ * step0 ω))) *
    mean (unif ZP) (fun ω => .ofReal (exp (μ * step1 ω))) ≤ .ofReal (exp (4073.81 * μ ^ 2)) := by
  have bound := series_bound (fun ω : ZP × ZP => ((step0 ω.1 + step1 ω.2 : ℤ) : ℝ)) (Equiv.neg _)
    (fun ω => by rw [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, (tables_odd _).1, (tables_odd _).2, ← neg_add, Int.cast_neg])
    (fun k => by simpa only [pairPower, Int.cast_sum, Int.cast_pow] using all_orders k) μ
  simp only [Int.cast_add, mul_add, exp_add, Fintype.sum_prod_type, ← sum_mul_sum] at bound
  rw [mean_real _ fun _ => (exp_pos _).le, mean_real _ fun _ => (exp_pos _).le,
    ← ENNReal.ofReal_mul (div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (by norm_num)), div_mul_div_comm]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' (by norm_num)).2 (bound.trans_eq (by rw [sq])))
end Graupel.Luck.Hint.Short
