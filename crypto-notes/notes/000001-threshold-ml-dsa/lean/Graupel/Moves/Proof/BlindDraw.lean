import Common.Tools.GaussShift
import Graupel.Moves.Proof.SumPlan
import Graupel.Proof.RealRing
import Graupel.Proof.RoundTable
import Graupel.Proof.TextLaw
/-! # One list: the last blind with the weighted errors, against the flood -/
noncomputable section
namespace Graupel.Reshare.Moves.Blind
open Classical Finset Function Common Graupel.Proof Real
open scoped ENNReal
variable {β : Type} {a : ℝ}

theorem renyi_of_ratio (ha : 1 < a) {k : ℝ≥0∞} {p p' : PMF β} (h : RatioLe k p p') (q : PMF β) :
    renyi a p q ≤ k ^ a * renyi a p' q := by
  rw [renyi_eq_sum, renyi_eq_sum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (h x) (by linarith)) _
/-- The weighted errors are integers of size at most 2 ^ 38. -/
theorem weighted_small {T : Table} {x : RQ} (short : ∀ z, Tamper.ShortBy ringElement ((zeroRow T z).1 + (zeroRow T z).2 * x))
    {w : Weights} (hw : ∀ l k, |w l k| ≤ 128) : ∃ t : Fin 40 → ℤ, (∀ l, |t l| ≤ 2 ^ 38) ∧ listOf T w (x, 0) = fun l => (t l : ZQ) := by
  choose v size e using short
  have one (z k) : |v z k| ≤ 42200 :=
    abs_le_of_sq_le_sq ((single_le_sum (f := fun k => v z k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)).trans (size z)) (by norm_num)
  refine ⟨fun l => ∑ z : Fin 3, ∑ k : Fin (60 * 256), w l ⟨15360 * z + k, by omega⟩ * v z k, fun l => ?_, funext fun l => ?_⟩
  · refine ((abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul _ _ (15360 * (128 * 42200)) fun z _ => (abs_sum_le_sum_abs ..).trans
      ((sum_le_card_nsmul _ _ (128 * 42200) fun k _ => ?_).trans (by simp)))).trans (by simp)
    exact (abs_mul ..).trans_le (mul_le_mul (hw ..) (one ..) (abs_nonneg _) (by norm_num))
  · simp only [listOf, e, Actual.coef_red, Pi.zero_apply, zero_add, Int.cast_sum, Int.cast_mul]
/-- The blinds of a dealer lie within a small factor of discrete Gaussians. -/
theorem blinds_near : RatioLe (.ofReal (exp (40 * Round.factor .blind))) ((unif Deal.Blinds).map fun u l => blind (u l))
    (each 40 fun _ => gauss NoiseDraw.blind.deviation) := by
  have one := Text.sums_law (β := Fin 16 → Fin 256) (n := 27) tableScan (NoiseDraw.weights .blind)
    (by simp [NoiseDraw.weights, chainWeights])
  have near : RatioLe (.ofReal (exp (Round.factor .blind))) ((unif BlindBytes).map blind) (gauss NoiseDraw.blind.deviation) := by
    rw [show (unif BlindBytes).map blind = _ from one, ← Text.draw_scan, NoiseDraw.deviation,
      show NoiseDraw.blind.bits = 0 from rfl, pow_zero, div_one]
    exact Round.chain_near .blind
  rw [Text.unif_pi, ← Lock.each_pmf_map (fun _ => unif BlindBytes) fun _ => blind]
  refine (ratioLe_each_pow 40 fun _ => near).mono (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]; rfl
theorem factor_le : Round.factor .blind ≤ 1 / 2 ^ 90 := by
  have a : (2 : ℝ) ^ (-104.04 : ℝ) ≤ 2 ^ (-((100 : ℕ) : ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have b : (2 : ℝ) ^ (-104.61 : ℝ) ≤ 2 ^ (-((100 : ℕ) : ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [rpow_neg (by norm_num) ((100 : ℕ) : ℝ), rpow_natCast] at a b
  simp only [Round.factor, Round.draws]
  norm_num at a b ⊢
  linarith
theorem shift_cast {A : Type} [AddCommGroupWithOne A] (p : PMF β) (b : β → Fin 40 → ℤ) (t : Fin 40 → ℤ) :
    p.map (fun u => (fun l => (b u l : A)) + fun l => (t l : A)) = ((p.map b).map (· + t)).map fun v l => (v l : A) := by
  rw [PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · p) (funext fun u => funext fun l => (Int.cast_add ..).symm)
theorem exact_eq {T : Table} {x : RQ} {w : Weights} {t : Fin 40 → ℤ} (e : listOf T w (x, 0) = fun l => (t l : ZQ)) :
    Sums.Box.exact x T w = (((unif Deal.Blinds).map fun u l => blind (u l)).map (· + t)).map fun v l => (v l : ZQ) := by
  rw [← shift_cast, ← e]; rfl
theorem cost_le {s : ℝ} (wide : 2 ^ 74 ≤ s) : 40 * Round.factor .blind * ((270000 : ℕ) + 1) +
    ((270000 : ℕ) + 1) * ((270000 : ℕ) + 1 - 1) * (40 * (2 ^ 38) ^ 2) / (2 * s ^ 2) ≤ 1 / 2 ^ 31 := by
  have : ((270000 : ℕ) + 1 : ℝ) * ((270000 : ℕ) + 1 - 1) * (40 * (2 ^ 38) ^ 2) / (2 * s ^ 2) ≤
      ((270000 : ℕ) + 1 : ℝ) * ((270000 : ℕ) + 1 - 1) * (40 * (2 ^ 38) ^ 2) / (2 * (2 ^ 74) ^ 2) := by gcongr
  have f := factor_le
  norm_num at this f ⊢
  linarith
/-- At the order 270,001, one list costs the factor exp (2 ^ -31). -/
theorem renyi_list {T : Table} {x : RQ} (short : ∀ z, Tamper.ShortBy ringElement ((zeroRow T z).1 + (zeroRow T z).2 * x))
    {w : Weights} (hw : ∀ l k, |w l k| ≤ 128) :
    renyi ((270000 : ℕ) + 1) (Sums.Box.exact x T w) Deal.flooding ≤ .ofReal (exp (1 / 2 ^ 31)) := by
  obtain ⟨t, size, e⟩ := weighted_small short hw
  have ha : (1 : ℝ) < (270000 : ℕ) + 1 := by norm_num
  have wide : (2 : ℝ) ^ 74 ≤ NoiseDraw.blind.deviation := (Round.dev_range .blind).1
  have norm : ∑ l, (t l : ℝ) ^ 2 ≤ 40 * (2 ^ 38) ^ 2 := (sum_le_card_nsmul _ _ ((2 ^ 38) ^ 2) fun l _ => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast size l) 2).trans (by simp)
  rw [exact_eq e, Deal.flooding]
  refine (renyi_map ha ..).trans ((renyi_of_ratio ha (blinds_near.map _) _).trans ?_)
  refine (mul_le_mul_right (Gauss.renyi_shift (lt_of_lt_of_le (by positivity) wide).ne' ha t norm).1 _).trans ?_
  rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← ENNReal.ofReal_mul (by positivity), ← exp_mul, ← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (cost_le wide))
end Graupel.Reshare.Moves.Blind
