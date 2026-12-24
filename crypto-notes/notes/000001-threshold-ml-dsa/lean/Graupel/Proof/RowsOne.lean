import Graupel.Proof.RowsWave
import Graupel.Proof.WeightsNum
open Common Graupel.Reshare.Range
noncomputable section
namespace Graupel.Proof.Rows
open Classical Finset Function Real
open Graupel.Reshare.Range (chance chance_eq)
open Graupel.Proof.Sign (Premises printed)
open Graupel.Proof.Weights (each_push each_unif chance_map)
open scoped ENNReal
variable {α β : Type}

theorem map_equiv (p : PMF α) (e : α ≃ β) (y : β) : p.map e y = p (e.symm y) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm y) fun a h => if_neg fun k => h (by simp [k])]; simp
theorem map_unif [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) : (unif α).map e = unif β :=
  ext_mean fun g => (mean_map ..).trans (mean_unif_congr e g)
theorem parts_swap (p : PMF ℤ) : (partsOf p).map (fun v k a => v a k) = each 15360 fun _ => each 4 fun _ => p := by
  ext y
  refine (map_equiv _ (Equiv.piComm fun _ _ => ℤ) y).trans ?_
  simp only [partsOf, coefficientsOf, each_apply]
  exact prod_comm
theorem parts_blocks (p : PMF ℤ) : (partsOf p).map blocks = each 15360 fun _ => (each 4 fun _ => p).map mu := by
  rw [each_push, ← parts_swap, PMF.map_comp]; rfl
theorem key_law (s : ℝ) : (skSecrets s).map seedOf =
    (each 3 fun _ => each 15360 fun _ => (each 4 fun _ => gauss s).map mu).map keyOf := by
  rw [← parts_blocks, each_push, PMF.map_comp]
  refine ext_mean fun g => ?_
  simp only [skSecrets, mean_map, mean_bind', mean_pure', key_eq, mean_const]; rfl
theorem unif_keys : unif GeneratorSeed = (each 3 fun _ => each 15360 fun _ => unif (Fin 2 → ZP)).map keyOf := by
  simp only [each_unif]; exact (map_unif (.ofBijective _ keyOf_bijective)).symm
theorem each_le {n : ℕ} {p p' : PMF α} {c : ℝ≥0∞} (h : ∀ a, p a ≤ c * p' a) (v : Fin n → α) :
    (each n fun _ => p) v ≤ c ^ n * (each n fun _ => p') v := by
  rw [each_apply, each_apply]
  exact (prod_le_prod' fun i _ => h (v i)).trans_eq (by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin])
theorem factor_le : ((1 + 769 ^ 2 * exp (-1056.5)) ^ 15360) ^ 3 ≤ 1 + (2 : ℝ) ^ (-1480 : ℝ) := by
  have small : exp (-1056.5) ≤ 2 ^ (-1480 : ℝ) / 2 ^ 40 := by
    rw [← rpow_natCast, ← rpow_sub two_pos, rpow_def_of_pos two_pos, exp_le_exp]
    push_cast; linarith [log_two_lt_d9]
  have one : (2 : ℝ) ^ (-1480 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
  have pos := exp_pos (-1056.5)
  generalize exp (-1056.5) = x at small pos
  have := abs_exp_sub_one_le (x := 46080 * (769 ^ 2 * x)) (by rw [abs_of_pos (by positivity)]; linarith)
  rw [abs_of_pos (a := 46080 * _) (by positivity)] at this
  rw [← pow_mul]
  refine (pow_le_pow_left₀ (by positivity) ((add_comm ..).trans_le (add_one_le_exp _)) _).trans ?_
  rw [← exp_nat_mul]
  push_cast; linarith [(abs_le.1 this).2]
theorem chance_near {p p' : PMF α} {x ε : ℝ} {a b : ℕ} (h : ∀ v, p v ≤ .ofReal x * p' v) (hx : 0 ≤ x) (hε : 0 ≤ ε)
    (le : (x ^ a) ^ b ≤ 1 + ε) (E) : Reshare.Range.chance (each b fun _ => each a fun _ => p) E ≤
      Reshare.Range.chance (each b fun _ => each a fun _ => p') E + .ofReal ε := by
  rw [chance_eq, chance_eq]
  refine (mean_law_le (each_le (each_le h)) _).trans ?_
  rw [← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_pow (by positivity)]
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal le) _).trans ?_
  rw [ENNReal.ofReal_add zero_le_one hε, ENNReal.ofReal_one, add_mul, one_mul]
  exact add_le_add_right (mul_le_of_le_one_right' (mean_le _ fun _ _ => ind_le_one _)) _
theorem near_held : Near 284.3 (2 ^ (-1480 : ℝ)) := fun E => by
  show Reshare.Range.chance _ E ≤ Reshare.Range.chance _ E + _
  rw [key_law, unif_keys, chance_map, chance_map]
  exact chance_near block_near (by positivity) (by positivity) factor_le _
theorem near_mono {s ε ε' : ℝ} (h : Near s ε) (le : ε ≤ ε') : Near s ε' :=
  fun E => (h E).trans (add_le_add_right (ENNReal.ofReal_le_ofReal le) _)
theorem one_held : One := ⟨near_held, near_mono near_held (rpow_le_rpow_of_exponent_le one_le_two (by norm_num))⟩
end Graupel.Proof.Rows
