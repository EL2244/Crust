import Common.Tools.StatDist
import Graupel.Statement.IdealKeygen.Written
/-! # Graupel after the ideal key generation: the seed ρ of the specification is near uniform -/
noncomputable section
namespace Graupel.IdealKeygen.Written
open Classical Finset Function Common
open scoped ENNReal
set_option maxRecDepth 100000
theorem bytes_mod {n m : ℕ} (h : bytes n = bytes m) : n % 256 ^ 32 = m % 256 ^ 32 := by
  have form (n : ℕ) : finFunctionFinEquiv.symm (⟨n % 256 ^ 32, Nat.mod_lt _ (by positivity)⟩ : Fin (256 ^ 32)) = bytes n := by
    refine funext fun i => Fin.ext ((finFunctionFinEquiv_symm_apply_val ..).trans ?_)
    show n % 256 ^ 32 / 256 ^ i.val % 256 = n / 256 ^ i.val % 256
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self n, ← pow_succ, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ i.2)]
  exact congrArg Fin.val (finFunctionFinEquiv.symm.injective ((form n).trans (h.trans (form m).symm)))
variable (P : ℕ) [NeZero P]
/-- The number whose digits are the first ten values. -/
def low (ω : Fin 12 → Fin P) : ℕ := ∑ k : Fin 10, ω (k.castLE (by decide)) * P ^ k.val
omit [NeZero P] in
theorem card_le (y : Key) : Fintype.card ((fun ω => bytes (low P ω)) ⁻¹' {y}) ≤ (P ^ 10 / 256 ^ 32 + 1) * P ^ 2 := by
  have form (ω : Fin 12 → Fin P) : low P ω = finFunctionFinEquiv fun k : Fin 10 => ω (k.castLE (by decide)) :=
    (finFunctionFinEquiv_apply _).symm
  have small (ω : Fin 12 → Fin P) : low P ω / 256 ^ 32 < P ^ 10 / 256 ^ 32 + 1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right ((form ω).trans_le (Fin.is_lt _).le))
  let f (ω : (fun ω => bytes (low P ω)) ⁻¹' {y}) : Fin (P ^ 10 / 256 ^ 32 + 1) × (Fin 2 → Fin P) :=
    (⟨_, small ω.1⟩, fun j => ω.1 (Fin.natAdd 10 j))
  refine (Fintype.card_le_of_injective f fun ω ω' e => Subtype.ext ?_).trans_eq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
  have top : low P ω.1 / 256 ^ 32 = low P ω'.1 / 256 ^ 32 := congrArg (·.1.val) e
  have same : low P ω.1 = low P ω'.1 := by
    rw [← Nat.div_add_mod (low P ω.1) (256 ^ 32), top, bytes_mod (ω.2.trans ω'.2.symm), Nat.div_add_mod]
  have first := finFunctionFinEquiv.injective (Fin.ext ((form _).symm.trans (same.trans (form _))))
  refine funext fun k => Fin.addCases (m := 10) (n := 2) (motive := fun k => ω.1 k = ω'.1 k) (fun i => ?_) (fun j => ?_) k
  exacts [congrFun first i, congrFun (congrArg Prod.snd e) j]
theorem distance_le : statDist ((unif (Fin 12 → Fin P)).map fun ω => bytes (low P ω)) (unif Key) ≤ 256 ^ 32 / (P : ℝ) ^ 10 := by
  have pos : (0 : ℝ) < P := Nat.cast_pos.2 (NeZero.pos P)
  have keys : Fintype.card Key = 256 ^ 32 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have one (y : Key) : (unif (Fin 12 → Fin P)).map (fun ω => bytes (low P ω)) y - unif Key y ≤ .ofReal (1 / (P : ℝ) ^ 10) := by
    refine tsub_le_iff_left.2 (((PMF.toOuterMeasure_apply_singleton ..).symm.trans ((PMF.toOuterMeasure_map_apply ..).trans
      (PMF.toOuterMeasure_uniformOfFintype_apply _))).trans_le ?_)
    have a : (Fintype.card ((fun ω => bytes (low P ω)) ⁻¹' {y}) : ℝ) ≤ ((P : ℝ) ^ 10 / 256 ^ 32 + 1) * P ^ 2 := by
      refine (Nat.cast_le.2 (card_le P y)).trans ?_
      have := Nat.cast_div_le (α := ℝ) (m := P ^ 10) (n := 256 ^ 32)
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow P 2]
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
      exact mul_le_mul_of_nonneg_right (add_le_add this le_rfl) (by positivity)
    rw [PMF.uniformOfFintype_apply, keys, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_natCast (P ^ 12), ← ENNReal.ofReal_natCast (256 ^ 32), ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 (pow_pos (NeZero.pos P) _)),
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right a (by positivity)).trans_eq ?_)
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    generalize (256 : ℝ) ^ 32 = m
    by_cases z : m = 0
    · subst z; field_simp
    · field_simp
  refine (statDist_le_iff (by positivity)).2 ((ENNReal.tsum_le_tsum one).trans_eq ?_)
  rw [tsum_fintype, sum_const, card_univ, keys, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    Nat.cast_pow, Nat.cast_ofNat, mul_one_div]
theorem near : Near := (distance_le 16476570255361).trans (by
  rw [Real.rpow_neg zero_le_two, show (183 : ℝ) = (183 : ℕ) by norm_num, Real.rpow_natCast]; norm_num)
end Graupel.IdealKeygen.Written
