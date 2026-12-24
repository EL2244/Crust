import Glaze.Finer.Game.Proof.Fixed.Plan
import Glaze.Finer.Game.Proof.Premises.Rows
import Glaze.Finer.Pingo.Scores.Proof.Fixed.CentreRing
-- A copy of `Glaze.Game.Proof.Fixed.CentreKey` for cells of 11 bits and more signers.
/-! # The exact `κ⁻¹` and `φ` of a rest that passes, and the roundings of the programs -/
noncomputable section
namespace Glaze.Game.Fixed.Centre
open Finset Real Matrix Common.Negacyclic Glaze.Proof Pingo.Scores.Fixed
open Pingo.Squares (value_conj val_rev)
open Pingo.Relation (whole conj_whole)

theorem value_rev (a : Elt) (j : Fin 256) : value a j.rev = starRingEnd ℂ (value a j) := by
  have e : root j.rev = starRingEnd ℂ (root j) := by
    rw [root, root, ← Complex.exp_conj, ← Complex.exp_periodic (starRingEnd ℂ _), Fin.val_rev, Nat.cast_sub j.2]
    congr 1
    simp only [map_div₀, map_mul, map_add, map_one, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  simp only [value, e, map_sum, map_mul, map_pow, Complex.conj_ofReal]

/-- Real values that agree at conjugate roots are the values of a self-adjoint element. -/
theorem exists_self {F : Fin 256 → ℝ} (h : ∀ j, F j.rev = F j) : ∃ a : Elt, conj a = a ∧ ∀ j, value a j = F j := by
  refine ⟨whole (back fun k => F (k.castLE (by omega))), conj_whole _, fun j => ?_⟩
  rw [value_whole']
  by_cases c : j.val < 128
  · exact congrArg _ (val_back _ ⟨j, c⟩)
  · rw [← val_rev, ← h]; exact congrArg _ (val_back _ ⟨j.rev, by rw [Fin.val_rev]; omega⟩)

variable {r : ℕ} {R : Checked r}

theorem roots {D₀ : ℝ} (hr : R.InRange) (hp : R.Passes 49 44.76 D₀) (hB : R.len ≤ 0.152) : ∃ ι φ : Elt, conj ι = ι ∧ conj φ = φ ∧
    ∀ j, ∃ k : ℝ, value R.kappa j = k ∧ 2⁻¹ ^ 10 ≤ k ∧ k ≤ 0.27 ∧ R.load j ≤ k ^ 2 ∧ value ι j = (k⁻¹ : ℝ) ∧
      value φ j = ((k ^ 2 * (1 + √(1 - R.load j / k ^ 2)))⁻¹ : ℝ) := by
  have e1 : ∀ j, (value R.kappa j.rev).re = (value R.kappa j).re := fun j => by rw [value_rev, Complex.conj_re]
  have e2 : ∀ j, R.load j.rev = R.load j := fun j => by simp only [Checked.load, value_rev, Complex.norm_conj]
  obtain ⟨ι, a1, a2⟩ := exists_self (F := fun j => (value R.kappa j).re⁻¹) fun j => by rw [e1]
  obtain ⟨φ, b1, b2⟩ := exists_self (F := fun j => ((value R.kappa j).re ^ 2 * (1 + √(1 - R.load j / (value R.kappa j).re ^ 2)))⁻¹)
    fun j => by rw [e1, e2]
  refine ⟨ι, φ, a1, b1, fun j => ⟨_, (Complex.conj_eq_iff_re.1 (conj_value hp.1 j)).symm, hp.2.1 j, ?_, ?_, a2 j, b2 j⟩⟩
  · have a := add_le_sum (f := R.kappaSq) (fun _ _ => sq_nonneg _) (mem_univ j) (mem_univ j.rev) (by rw [Ne, Fin.ext_iff, Fin.val_rev]; omega)
    have b := hp.2.2.2.1
    have c : 0 ≤ sd R.kappaSq := sqrt_nonneg _
    have d := pow_le_pow_left₀ hr.2.2.2 hB 2
    rw [avg] at b
    simp only [Checked.kappaSq, e1] at a b
    exact (abs_le_of_sq_le_sq' (by linarith) (by norm_num)).2
  · have a := (div_le_iff₀ (sub_pos.2 hr.2.2.1)).1 (hp.2.2.1 j)
    exact a.trans (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ hr.2.1))

/-- The pull of a vector whose part in the range of `X` has the norm `s` at most. -/
theorem size_regular {σ : ℝ} (hσ : ∀ p, 0 < R.dev p ∧ R.dev p ≤ σ) (σ0 : 0 ≤ σ) {a : Elt} {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h : ∀ j, R.load j * ‖value a j‖ ≤ c) {v : Fin (r * 256) → ℝ}
    (hv : ∀ u, (∑ i, (R.matrix *ᵥ u) i * v i / R.dev i.divNat ^ 2) ^ 2 ≤ s ^ 2 * ∑ i, (R.matrix *ᵥ u) i ^ 2 / R.dev i.divNat ^ 2) :
    size (R.matrix *ᵥ (times a *ᵥ (R.matrixᵀ *ᵥ (weigh R *ᵥ v)))) ≤ σ * c * s := by
  set y := times a *ᵥ (R.matrixᵀ *ᵥ (weigh R *ᵥ v)) with hy
  have q : ∀ t u : Fin (r * 256) → ℝ, ∑ i, t i * u i / R.dev i.divNat ^ 2 = t ⬝ᵥ weigh R *ᵥ u := fun t u =>
    sum_congr rfl fun i _ => by simp only [weigh, mulVec_diagonal]; ring
  have a1 := hv (times (conj a) *ᵥ (R.matrixᵀ *ᵥ (weigh R *ᵥ (R.matrix *ᵥ y))))
  have a2 : (R.matrix *ᵥ (times (conj a) *ᵥ (R.matrixᵀ *ᵥ (weigh R *ᵥ (R.matrix *ᵥ y))))) ⬝ᵥ weigh R *ᵥ v =
      avg fun j => R.load j * ‖value y j‖ ^ 2 := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_mulVec, ← mulVec_transpose, ← times_conj,
      transpose_transpose, ← hy, dotProduct_mulVec, vecMul_transpose, ← q, ← weighted]
    simp only [sq]
  have a3 : (avg fun j => R.load j * ‖value (times (conj a) *ᵥ (R.matrixᵀ *ᵥ (weigh R *ᵥ (R.matrix *ᵥ y)))) j‖ ^ 2) ≤
      c ^ 2 * avg fun j => R.load j * ‖value y j‖ ^ 2 := by
    rw [← avg_mul]
    refine avg_mono fun j => ?_
    have l := load_nonneg R j
    rw [value_times, value_load, value_conj, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg l]
    calc _ = (R.load j * ‖value a j‖) ^ 2 * (R.load j * ‖value y j‖ ^ 2) := by ring
      _ ≤ _ := by gcongr; exact h j
  rw [q, a2, weighted] at a1
  have a4 := a1.trans (mul_le_mul_of_nonneg_left a3 (sq_nonneg s))
  have a0 : 0 ≤ avg fun j => R.load j * ‖value y j‖ ^ 2 := avg_nonneg fun j => mul_nonneg (load_nonneg R j) (sq_nonneg _)
  refine size_le (by positivity) ((matrix_le hσ y).trans ?_)
  generalize (avg fun j => R.load j * ‖value y j‖ ^ 2) = Q at *
  rw [mul_pow, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rcases a0.eq_or_lt with e | p
  · rw [← e]; positivity
  · exact le_of_mul_le_mul_right (by linarith) p

theorem up_near (x : ℤ) (s : ℕ) : |(Spec.nearestUp x (s + 1) : ℝ) - x / 2 ^ (s + 1)| ≤ 1 / 2 := by
  have p : (0 : ℤ) < 2 ^ (s + 1) := by positivity
  have h1 : (Spec.nearestUp x (s + 1) : ℝ) * 2 ^ (s + 1) ≤ x + 2 ^ s := by exact_mod_cast Int.ediv_mul_le _ p.ne'
  have h2 : (x : ℝ) + 2 ^ s < (Spec.nearestUp x (s + 1) + 1) * 2 ^ (s + 1) := by exact_mod_cast Int.lt_ediv_add_one_mul_self _ p
  rw [sub_div' (by positivity), abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ (s + 1) by positivity), div_le_iff₀ (by positivity), abs_le]
  rw [pow_succ] at *
  constructor <;> linarith

theorem nearest_near (x : ℤ) (s : ℕ) : |(Spec.nearest x (s + 1) : ℝ) - x / 2 ^ (s + 1)| ≤ 1 / 2 := by
  have e : (Spec.nearest x (s + 1) : ℝ) - x / 2 ^ (s + 1) = x.sign * (Spec.nearestUp |x| (s + 1) - (|x| : ℤ) / 2 ^ (s + 1)) := by
    rw [mul_sub, ← mul_div_assoc, ← Int.cast_mul, ← Int.cast_mul, Int.sign_mul_abs]; rfl
  have b : |(x.sign : ℝ)| ≤ 1 := by rcases x.sign_trichotomy with h | h | h <;> simp [h]
  rw [e, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) b).trans (up_near _ _)

theorem cut_near (x d : ℤ) (hd : 0 < d) : |((x.tdiv d : ℤ) : ℝ) - x / d| ≤ 1 := by
  have d' : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (x : ℝ) = d * (x.tdiv d : ℤ) + (x.tmod d : ℤ) := by exact_mod_cast (Int.mul_tdiv_add_tmod x d).symm
  have h1 : ((x.tmod d : ℤ) : ℝ) < d := by exact_mod_cast Int.tmod_lt_of_pos x hd
  have h2 : -(d : ℝ) < (x.tmod d : ℤ) := by exact_mod_cast Int.lt_tmod_of_pos x hd
  rw [sub_div' d'.ne', abs_div, abs_of_pos d', div_le_one d', abs_le]
  constructor <;> linarith

theorem wide_near (a b : Fin 256 → ℤ) (k : Fin 256) : |(Spec.wide a b k : ℝ) - (mul b a k : ℤ) / 2 ^ 96| ≤ 128 := by
  rw [Spec.wide, mul, Int.cast_sum, Int.cast_sum, sum_div, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (1 / 2) fun e _ => nearest_near _ 95).trans_eq (by norm_num))

theorem rows_var : ∀ ρ ∈ rows, 0 < ρ.T' ∧ 256 * ρ.T' < ρ.dev₁ ^ 2 ∧ ρ.T' * 4092 ^ 2 + 256 * (12 * ρ.T') < 12 * ρ.dev₂ ^ 2 ∧
    0 < ρ.D ∧ ρ.D ≤ 2520 ∧ (Spec.variance ρ false).1 ≤ 53666 ^ 2 * ρ.T' ∧ (Spec.variance ρ true).1 ≤ 12 * (Spec.variance ρ false).1 ∧
    1200 * (Spec.variance ρ false).1 ≤ 3844 * (Spec.variance ρ true).1 ∧ (Spec.variance ρ true).1 ≤ 9317 ^ 2 * (12 * ρ.T') := by decide +kernel

theorem len_mem {ρ : Row} (h : ρ ∈ rows) : 0 ≤ ρ.B ∧ ρ.B ≤ 0.152 := by
  have s := (Prem.rowFacts h).scale
  have b : (ρ.bt : ℝ) ≤ 1520 := by exact_mod_cast (by decide : ∀ ρ ∈ rows, ρ.bt ≤ 1520) ρ h
  refine ⟨div_nonneg (Int.cast_nonneg (Int.floor_nonneg.2 (by positivity))) s.le, ?_⟩
  rw [Row.B, Row.b, div_le_iff₀ s]
  nlinarith [Int.floor_le (ρ.scale * ρ.bt / 10000)]

end Glaze.Game.Fixed.Centre
