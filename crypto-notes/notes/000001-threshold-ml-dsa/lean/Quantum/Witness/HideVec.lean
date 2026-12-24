import Quantum.Proof.BaseForm
/-! # One slot over M points with the answer in the minus state

All vectors met are a u + b m, where u is uniform and m is its part on a set T of points. -/
noncomputable section
namespace Quantum.Hiding.Wit
open Classical Matrix Finset

abbrev regs (M : ℕ) : Regs := { X := Fin M, V := ZMod 2, W := Unit, K := 1 }
variable {M : ℕ}
def sign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1
theorem sign_sub_one (a : ZMod 2) : sign (a - 1) = -sign a := by
  have h : a = 0 ∨ a = 1 := by revert a; decide
  have e : (0 : ZMod 2) - 1 ≠ 0 := by decide
  rcases h with rfl | rfl
  · simp only [sign, if_neg e, if_true]
  · simp [sign]
theorem sign_sq (a : ZMod 2) : sign a ^ 2 = 1 := by unfold sign; split_ifs <;> simp
/-- The vector with the real weight w x at the point x, in the minus state. -/
def vec (w : Fin M → ℝ) : (regs M).Basis → ℂ := fun z => ((w (z.1 0) * sign (z.2.1 0) / √2 : ℝ) : ℂ)
theorem sum_basis (F : Fin M → ZMod 2 → ℂ) : ∑ z : (regs M).Basis, F (z.1 0) (z.2.1 0) = ∑ x, ∑ a, F x a := by
  rw [Fintype.sum_prod_type, ← (Equiv.funUnique (Fin 1) (Fin M)).symm.sum_comp]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, ← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp]
  simp
theorem dot_vec (w w' : Fin M → ℝ) : star (vec w) ⬝ᵥ vec w' = ((∑ x, w x * w' x : ℝ) : ℂ) := by
  have := sum_basis (M := M) fun x a => ((w x * sign a / √2 * (w' x * sign a / √2) : ℝ) : ℂ)
  simp only [dotProduct, Pi.star_apply, vec, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [this]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  have h (a : ZMod 2) : (w x * sign a / √2 * (w' x * sign a / √2) : ℝ) = w x * w' x / 2 := by
    have := sign_sq a; have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp
    rw [this, Real.sq_sqrt zero_le_two]; ring
  have h' (a : ZMod 2) : ((w x : ℂ) * sign a / (√2 : ℝ) * (w' x * sign a / (√2 : ℝ))) = w x * w' x / 2 := by exact_mod_cast h a
  simp only [h', sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  push_cast; ring
theorem mass_vec (w : Fin M → ℝ) : mass (vec w) = ∑ x, w x ^ 2 := by
  have := (mass_eq_dot (vec w)).trans (dot_vec w w)
  simpa [sq] using Complex.ofReal_injective this
/-- A layer turns the sign at the points whose value is 1. -/
theorem shift_vec (T : Fin M → Bool) (w : Fin M → ℝ) :
    shift (S := regs M) {0} (fun x => if T x then 1 else 0) (vec w) = vec fun x => if T x then -w x else w x := by
  funext z
  simp only [shift, vec, mem_singleton, if_true]
  cases T (z.1 0) <;> simp [sign_sub_one]
/-- The uniform weights. -/
def flat (M : ℕ) : Fin M → ℝ := fun _ => 1 / √M
theorem sum_flat_sq [NeZero M] : ∑ x, flat M x ^ 2 = 1 := by
  have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  simp [flat, Real.sq_sqrt (Nat.cast_nonneg M), this]
theorem mass_flat [NeZero M] : mass (vec (flat M)) = 1 := by rw [mass_vec, sum_flat_sq]
theorem vec_sub (w w' : Fin M → ℝ) : vec w - vec w' = vec fun x => w x - w' x := by
  funext z; simp only [vec, Pi.sub_apply]; push_cast; ring
theorem vec_add (w w' : Fin M → ℝ) : vec w + vec w' = vec fun x => w x + w' x := by
  funext z; simp only [vec, Pi.add_apply]; push_cast; ring
theorem smul_vec (c : ℝ) (w : Fin M → ℝ) : (c : ℂ) • vec w = vec fun x => c * w x := by
  funext z; simp only [vec, Pi.smul_apply, smul_eq_mul]; push_cast; ring

section
variable {S : Regs} {u : S.Basis → ℂ}
/-- The projection on u. -/
def proj (u : S.Basis → ℂ) : Matrix S.Basis S.Basis ℂ := vecMulVec u (star u)
theorem proj_mulVec (ψ : S.Basis → ℂ) : proj u *ᵥ ψ = (star u ⬝ᵥ ψ) • u := by
  rw [proj, vecMulVec_mulVec]; funext z; simp [mul_comm]
theorem proj_herm : (proj u)ᴴ = proj u := by simp [proj, conjTranspose_vecMulVec]
theorem proj_sq (h : mass u = 1) : proj u * proj u = proj u := by
  have : star u ⬝ᵥ u = 1 := by rw [← mass_eq_dot, h]; rfl
  rw [proj, vecMulVec_mul_vecMulVec, this, one_smul]
/-- The test whether the vector is still u: outcome 0 says yes. -/
def test (u : S.Basis → ℂ) : Fin 2 → Matrix S.Basis S.Basis ℂ := ![proj u, 1 - proj u]
theorem test_keeps (h : mass u = 1) : ∑ i, (test u i)ᴴ * test u i = 1 := by
  simp [test, Fin.sum_univ_two, proj_herm, proj_sq h, conjTranspose_sub, sub_mul, mul_sub]
theorem mass_test_zero (h : mass u = 1) (ψ : S.Basis → ℂ) : mass (test u 0 *ᵥ ψ) = ‖star u ⬝ᵥ ψ‖ ^ 2 := by
  show mass (proj u *ᵥ ψ) = _
  rw [proj_mulVec, mass_smul, h, mul_one]
theorem mass_test_one (h : mass u = 1) (ψ : S.Basis → ℂ) : mass (test u 1 *ᵥ ψ) = mass ψ - ‖star u ⬝ᵥ ψ‖ ^ 2 := by
  have := sum_mass_op (test_keeps h) ψ
  rw [Fin.sum_univ_two, mass_test_zero h] at this
  linarith
/-- The reflection about u. -/
def turn (u : S.Basis → ℂ) : Fin 1 → Matrix S.Basis S.Basis ℂ := fun _ => proj u + proj u - 1
theorem turn_keeps (h : mass u = 1) : ∑ i, (turn u i)ᴴ * turn u i = 1 := by
  simp [turn, proj_herm, proj_sq h, conjTranspose_sub, sub_mul, mul_sub, add_mul, mul_add]
theorem turn_mulVec (i) (ψ : S.Basis → ℂ) : turn u i *ᵥ ψ = (star u ⬝ᵥ ψ) • u + (star u ⬝ᵥ ψ) • u - ψ := by
  rw [turn, sub_mulVec, add_mulVec, one_mulVec, proj_mulVec]
end
theorem turn_vec (i) (w : Fin M → ℝ) :
    turn (vec (flat M)) i *ᵥ vec w = vec fun x => 2 * (∑ y, flat M y * w y) * flat M x - w x := by
  rw [turn_mulVec, dot_vec, smul_vec, vec_add, vec_sub]
  congr 1; funext x; ring
theorem test_vec_zero [NeZero M] (w : Fin M → ℝ) : mass (test (vec (flat M)) 0 *ᵥ vec w) = (∑ y, flat M y * w y) ^ 2 := by
  rw [mass_test_zero mass_flat, dot_vec, Complex.norm_real, Real.norm_eq_abs, sq_abs]
theorem test_vec_one [NeZero M] (w : Fin M → ℝ) :
    mass (test (vec (flat M)) 1 *ᵥ vec w) = ∑ x, w x ^ 2 - (∑ y, flat M y * w y) ^ 2 := by
  rw [mass_test_one mass_flat, dot_vec, Complex.norm_real, Real.norm_eq_abs, sq_abs, mass_vec]
/-- The weights a u + b m, where m is the part of u at the point s. -/
def mix (s : Fin M) (a b : ℝ) : Fin M → ℝ := fun x => (a + if x = s then b else 0) / √M
theorem flat_eq (s : Fin M) : flat M = mix s 1 0 := by funext x; simp [flat, mix]
theorem flip_mix (s : Fin M) (a b : ℝ) :
    (fun x => if decide (x = s) then -mix s a b x else mix s a b x) = mix s a (-(2 * a + b)) := by
  funext x; by_cases h : x = s <;> simp [mix, h]; ring
theorem dot_mix [NeZero M] (s : Fin M) (a b : ℝ) : ∑ y, flat M y * mix s a b y = a + b / M := by
  have h : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have e (y) : flat M y * mix s a b y = (a + if y = s then b else 0) / M := by
    rw [flat, mix, div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg M)]
  simp only [e, ← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true]
  field_simp
theorem turn_mix [NeZero M] (i) (s : Fin M) (a b : ℝ) :
    turn (vec (flat M)) i *ᵥ vec (mix s a b) = vec (mix s (a + 2 * b / M) (-b)) := by
  rw [turn_vec, dot_mix]
  congr 1; funext x
  by_cases h : x = s <;> simp [mix, flat, h] <;> ring
end Quantum.Hiding.Wit
