import Moulin.Engine.Ring
/-! # An extension field of degree 4, and interpolation

F4 = F_P[Z]/(Z^4 - 7) has about 2^176 elements, each written as four values mod P, the coefficient of Z^0 first. It
carries the folds of `Deal`, and no bound is stated over it. The chance 2^-329 of majority Moulin's batched check is
proved over the field of degree 8 in `MoulinMajority.Model.CheckField`. -/
noncomputable section
namespace Moulin.Engine.Maj
open Classical Finset Polynomial
variable {ι K V : Type}

theorem no_root (b : Fp) : b ^ 2 ≠ 7 ∧ b ^ 2 ≠ -7 := by
  have key (a : Fp) (ha : a ≠ 0) (h1 : a ^ 8238285127680 ≠ 1) : b ^ 2 ≠ a := fun h => by
    have hb : b ≠ 0 := fun e => ha (by rw [← h, e, zero_pow two_ne_zero])
    exact h1 (by rw [← h, ← pow_mul]; exact ZMod.pow_card_sub_one_eq_one hb)
  refine ⟨key 7 (by decide : (7 : ZMod 16476570255361) ≠ 0) ?_, key (-7) (by decide : (-7 : ZMod 16476570255361) ≠ 0) ?_⟩
  · show ¬ (7 : ZMod 16476570255361) ^ 8238285127680 = 1
    reduce_mod_char; decide
  · rw [Even.neg_pow ⟨4119142563840, rfl⟩]
    show ¬ (7 : ZMod 16476570255361) ^ 8238285127680 = 1
    reduce_mod_char; decide
theorem seven_irreducible : Irreducible (X ^ 4 - C 7 : Fp[X]) := by
  refine X_pow_mul_sub_C_irreducible (n := 2) (m := 2)
    (X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b => (no_root b).1) fun E _ _ x hx => ?_
  have hi : IsIntegral Fp x := not_not.mp fun h => by
    simpa only [degree_zero, degree_X_pow_sub_C two_pos, WithBot.natCast_ne_bot] using
      congr_arg degree (hx.symm.trans (dif_neg h))
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => (no_root (Algebra.norm Fp b)).2 ?_
  rw [← map_pow, hb, ← IntermediateField.adjoin.powerBasis_gen hi, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  simp [IntermediateField.minpoly_gen, hx]
instance : Fact (Irreducible (X ^ 4 - C 7 : Fp[X])) := ⟨seven_irreducible⟩
/-- The field F_P[Z]/(Z^4 - 7). -/
abbrev F4 := AdjoinRoot (X ^ 4 - C 7 : Fp[X])
/-- The basis 1, Z, Z^2, Z^3. -/
def basis4 : Module.Basis (Fin 4) Fp F4 :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C (7 : Fp) four_ne_zero)).basis.reindex (finCongr natDegree_X_pow_sub_C)
/-- The four coordinates of an element of F4. The inverse map is elem4. -/
def vals4 : F4 ≃ₗ[Fp] (Fin 4 → Fp) := basis4.equivFun
/-- The element with four given coefficients. -/
abbrev elem4 : (Fin 4 → Fp) ≃ₗ[Fp] F4 := vals4.symm
instance instFintypeF4 : Fintype F4 := .ofEquiv _ elem4.toEquiv

/-- The Lagrange weight at r of the point x a among the points x b, for b in s. -/
def weightAt [_root_.Field K] [Algebra Fp K] (s : Finset ι) (x : ι → Fp) (a : ι) (r : K) : K :=
  ∏ b ∈ s.erase a, (r - algebraMap Fp K (x b)) * algebraMap Fp K (x a - x b)⁻¹
/-- The value at r of the polynomial of degree below the size of s that takes the value v a at the point x a. -/
def through [_root_.Field K] [Algebra Fp K] [AddCommGroup V] [Module K V] (s : Finset ι) (x : ι → Fp) (v : ι → V) (r : K) : V :=
  ∑ a ∈ s, weightAt s x a r • v a
end Moulin.Engine.Maj
