import Moulin.Engine.Ring
/-! # The extension field of the batched check

The check that all opened relations are true runs over Kp = F_P[Z]/(Z^8 - 7), a field of about 2^351 elements, so that
a false relation survives a random challenge only with a chance near 2^-329. An element is written as eight values mod
P, the coefficient of Z^0 first. -/
open Moulin
noncomputable section
namespace MoulinMajority.Check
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
theorem two_pow_irreducible {F : Type} [_root_.Field F] {a : F} (h : ∀ b : F, b ^ 2 ≠ a ∧ b ^ 2 ≠ -a) :
    ∀ k : ℕ, Irreducible (X ^ (2 ^ (k + 1)) - C a : F[X])
  | 0 => X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b => (h b).1
  | k + 1 => by
    rw [pow_succ' 2 (k + 1)]
    refine X_pow_mul_sub_C_irreducible (n := 2) (m := 2 ^ (k + 1)) (two_pow_irreducible h k) fun E _ _ x hx => ?_
    have hi : IsIntegral F x := not_not.mp fun h' => by
      simpa only [degree_zero, degree_X_pow_sub_C (pow_pos two_pos (k + 1)), WithBot.natCast_ne_bot] using
        congr_arg degree (hx.symm.trans (dif_neg h'))
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => (h (Algebra.norm F b)).2 ?_
    rw [← map_pow, hb, ← IntermediateField.adjoin.powerBasis_gen hi, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    have e : Even (2 ^ (k + 1)) := ⟨2 ^ k, by ring⟩
    have z : ¬ 0 = 2 ^ (k + 1) := (pow_pos two_pos _).ne
    simp [IntermediateField.minpoly_gen, hx, e.neg_one_pow, z]
theorem seven_irreducible : Irreducible (X ^ 8 - C 7 : Fp[X]) := two_pow_irreducible no_root 2
instance : Fact (Irreducible (X ^ 8 - C 7 : Fp[X])) := ⟨seven_irreducible⟩
/-- The field F_P[Z]/(Z^8 - 7). -/
abbrev Kp := AdjoinRoot (X ^ 8 - C 7 : Fp[X])
/-- The basis 1, Z, ..., Z^7. -/
def basisKp : Module.Basis (Fin 8) Fp Kp :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C (7 : Fp) (by decide : 8 ≠ 0))).basis.reindex (finCongr natDegree_X_pow_sub_C)
/-- The eight coordinates of an element of Kp. The inverse map is ofCoords. -/
def coords : Kp ≃ₗ[Fp] (Fin 8 → Fp) := basisKp.equivFun
/-- The element with eight given coefficients. -/
abbrev ofCoords : (Fin 8 → Fp) ≃ₗ[Fp] Kp := coords.symm
instance instFintypeF4 : Fintype Kp := .ofEquiv _ ofCoords.toEquiv

/-- The Lagrange weight at r of the point x a among the points x b, for b in s. -/
def weightAt [_root_.Field K] [Algebra Fp K] (s : Finset ι) (x : ι → Fp) (a : ι) (r : K) : K :=
  ∏ b ∈ s.erase a, (r - algebraMap Fp K (x b)) * algebraMap Fp K (x a - x b)⁻¹
/-- The value at r of the polynomial of degree below the size of s that takes the value v a at the point x a. -/
def through [_root_.Field K] [Algebra Fp K] [AddCommGroup V] [Module K V] (s : Finset ι) (x : ι → Fp) (v : ι → V) (r : K) : V :=
  ∑ a ∈ s, weightAt s x a r • v a
end MoulinMajority.Check
