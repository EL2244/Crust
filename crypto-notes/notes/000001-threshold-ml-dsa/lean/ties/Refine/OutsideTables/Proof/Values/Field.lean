import Refine.OutsideTables.Proof.Values.Base
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.LegendreSymbol.Basic
/-! # The field of P^4 elements -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open Finset Polynomial IntermediateField

theorem no_root : ∀ b : Fp, b ^ 2 ≠ 31 := twist_no_power 2 253057753465440 (by norm_num) (by decide) (by decide +kernel)
theorem irreducible_four : Irreducible (X ^ 4 - C 31 : Fp[X]) := by
  refine X_pow_mul_sub_C_irreducible (n := 2) (m := 2) (X_pow_sub_C_irreducible_of_prime Nat.prime_two no_root) ?_
  intro E _ _ x hx
  have : IsIntegral Fp x := not_not.mp fun h =>
    (monic_X_pow_sub_C (31 : Fp) (show 2 ≠ 0 by norm_num)).ne_zero (hx.symm.trans (dif_neg h))
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
  obtain ⟨i, hi⟩ : IsSquare (-1 : Fp) := ZMod.exists_sq_eq_neg_one_iff.2 (by decide)
  refine no_root (i * Algebra.norm _ b) ?_
  rw [mul_pow, ← map_pow, hb, ← adjoin.powerBasis_gen this, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, sq, ← hi]
  simp [minpoly_gen, hx]
theorem monic_four : (X ^ 4 - C 31 : Fp[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
theorem degree_four : (X ^ 4 - C 31 : Fp[X]).natDegree = 4 := natDegree_X_pow_sub_C
theorem isField_four : IsField Four :=
  haveI := Fact.mk irreducible_four
  Field.toIsField (AdjoinRoot (X ^ 4 - C 31 : Fp[X]))
theorem root_four : (AdjoinRoot.root _ : Four) ^ 4 = 31 := by
  have root := AdjoinRoot.eval₂_root (X ^ 4 - C 31 : Fp[X])
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at root
  exact root.trans (map_ofNat _ 31)
theorem inFour_times (a b) : inFour (times4 a b) = inFour a * inFour b := by
  have r := root_four
  simp only [inFour, times4, sum_range_succ, sum_range_zero, zero_add]
  norm_num
  simp only [map_ofNat]
  generalize (AdjoinRoot.root _ : Four) = z at *
  generalize AdjoinRoot.of (X ^ 4 - C 31 : Fp[X]) = f
  linear_combination (-(f (a 1) * f (b 3) + f (a 2) * f (b 2) + f (a 3) * f (b 1)) - (f (a 2) * f (b 3) + f (a 3) * f (b 2)) * z -
    f (a 3) * f (b 3) * z ^ 2) * r
theorem inFour_zero (a) : inFour a = 0 ↔ ∀ i < 4, a i = 0 :=
  ⟨Rings.coeffs_zero monic_four degree_four a, fun h => sum_eq_zero fun i hi => by rw [h i (mem_range.1 hi), map_zero, zero_mul]⟩
theorem inFour_sub (a b) : inFour (a - b) = inFour a - inFour b := by simp [inFour, sub_mul]
theorem inFour_inj {a b} (h : inFour a = inFour b) : ∀ i < 4, a i = b i := fun i hi =>
  sub_eq_zero.1 ((inFour_zero (a - b)).1 (by rw [inFour_sub, h, sub_self]) i hi)
/-- The coordinates of an element. -/
def coords4 : Four →ₗ[Fp] ℕ → Fp where
  toFun y i := (AdjoinRoot.modByMonicHom monic_four y).coeff i
  map_add' x y := by ext i; simp
  map_smul' c y := by ext i; simp
theorem inFour_coords (y : Four) : inFour (coords4 y) = y := by
  induction y using AdjoinRoot.induction_on with
  | ih f =>
    have d : (f %ₘ (X ^ 4 - C 31 : Fp[X])).natDegree < 4 := by
      have := natDegree_modByMonic_lt f monic_four (fun e => by simpa [e] using degree_four)
      rwa [degree_four] at this
    have e := congrArg (AdjoinRoot.mk (X ^ 4 - C 31 : Fp[X])) (as_sum_range' _ 4 d)
    conv_rhs => rw [← AdjoinRoot.mk_leftInverse monic_four (AdjoinRoot.mk _ f), AdjoinRoot.modByMonicHom_mk, e]
    simp [inFour, coords4, ← C_mul_X_pow_eq_monomial, AdjoinRoot.modByMonicHom_mk]
theorem field4_all : Field4 := by
  refine ⟨isField_four, by rw [Rings.card_adjoin monic_four, degree_four, Nat.card_zmod], inFour_times, inFour_zero, fun y hy t => ?_⟩
  obtain ⟨z, hz⟩ := isField_four.mul_inv_cancel hy
  have one (t : ℕ → Fp) : ∀ i < 4, times4 (coords4 (inFour t * z)) y i = t i :=
    inFour_inj (by rw [inFour_times, inFour_coords, mul_assoc, mul_comm z, hz, mul_one])
  have same {a a' : ℕ → Fp} (h : ∀ i < 4, a i = a' i) (c) : times4 a y c = times4 a' y c :=
    sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
  refine ⟨fun i => if i < 4 then coords4 (inFour t * z) i else coords4 (inFour (fun k => t (4 + k)) * z) (i - 4), fun c hc => ?_⟩
  unfold circ
  split
  · rw [same fun i hi => if_pos hi, one _ _ ‹_›]
  · rw [same (a' := coords4 (inFour (fun k => t (4 + k)) * z)) fun i hi => by simp, one _ _ (by omega)]
    congr 1; omega

end Refine.OutsideTables.Proof
