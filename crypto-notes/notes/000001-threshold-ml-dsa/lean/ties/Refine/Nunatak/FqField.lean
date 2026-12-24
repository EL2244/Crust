import Common.Tools.RingSlots
/-!
# The field with q^11 elements

ZMod q[x]/(x^11 - 2). Since 11 divides q - 1 and 2 is no 11th power modulo q, the polynomial is irreducible.
-/
noncomputable section
namespace Refine.Nunatak.Keygen
open Polynomial Common

/-- x^11 - 2 over ZMod q. -/
def fqMod : Fq[X] := X ^ 11 - C 2
theorem fqMod_monic : fqMod.Monic := monic_X_pow_sub_C _ (by norm_num)
theorem fqMod_degree : fqMod.natDegree = 11 := natDegree_X_pow_sub_C
theorem two_pow : (2 : Fq) ^ 761856 = 4690951 := by
  show (2 : ZMod 8380417) ^ 761856 = 4690951
  reduce_mod_char
theorem cast_ne {a b : ℕ} (h : a % q ≠ b % q) : (a : Fq) ≠ b := fun e => h ((ZMod.natCast_eq_natCast_iff' _ _ _).1 e)
theorem fqMod_irreducible : Irreducible fqMod := by
  refine X_pow_sub_C_irreducible_of_prime (by norm_num) fun b h => ?_
  have b0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at h
    exact cast_ne (a := 0) (b := 2) (by norm_num [q]) (by exact_mod_cast h)
  have := ZMod.pow_card_sub_one_eq_one b0
  rw [show q - 1 = 11 * 761856 by norm_num [q], pow_mul, h, two_pow] at this
  exact cast_ne (a := 4690951) (b := 1) (by norm_num [q]) (by exact_mod_cast this)
instance fqFact : Fact (Irreducible fqMod) := ⟨fqMod_irreducible⟩
/-- The field with q^11 elements. -/
abbrev FqE := AdjoinRoot fqMod
instance : Module.Finite Fq FqE := (AdjoinRoot.powerBasis' fqMod_monic).finite
instance : Fintype FqE := @Fintype.ofFinite _ (Module.finite_of_finite Fq)
instance : DecidableEq FqE := Classical.decEq _
theorem card_FqE : Fintype.card FqE = q ^ 11 := by
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := Fq), Nat.card_zmod,
    (AdjoinRoot.powerBasis' fqMod_monic).finrank, AdjoinRoot.powerBasis'_dim, fqMod_degree]
/-- The element with the given coefficients, lowest first. -/
def fqOf (c : Fin 11 → Fq) : FqE := ∑ i, AdjoinRoot.of fqMod (c i) * AdjoinRoot.root fqMod ^ i.val
/-- The 11 coefficients of an element. -/
def fqCoeffs (e : FqE) : Fin 11 → Fq := fun i => (AdjoinRoot.modByMonicHom fqMod_monic e).coeff i
theorem fqOf_mk (c : Fin 11 → Fq) : fqOf c = AdjoinRoot.mk fqMod (∑ i, C (c i) * X ^ i.val) := by
  simp only [fqOf, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
theorem fqOf_fqCoeffs (e : FqE) : fqOf (fqCoeffs e) = e := by
  induction e using AdjoinRoot.induction_on with
  | ih p =>
    have d : (p %ₘ fqMod).natDegree < 11 := fqMod_degree ▸ natDegree_modByMonic_lt p fqMod_monic fun h => by
      have := congrArg natDegree h; rw [fqMod_degree] at this; simp at this
    have e : AdjoinRoot.mk fqMod (p %ₘ fqMod) = AdjoinRoot.mk fqMod p := by
      rw [← AdjoinRoot.modByMonicHom_mk fqMod_monic, AdjoinRoot.mk_leftInverse fqMod_monic]
    rw [fqOf_mk]
    refine Eq.trans (congrArg _ ?_) e
    simp only [fqCoeffs, AdjoinRoot.modByMonicHom_mk]
    conv_rhs => rw [as_sum_range' _ 11 d]
    simp only [C_mul_X_pow_eq_monomial]
    exact Fin.sum_univ_eq_sum_range (fun i => monomial i ((p %ₘ fqMod).coeff i)) 11
theorem fqCoeffs_fqOf (c : Fin 11 → Fq) : fqCoeffs (fqOf c) = c := by
  funext i
  have d : (∑ i, C (c i) * X ^ i.val : Fq[X]).degree < fqMod.degree := by
    rw [degree_eq_natDegree fqMod_monic.ne_zero, fqMod_degree]; exact degree_sum_fin_lt c
  simp only [fqCoeffs, fqOf_mk, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff fqMod_monic).2 d, finset_sum_coeff,
    coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i (fun j _ h => if_neg fun e => h (Fin.ext e).symm) (by simp), if_pos rfl]
theorem fqOf_injective : Function.Injective fqOf := Function.LeftInverse.injective fqCoeffs_fqOf
theorem of_injective : Function.Injective (AdjoinRoot.of fqMod) := (AdjoinRoot.of fqMod).injective
theorem nodes_inj : Function.Injective fun i : Fin (2 ^ 16) => AdjoinRoot.of fqMod (i.val : Fq) := fun a b h => by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (of_injective h)
  rw [Nat.mod_eq_of_lt (a.isLt.trans (by norm_num [q])), Nat.mod_eq_of_lt (b.isLt.trans (by norm_num [q]))] at this
  exact Fin.ext this
theorem root_pow : AdjoinRoot.root fqMod ^ 11 = AdjoinRoot.of fqMod 2 := by
  have := AdjoinRoot.eval₂_root fqMod
  rw [fqMod, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
  exact this

end Refine.Nunatak.Keygen
