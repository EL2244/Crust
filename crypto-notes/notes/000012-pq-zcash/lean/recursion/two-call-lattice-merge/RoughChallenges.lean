import Mathlib
import FoldExtractionAlgebra
import RoughIdeals
/-! Lemma 5(iii) for a rough ideal, and an instance of its hypotheses at the prototype's modulus. -/
open MeasureTheory
namespace RoughIdeals
variable {O : Type*} [CommRing O] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]
  [Infinite O]

/-- Lemma 5(iii). The hypothesis on χ is the bound of Lemma 3(ii), with k = 1 + ε, for the ideals that
contain a. -/
theorem late_opening_rough [Countable O] [MeasurableSpace O] [MeasurableSingletonClass O]
    {S : Type*} [CommRing S] [Algebra O S] {n : ℕ} (χ : Measure O) [IsProbabilityMeasure χ]
    (a : Ideal O) (P N0 : ℕ) (ha : Rough a P) (hN : P ≤ N0) (hS : ∀ r ∈ a, algebraMap O S r = 0)
    (k : ENNReal)
    (hχ : ∀ I : Ideal O, a ≤ I → ∀ c, χ {x | x - c ∈ I} ≤ k / (min (Ideal.absNorm I) N0 : ℕ))
    (δ : Fin n → S) (hδ : δ ≠ 0) :
    Measure.pi (fun _ : Fin n => χ) {ψ | ∑ i, ψ i • δ i = 0} ≤ k / P :=
  ForkAlgebra.late_opening_error χ a hS _ (fun I hI h c => (hχ I h c).trans
    (ENNReal.div_le_div_left (by exact_mod_cast le_min (proper_norm_gt a I P ha h hI).le hN) _)) δ hδ

/-- The hypothesis on χ can hold with k = 1: take χ uniform on a set of representatives modulo a. -/
theorem class_mass_witness [MeasurableSpace O] [DiscreteMeasurableSpace O] (a : Ideal O) (ha : a ≠ ⊥) :
    ∃ χ : Measure O, IsProbabilityMeasure χ ∧
      ∀ I : Ideal O, a ≤ I → ∀ c, χ {x | x - c ∈ I} = 1 / (Ideal.absNorm I : ℕ) := by
  classical
  haveI : Finite (O ⧸ a) := Ideal.finiteQuotientOfFreeOfNeBot a ha
  letI : Fintype (O ⧸ a) := Fintype.ofFinite _
  refine ⟨((PMF.uniformOfFintype (O ⧸ a)).map Quotient.out).toMeasure, inferInstance, fun I h c => ?_⟩
  have hI : I ≠ ⊥ := fun e => ha (le_bot_iff.1 (e ▸ h))
  haveI : Finite (O ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI
  letI : Fintype (O ⧸ I) := Fintype.ofFinite _
  let f := (Ideal.Quotient.factor h).toAddMonoidHom
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective h
  have hs : (Quotient.out ⁻¹' {x | x - c ∈ I} : Set (O ⧸ a)) = {y | f y = Ideal.Quotient.mk I c} := by
    ext y
    have : f y = Ideal.Quotient.mk I y.out := by
      conv_lhs => rw [← Ideal.Quotient.mk_out y]
      rfl
    simp only [Set.mem_preimage, Set.mem_setOf_eq, this, Ideal.Quotient.eq]
  have hc : Fintype.card (O ⧸ a) =
      Fintype.card (O ⧸ I) * (Finset.univ.filter fun y => f y = Ideal.Quotient.mk I c).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (by simp),
      Finset.sum_congr rfl fun y _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf (Ideal.Quotient.mk I c))]
    simp
  have hn : Ideal.absNorm I = Fintype.card (O ⧸ I) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hpos : (Finset.univ.filter fun y => f y = Ideal.Quotient.mk I c).card ≠ 0 := fun e => by
    rw [e, mul_zero] at hc; exact Fintype.card_ne_zero hc
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete, PMF.toOuterMeasure_map_apply, hs]
  refine (PMF.toOuterMeasure_uniformOfFintype_apply (α := O ⧸ a) _).trans ?_
  rw [hn, hc, Nat.cast_mul, Fintype.card_subtype]
  simp only [Set.mem_setOf_eq]
  have := ENNReal.mul_div_mul_right (a := 1) (b := (Fintype.card (O ⧸ I) : ENNReal)) (Nat.cast_ne_zero.2 hpos)
    (ENNReal.natCast_ne_top _)
  rw [one_mul] at this
  convert this

theorem q_prime : Nat.Prime (2 ^ 40 - 687) := by
  refine lucas_primality 1099511627089 (11 : ZMod 1099511627089) (by reduce_mod_char) fun r hr hd => ?_
  have h : 1099511627089 - 1 = [2, 2, 2, 2, 3, 7, 1279, 2558527].prod := by norm_num
  rw [h] at hd
  obtain ⟨a, ha, hra⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  have hpa : a.Prime := by rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hpa).mp hra
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

/-- The primes over q = 2^40 - 687 have norm at least q^32, in any such ring with a root of X^256 + 1. -/
theorem slot_norm (ζ : O) (hζ : ζ ^ 256 = -1) [CharZero O] (p : Ideal O) (hp : p.IsPrime)
    (hq : ((2 ^ 40 - 687 : ℕ) : O) ∈ p) : (2 ^ 40 - 687) ^ 32 ≤ Ideal.absNorm p := by
  have hp0 : p ≠ ⊥ := fun e => by
    rw [e, Ideal.mem_bot, Nat.cast_eq_zero] at hq; omega
  haveI := hp.isMaximal hp0
  letI := Ideal.Quotient.field p
  haveI : Finite (O ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot p hp0
  letI : Fintype (O ⧸ p) := Fintype.ofFinite _
  haveI : CharP (O ⧸ p) (2 ^ 40 - 687) := (CharP.charP_iff_prime_eq_zero q_prime).2 (by
    rw [← map_natCast (Ideal.Quotient.mk p), Ideal.Quotient.eq_zero_iff_mem]; exact hq)
  obtain ⟨f, -, hf⟩ := FiniteField.card (O ⧸ p) (2 ^ 40 - 687)
  set x := Ideal.Quotient.mk p ζ
  have hx : x ^ 2 ^ 8 = -1 := by simpa using congrArg (Ideal.Quotient.mk p) hζ
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ho : orderOf x = 2 ^ (8 + 1) := orderOf_eq_prime_pow
    (by rw [hx]; exact Ring.neg_one_ne_one_of_char_ne_two (by rw [ringChar.eq _ (2 ^ 40 - 687)]; norm_num))
    (by rw [pow_succ, pow_mul, hx]; simp)
  have hx0 : x ≠ 0 := fun e => by rw [e] at hx; simp at hx
  have hd : 2 ^ (8 + 1) ∣ (2 ^ 40 - 687) ^ (f : ℕ) - 1 := by
    rw [← ho, ← hf]; exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one x hx0)
  have key : ∀ g < 32, 0 < g → ¬ 2 ^ (8 + 1) ∣ (2 ^ 40 - 687) ^ g - 1 := by decide +kernel
  have : 32 ≤ (f : ℕ) := by
    by_contra h
    exact key f (by omega) f.pos hd
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hf]
  exact Nat.pow_le_pow_right (by norm_num) this

/-- So qO is rough at P = 2^130. -/
theorem rough_q (ζ : O) (hζ : ζ ^ 256 = -1) [CharZero O] :
    Rough (Ideal.span {((2 ^ 40 - 687 : ℕ) : O)}) (2 ^ 130) := fun p hp h =>
  lt_of_lt_of_le (by norm_num) (slot_norm ζ hζ p hp (h (Ideal.mem_span_singleton_self _)))

open NumberField in
/-- The ring of integers of the 512th cyclotomic field is such a ring. -/
theorem rough_q_cyclotomic (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {512} ℚ K] :
    Rough (Ideal.span {((2 ^ 40 - 687 : ℕ) : 𝓞 K)}) (2 ^ 130) := by
  have h := IsCyclotomicExtension.zeta_spec 512 ℚ K
  refine rough_q h.toInteger ?_
  exact (h.toInteger_isPrimitiveRoot.pow (by norm_num) (by norm_num : 512 = 256 * 2)).eq_neg_one_of_two_right

#print axioms late_opening_rough
#print axioms class_mass_witness
#print axioms rough_q_cyclotomic
end RoughIdeals
