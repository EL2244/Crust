import Aggregate.Outer.Proof.Opening.Stream
import Aggregate.Outer.Statement.WordReading
import Aggregate.Outer.Statement.Words
open Aggregate.Circuit Aggregate.Iop.Fields Aggregate.Reader

/-! # The field of three words -/

noncomputable section
namespace Aggregate.Registered
open Polynomial Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.StreamProof
open Aggregate.Iop.Fields (K)

/-- The field `K[Y]/(Y^3 + Y + 1)` of 2^192 elements. -/
def mod3 : K[X] := X ^ 3 + X + 1
@[inherit_doc mod3]
abbrev E3 : Type := AdjoinRoot mod3
/-- The element with three given words, lowest power first. -/
def of3 (v : Fin 3 → Word) : E3 := ∑ l, algebraMap K E3 (Fields.word (v l)) * AdjoinRoot.root mod3 ^ l.val

theorem mod3_monic : mod3.Monic := by unfold mod3; monicity!
theorem mod3_natDegree : mod3.natDegree = 3 := by unfold mod3; compute_degree!
theorem card_K : Nat.card K = 2 ^ 64 := card_K64
instance : Fact (Irreducible mod3) := ⟨by
  rw [mod3_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [mod3_natDegree]; norm_num) mod3_natDegree.le,
    Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  have h : a ^ 3 + a + 1 = 0 := by simpa [mod3] using (mem_roots mod3_monic.ne_zero).1 ha
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  have h7 : a ^ 7 = 1 := by linear_combination (a ^ 4 + a ^ 2 + a + 1) * h - (a ^ 5 + a ^ 4 + a ^ 3 + a ^ 2 + a + 1) * two
  have h0 : a ≠ 0 := by rintro rfl; simp at h
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [card_K]; norm_num)
  have := Fintype.ofFinite K
  have hq := FiniteField.pow_card_sub_one_eq_one a h0
  rw [← Nat.card_eq_fintype_card, card_K, show 2 ^ 64 - 1 = 7 * 2635249153387078802 + 1 by norm_num, pow_succ, pow_mul,
    h7, one_pow, one_mul] at hq
  rw [hq] at h
  exact one_ne_zero (by linear_combination h - two : (1 : K) = 0)⟩
theorem card_E3 : Nat.card E3 = 2 ^ 192 := by
  rw [card_adjoinRoot _ mod3_monic.ne_zero, mod3_natDegree, card_K, ← pow_mul]
instance : Fintype E3 := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by rw [card_E3]; norm_num))
instance : CharP E3 2 := charP_of_injective_algebraMap (algebraMap K E3).injective 2
theorem card3 : Fintype.card E3 = 2 ^ 192 := by rw [← Nat.card_eq_fintype_card, card_E3]

theorem of3_bijective : Function.Bijective of3 := by
  refine (Nat.bijective_iff_surjective_and_card _).2 ⟨fun z => ?_, ?_⟩
  · choose v hv using fun l : ℕ => exists_word ((AdjoinRoot.modByMonicHom mod3_monic z).coeff l)
    refine ⟨fun l => v l, ?_⟩
    rw [of3, sum_limbs mod3_monic mod3_natDegree (by norm_num) z, Finset.sum_range]
    exact Finset.sum_congr rfl fun l _ => by rw [hv]
  · rw [card_E3, Nat.card_fun, card_word, Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num
/-- The naming of elements by their words. -/
def e3 : (Fin 3 → Word) ≃ E3 := Equiv.ofBijective _ of3_bijective

theorem one_root : LinearIndependent K ![(1 : E3), AdjoinRoot.root mod3] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have e : AdjoinRoot.mk mod3 (C a + C b * X) = 0 := by
    rw [← h, Algebra.smul_def, Algebra.smul_def, mul_one, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl
  have z := eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_zero.1 e) (by
    rw [mod3_natDegree]; exact lt_of_le_of_lt (by compute_degree) (by norm_num : 1 < 3))
  exact ⟨by simpa using congrArg (coeff · 0) z, by simpa using congrArg (coeff · 1) z⟩

/-! ## Elements of a field of `d` words in messages and draws -/

variable {E : Type} {d : ℕ} (e : (Fin d → Word) ≃ E)
/-- An element as its words, and a list of `n` elements that comes word by word: all first words, and so on. -/
def elemOf : Decode E := WordReading.map (Decode.pi d Decode.word) e
@[inherit_doc elemOf]
def listOf (n : ℕ) : Decode (Fin n → E) := ⟨d * n, fun v i => e fun l => v (finProdFinEquiv (l, i))⟩

theorem listOf_onto (n : ℕ) : Function.Surjective (listOf e n).run := fun a =>
  ⟨fun k => e.symm (a (finProdFinEquiv.symm k).2) (finProdFinEquiv.symm k).1, by
    funext i
    simp only [listOf, Equiv.symm_apply_apply, Equiv.apply_symm_apply]⟩
theorem elemOf_uniform [Fintype E] [Nonempty E] : (elemOf e).Uniform :=
  (keeps_equiv e).comp (pi_uniform d word_uniform)

end Aggregate.Registered
