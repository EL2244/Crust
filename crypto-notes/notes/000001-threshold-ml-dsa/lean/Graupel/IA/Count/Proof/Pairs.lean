import Graupel.IA.Count.Statement
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.IntervalCases

/-! # Proof of the skew pairs lemma

Put the points in a field. For a pair of points `(x, y)` take the vector of the values `x^u y^w + x^w y^u` over
exponents `u, w ≤ b`; it is a function of the unordered pair `{u, w}`, so these vectors lie in a space of dimension
`(b + 2).choose 2`. Pairing the vector of `A i` with the coefficients of `p(x) p(y)`, where `p` vanishes exactly
on `B j`, gives twice `p(x) p(y)`: zero when `A i` meets `B j` and not zero when `A i` misses it. The matrix of
these pairings is triangular with a diagonal free of zeros, so the vectors are independent. -/
namespace Graupel.IA
open Finset Polynomial

section Field
variable {K : Type*} [Field K]

/-- The polynomial whose roots are exactly the elements of a set. -/
noncomputable def vanish (B : Finset K) : K[X] := ∏ β ∈ B, (X - C β)

lemma eval_vanish_eq_zero (B : Finset K) (z : K) : (vanish B).eval z = 0 ↔ z ∈ B := by
  simp [vanish, eval_prod, prod_eq_zero_iff, sub_eq_zero]

lemma natDegree_vanish (B : Finset K) : (vanish B).natDegree = B.card :=
  natDegree_finsetProd_X_sub_C_eq_card B id

lemma sum_coeff_pow (p : K[X]) (n : ℕ) (hp : p.natDegree < n) (z : K) :
    ∑ u : Fin n, p.coeff u * z ^ (u : ℕ) = p.eval z := by
  rw [eval_eq_sum_range' hp, Fin.sum_univ_eq_sum_range (fun i => p.coeff i * z ^ i) n]

/-- The vector of a pair of points: at the exponents (u, w) it holds x^u y^w + x^w y^u. -/
def pairVec (n : ℕ) (x y : K) : Fin n × Fin n → K :=
  fun q => x ^ (q.1 : ℕ) * y ^ (q.2 : ℕ) + x ^ (q.2 : ℕ) * y ^ (q.1 : ℕ)

/-- Pairs a vector with the products of coefficients of a polynomial. -/
def pairing (n : ℕ) (p : K[X]) (f : Fin n × Fin n → K) : K :=
  ∑ q, f q * (p.coeff q.1 * p.coeff q.2)

lemma pairing_pairVec (n : ℕ) (p : K[X]) (hp : p.natDegree < n) (x y : K) :
    pairing n p (pairVec n x y) = 2 * (p.eval x * p.eval y) := by
  have h1 : ∑ u : Fin n, ∑ w : Fin n, x ^ (u : ℕ) * y ^ (w : ℕ) * (p.coeff u * p.coeff w)
      = p.eval x * p.eval y := by
    rw [← sum_coeff_pow p n hp x, ← sum_coeff_pow p n hp y, Finset.sum_mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun w _ => by ring
  have h2 : ∑ u : Fin n, ∑ w : Fin n, x ^ (w : ℕ) * y ^ (u : ℕ) * (p.coeff u * p.coeff w)
      = p.eval x * p.eval y := by
    rw [Finset.sum_comm, ← sum_coeff_pow p n hp x, ← sum_coeff_pow p n hp y, Finset.sum_mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun w _ => by ring
  simp only [pairing, pairVec, add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type, h1, h2]
  ring

/-- The skew pairs lemma over a field of characteristic zero, with each first set given as a pair of points. -/
theorem card_le_of_pairs [CharZero K] (b k : ℕ) (x y : Fin k → K) (B : Fin k → Finset K)
    (hB : ∀ i, (B i).card ≤ b) (hd : ∀ i, x i ∉ B i ∧ y i ∉ B i)
    (ho : ∀ i j, i < j → x i ∈ B j ∨ y i ∈ B j) : k ≤ (b + 2).choose 2 := by
  classical
  have hdeg : ∀ j, (vanish (B j)).natDegree < b + 1 := fun j => by
    rw [natDegree_vanish]; have := hB j; omega
  have hli : LinearIndependent K (fun i => pairVec (b + 1) (x i) (y i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    obtain ⟨i0, hi0⟩ := not_forall.1 hne
    have hS : (univ.filter fun i => g i ≠ 0).Nonempty := ⟨i0, by simp [hi0]⟩
    set j := (univ.filter fun i => g i ≠ 0).max' hS with hjdef
    have hj : g j ≠ 0 := by
      have := (univ.filter fun i => g i ≠ 0).max'_mem hS
      simpa using this
    have hgt : ∀ i, j < i → g i = 0 := by
      intro i hi
      by_contra h
      have := (univ.filter fun i => g i ≠ 0).le_max' i (by simp [h])
      exact absurd hi (not_lt.2 this)
    have key := congrArg (pairing (b + 1) (vanish (B j))) hg
    have lin : pairing (b + 1) (vanish (B j)) (∑ i, g i • pairVec (b + 1) (x i) (y i))
        = ∑ i, g i * pairing (b + 1) (vanish (B j)) (pairVec (b + 1) (x i) (y i)) := by
      simp only [pairing, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun q _ => by ring
    have hzero : pairing (b + 1) (vanish (B j)) 0 = 0 := by simp [pairing]
    rw [lin, hzero, Finset.sum_eq_single j] at key
    · rw [pairing_pairVec _ _ (hdeg j)] at key
      have h1 : (vanish (B j)).eval (x j) ≠ 0 := by rw [Ne, eval_vanish_eq_zero]; exact (hd j).1
      have h2 : (vanish (B j)).eval (y j) ≠ 0 := by rw [Ne, eval_vanish_eq_zero]; exact (hd j).2
      exact (mul_ne_zero hj (mul_ne_zero two_ne_zero (mul_ne_zero h1 h2))) key
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · rw [pairing_pairVec _ _ (hdeg j)]
        rcases ho i j h with hx | hy
        · rw [(eval_vanish_eq_zero _ _).2 hx]; ring
        · rw [(eval_vanish_eq_zero _ _).2 hy]; ring
      · rw [hgt i h, zero_mul]
    · intro h; exact absurd (mem_univ j) h
  let E : Fin k → Sym2 (Fin (b + 1)) → K := fun i => Sym2.lift
    ⟨fun u w => x i ^ (u : ℕ) * y i ^ (w : ℕ) + x i ^ (w : ℕ) * y i ^ (u : ℕ), fun u w => by ring⟩
  have hcomp : (LinearMap.funLeft K K (fun q : Fin (b + 1) × Fin (b + 1) => Sym2.mk q.1 q.2)) ∘ E
      = fun i => pairVec (b + 1) (x i) (y i) := by
    funext i q
    obtain ⟨u, w⟩ := q
    rfl
  have hE : LinearIndependent K E := LinearIndependent.of_comp _ (by rw [hcomp]; exact hli)
  have := hE.fintype_card_le_finrank
  rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin] at this

end Field

/-- A set of one or two points is a pair `{x, y}`, with `x = y` for one point. -/
lemma exists_pair {V : Type*} [DecidableEq V] (s : Finset V) (h1 : 1 ≤ s.card) (h2 : s.card ≤ 2) :
    ∃ x y, s = {x, y} := by
  interval_cases hc : s.card
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    exact ⟨a, a, by simp⟩
  · obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.1 hc
    exact ⟨x, y, rfl⟩

/-- The skew pairs lemma for any type of points: map the points that occur into the rationals. -/
theorem skew_pairs_bound {V : Type*} [DecidableEq V] (b k : ℕ) (A B : Fin k → Finset V)
    (hA : ∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 2) (hB : ∀ i, (B i).card ≤ b)
    (hAB : ∀ i, Disjoint (A i) (B i)) (hcross : ∀ i j, i < j → (A i ∩ B j).Nonempty) :
    k ≤ (b + 2).choose 2 := by
  choose x y hxy using fun i => exists_pair (A i) (hA i).1 (hA i).2
  let W : Finset V := univ.biUnion fun i => A i ∪ B i
  have hAW : ∀ i, ∀ v ∈ A i, v ∈ W := fun i v hv =>
    mem_biUnion.2 ⟨i, mem_univ _, mem_union_left _ hv⟩
  have hBW : ∀ i, ∀ v ∈ B i, v ∈ W := fun i v hv =>
    mem_biUnion.2 ⟨i, mem_univ _, mem_union_right _ hv⟩
  let g : V → ℚ := fun v => if h : v ∈ W then ((W.equivFin ⟨v, h⟩ : ℕ) : ℚ) else 0
  have hg : ∀ v ∈ W, ∀ v' ∈ W, g v = g v' → v = v' := by
    intro v hv v' hv' he
    simp only [g, dif_pos hv, dif_pos hv', Nat.cast_inj] at he
    have := W.equivFin.injective (Fin.ext he)
    simpa using congrArg Subtype.val this
  have hxA : ∀ i, x i ∈ A i := fun i => by rw [hxy i]; simp
  have hyA : ∀ i, y i ∈ A i := fun i => by rw [hxy i]; simp
  refine card_le_of_pairs b k (fun i => g (x i)) (fun i => g (y i)) (fun i => (B i).image g)
    (fun i => card_image_le.trans (hB i)) (fun i => ⟨?_, ?_⟩) ?_
  · intro h
    obtain ⟨β, hβ, he⟩ := mem_image.1 h
    have := hg _ (hBW i β hβ) _ (hAW i _ (hxA i)) he
    exact Finset.disjoint_left.1 (hAB i) (hxA i) (this ▸ hβ)
  · intro h
    obtain ⟨β, hβ, he⟩ := mem_image.1 h
    have := hg _ (hBW i β hβ) _ (hAW i _ (hyA i)) he
    exact Finset.disjoint_left.1 (hAB i) (hyA i) (this ▸ hβ)
  · intro i j hij
    obtain ⟨z, hz⟩ := hcross i j hij
    rw [mem_inter, hxy i] at hz
    rcases mem_insert.1 hz.1 with h | h
    · left; exact mem_image.2 ⟨z, hz.2, by rw [h]⟩
    · right; rw [mem_singleton] at h; exact mem_image.2 ⟨z, hz.2, by rw [h]⟩

end Graupel.IA

