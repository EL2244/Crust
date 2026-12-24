import Mathlib

namespace MoulinMajority

open Finset Polynomial

theorem card_le_finrank_of_triangular {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n : ℕ} (w : Fin n → V) (g : Fin n → V →ₗ[K] K)
    (hz : ∀ h i, h < i → g h (w i) = 0) (hd : ∀ i, g i (w i) ≠ 0) :
    n ≤ Module.finrank K V := by
  have hli : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have key : ∀ m : ℕ, ∀ i : Fin n, i.val = m → c i = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro i hi
        have h1 := congrArg (g i) hc
        simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h1
        rw [Finset.sum_eq_single i] at h1
        · exact (mul_eq_zero.mp h1).resolve_right (hd i)
        · intro j _ hj
          rcases lt_or_gt_of_ne hj with h | h
          · rw [ih j.val (by rw [← hi]; exact h) j rfl, zero_mul]
          · rw [hz i j h, mul_zero]
        · simp
    exact fun i => key i.val i rfl
  simpa using hli.fintype_card_le_finrank

variable {K : Type*} [Field K]

def symSq (b : ℕ) (c : Fin (b + 1) → K) : Sym2 (Fin (b + 1)) → K :=
  Sym2.lift ⟨fun j k => c j * c k, fun _ _ => mul_comm _ _⟩

def evalPair (b : ℕ) (x y : K) : (Sym2 (Fin (b + 1)) → K) →ₗ[K] K where
  toFun w := ∑ j : Fin (b + 1), ∑ k : Fin (b + 1), w s(j, k) * (x ^ (j : ℕ) * y ^ (k : ℕ))
  map_add' w v := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem evalPair_symSq (b : ℕ) (p : K[X]) (hp : p.natDegree < b + 1) (x y : K) :
    evalPair b x y (symSq b (fun j => p.coeff j)) = p.eval x * p.eval y := by
  rw [eval_eq_sum_range' hp, eval_eq_sum_range' hp, Finset.sum_mul_sum]
  simp only [evalPair, symSq, LinearMap.coe_mk, AddHom.coe_mk, Sym2.lift_mk]
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => ∑ k ∈ range (b + 1), p.coeff j * x ^ j * (p.coeff k * y ^ k))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun k => p.coeff j * x ^ (j : ℕ) * (p.coeff k * y ^ k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem exists_points {α L : Type*} (φ : α → L) (hφ : Function.Injective φ) (z : L)
    (hz : ∀ a, φ a ≠ z) (A : Finset α) (hA : #A ≤ 2) :
    ∃ x y : L, (∀ a ∈ A, φ a = x ∨ φ a = y) ∧ (∀ e, φ e = x → e ∈ A) ∧
      (∀ e, φ e = y → e ∈ A) := by
  classical
  obtain h | h | h : #A = 0 ∨ #A = 1 ∨ #A = 2 := by omega
  · rw [card_eq_zero] at h
    subst h
    exact ⟨z, z, by simp, fun e he => (hz e he).elim, fun e he => (hz e he).elim⟩
  · obtain ⟨u, rfl⟩ := card_eq_one.mp h
    exact ⟨φ u, φ u, by simp, fun e he => by simp [hφ he], fun e he => by simp [hφ he]⟩
  · obtain ⟨u, v, -, rfl⟩ := card_eq_two.mp h
    exact ⟨φ u, φ v, by simp, fun e he => by simp [hφ he], fun e he => by simp [hφ he]⟩

theorem skew_of_embed {α : Type*} [DecidableEq α] (φ : α → K) (hφ : Function.Injective φ)
    (z : K) (hz : ∀ a, φ a ≠ z) {n b : ℕ} (A B : Fin n → Finset α)
    (hA : ∀ i, #(A i) ≤ 2) (hB : ∀ i, #(B i) ≤ b) (hAB : ∀ i, Disjoint (A i) (B i))
    (hmeet : ∀ h i, h < i → (A h ∩ B i).Nonempty) : n ≤ (b + 2).choose 2 := by
  let P : Fin n → K[X] := fun i => ∏ e ∈ B i, (X - C (φ e))
  have hdeg : ∀ i, (P i).natDegree < b + 1 := by
    intro i
    have h1 := natDegree_prod_le (s := B i) (f := fun e => X - C (φ e))
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one] at h1
    exact Nat.lt_succ_of_le (h1.trans (hB i))
  have hev : ∀ i t, (P i).eval t = ∏ e ∈ B i, (t - φ e) := by
    intro i t
    simp [P, eval_prod]
  choose x y hxy hx hy using fun h => exists_points φ hφ z hz (A h) (hA h)
  have key := card_le_finrank_of_triangular (K := K)
    (fun i => symSq b (fun j => (P i).coeff j)) (fun h => evalPair b (x h) (y h)) ?_ ?_
  · simpa [Module.finrank_pi, Sym2.card] using key
  · intro h i hhi
    rw [evalPair_symSq b _ (hdeg i), hev, hev]
    obtain ⟨e, he⟩ := hmeet h i hhi
    rw [mem_inter] at he
    rw [mul_eq_zero]
    rcases hxy h e he.1 with hex | hey
    · exact Or.inl (prod_eq_zero he.2 (by rw [hex, sub_self]))
    · exact Or.inr (prod_eq_zero he.2 (by rw [hey, sub_self]))
  · intro i
    rw [evalPair_symSq b _ (hdeg i), hev, hev]
    refine mul_ne_zero ?_ ?_
    · rw [prod_ne_zero_iff]
      intro e he h0
      exact disjoint_left.mp (hAB i) (hx i e (sub_eq_zero.mp h0).symm) he
    · rw [prod_ne_zero_iff]
      intro e he h0
      exact disjoint_left.mp (hAB i) (hy i e (sub_eq_zero.mp h0).symm) he

theorem skew {α : Type*} [DecidableEq α] {n b : ℕ} (A B : Fin n → Finset α)
    (hA : ∀ i, #(A i) ≤ 2) (hB : ∀ i, #(B i) ≤ b) (hAB : ∀ i, Disjoint (A i) (B i))
    (hmeet : ∀ h i, h < i → (A h ∩ B i).Nonempty) : n ≤ (b + 2).choose 2 := by
  have hinj : Function.Injective (algebraMap (MvPolynomial α ℚ) (FractionRing (MvPolynomial α ℚ))) :=
    IsFractionRing.injective _ _
  refine skew_of_embed (K := FractionRing (MvPolynomial α ℚ))
    (fun a => algebraMap _ _ (MvPolynomial.X a)) (hinj.comp MvPolynomial.X_injective) 0 ?_
    A B hA hB hAB hmeet
  intro a h
  exact MvPolynomial.X_ne_zero a (hinj (h.trans (map_zero _).symm))

end MoulinMajority
