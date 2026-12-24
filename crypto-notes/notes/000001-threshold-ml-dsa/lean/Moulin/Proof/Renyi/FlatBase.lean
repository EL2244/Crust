import Moulin.Model.Renyi.Defs

open Matrix Finset
open scoped Kronecker

namespace Moulin.Proof.Renyi.FlatM

theorem flat_kron {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : Flat A) (hB : Flat B) : Flat (A ⊗ₖ B) where
  orth := by
    rw [← kroneckerMap_transpose, ← mul_kronecker_mul, hA.orth, hB.orth, one_kronecker_one]
  flat a i := by
    rw [kroneckerMap_apply, mul_pow, hA.flat, hB.flat, Fintype.card_prod]
    push_cast
    rw [one_div_mul_one_div]

theorem flat_of_pm {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℤ)
    (hpm : ∀ a i, M a i = 1 ∨ M a i = -1)
    (hrow : M * Mᵀ = (Fintype.card m : ℤ) • (1 : Matrix m m ℤ)) :
    Flat ((√(Fintype.card m : ℝ))⁻¹ • M.map (Int.cast : ℤ → ℝ)) := by
  rcases isEmpty_or_nonempty m with hm | hm
  · exact ⟨Subsingleton.elim _ _, fun a => isEmptyElim a⟩
  have hN : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  set c := (√(Fintype.card m : ℝ))⁻¹ with hc
  have hc2 : c ^ 2 = 1 / (Fintype.card m : ℝ) := by
    rw [hc, inv_pow, Real.sq_sqrt hN.le, one_div]
  have hmap : M.map (Int.cast : ℤ → ℝ) * (M.map (Int.cast : ℤ → ℝ))ᵀ = (Fintype.card m : ℝ) • 1 := by
    have e : M.map (Int.cast : ℤ → ℝ) = M.map (Int.castRingHom ℝ) := rfl
    have := congrArg (fun X : Matrix m m ℤ => X.map (Int.castRingHom ℝ)) hrow
    simp only [Matrix.map_mul, Matrix.transpose_map] at this
    rw [e, this]
    ext a b
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hUU : (c • M.map (Int.cast : ℤ → ℝ)) * (c • M.map (Int.cast : ℤ → ℝ))ᵀ = 1 := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hmap, smul_smul, smul_smul,
      ← sq, hc2, one_div, inv_mul_cancel₀ hN.ne', one_smul]
  refine ⟨mul_eq_one_comm.1 hUU, fun a i => ?_⟩
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_pow, hc2]
  rcases hpm a i with h | h <;> simp [h]

def pc : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, k + 1 => (x &&& 1) + pc (x >>> 1) k

lemma pc_eq (k : ℕ) : ∀ x : ℕ, pc x k = ∑ i ∈ range k, if x.testBit i then 1 else 0 := by
  induction k with
  | zero => intro x; simp [pc]
  | succ k ih =>
    intro x
    rw [pc, ih, sum_range_succ']
    have h1 : x &&& 1 = if x.testBit 0 then 1 else 0 := by
      rw [Nat.and_one_is_mod, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    rw [h1, add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.testBit_shiftRight, add_comm]

def pmOf (n : ℕ) (rows : List ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun a i => if (rows.getD a 0).testBit i then 1 else -1

def pairOK (n a b : ℕ) : Bool := 2 * pc (a ^^^ b) n == n

def allPairs (n : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => rs.all (pairOK n r) && allPairs n rs

def hadChk (n : ℕ) (rows : List ℕ) : Bool := rows.length == n && allPairs n rows

lemma pairOK_comm (n a b : ℕ) : pairOK n a b = pairOK n b a := by
  simp [pairOK, Nat.xor_comm]

lemma allPairs_get (n : ℕ) : ∀ rows : List ℕ, allPairs n rows = true → ∀ a b, a < b → b < rows.length →
    pairOK n (rows.getD a 0) (rows.getD b 0) = true := by
  intro rows
  induction rows with
  | nil => intro _ a b _ hb; simp at hb
  | cons r rs ih =>
    intro h a b hab hb
    simp only [allPairs, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        simp only [List.length_cons] at hb
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact h1 _ (List.getElem_mem _)
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [List.getD_cons_succ]
        simp only [List.length_cons] at hb
        exact ih h2 a b (by omega) (by omega)

lemma sgn_sq (p : Bool) : ((if p then 1 else -1 : ℤ) * (if p then 1 else -1)) = 1 := by
  cases p <;> rfl

lemma sgn_mul (p q : Bool) : ((if p then 1 else -1 : ℤ) * (if q then 1 else -1)) =
    1 - 2 * (if (p ^^ q) then 1 else 0) := by
  cases p <;> cases q <;> rfl

theorem pmOf_had' {n : ℕ} {rows : List ℕ} (hlen : rows.length = n)
    (hp : ∀ a b, a < b → b < n → pairOK n (rows.getD a 0) (rows.getD b 0) = true) :
    pmOf n rows * (pmOf n rows)ᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pmOf, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [if_true, mul_one]
    rw [sum_congr rfl fun (x : Fin n) _ => sgn_sq ((rows.getD (a : ℕ) 0).testBit (x : ℕ))]
    simp
  · simp only [hab, if_false, mul_zero]
    have key : pairOK n (rows.getD a 0) (rows.getD b 0) = true := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact hp a b h (by omega)
      · rw [pairOK_comm]; exact hp b a h (by omega)
    simp only [pairOK, beq_iff_eq] at key
    simp_rw [sgn_mul, ← Nat.testBit_xor]
    rw [Fin.sum_univ_eq_sum_range (fun i => (1 : ℤ) - 2 * (if ((rows.getD a 0) ^^^ (rows.getD b 0)).testBit i then 1 else 0)) n]
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_range]
    have hpc := pc_eq n ((rows.getD a 0) ^^^ (rows.getD b 0))
    have : (∑ i ∈ range n, if ((rows.getD a 0) ^^^ (rows.getD b 0)).testBit i then (1 : ℤ) else 0) =
        ((pc ((rows.getD a 0) ^^^ (rows.getD b 0)) n : ℕ) : ℤ) := by
      rw [hpc]; push_cast; rfl
    rw [this]
    have : (2 * pc ((rows.getD a 0) ^^^ (rows.getD b 0)) n : ℤ) = n := by exact_mod_cast key
    simp only [nsmul_eq_mul, mul_one]
    linarith

theorem pmOf_had {n : ℕ} {rows : List ℕ} (h : hadChk n rows = true) :
    pmOf n rows * (pmOf n rows)ᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  simp only [hadChk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hp⟩ := h
  exact pmOf_had' hlen fun a b hab hb => allPairs_get n rows hp a b hab (by omega)

def pairsIn (n : ℕ) (rows : List ℕ) (lo hi : ℕ) : Bool :=
  (List.range' lo (hi - lo)).all fun a =>
    (List.range' (a + 1) (n - (a + 1))).all fun b => pairOK n (rows.getD a 0) (rows.getD b 0)

lemma pairsIn_get {n : ℕ} {rows : List ℕ} {lo hi : ℕ} (h : pairsIn n rows lo hi = true) {a b : ℕ}
    (ha : lo ≤ a) (ha' : a < hi) (hab : a < b) (hb : b < n) :
    pairOK n (rows.getD a 0) (rows.getD b 0) = true := by
  simp only [pairsIn, List.all_eq_true, List.mem_range'_1] at h
  exact h a ⟨ha, by omega⟩ b ⟨by omega, by omega⟩

lemma pmOf_pm (n : ℕ) (rows : List ℕ) (a i : Fin n) : pmOf n rows a i = 1 ∨ pmOf n rows a i = -1 := by
  unfold pmOf; split <;> simp

theorem flat_of_chk {n : ℕ} {rows : List ℕ} (h : hadChk n rows = true) :
    Flat ((√(n : ℝ))⁻¹ • (pmOf n rows).map (Int.cast : ℤ → ℝ)) := by
  have := flat_of_pm (pmOf n rows) (pmOf_pm n rows) (by rw [pmOf_had h, Fintype.card_fin])
  simpa [Fintype.card_fin] using this

theorem flat_of_pairs {n : ℕ} {rows : List ℕ} (hlen : rows.length = n)
    (hp : ∀ a b, a < b → b < n → pairOK n (rows.getD a 0) (rows.getD b 0) = true) :
    Flat ((√(n : ℝ))⁻¹ • (pmOf n rows).map (Int.cast : ℤ → ℝ)) := by
  have := flat_of_pm (pmOf n rows) (pmOf_pm n rows) (by rw [pmOf_had' hlen hp, Fintype.card_fin])
  simpa [Fintype.card_fin] using this

end Moulin.Proof.Renyi.FlatM
