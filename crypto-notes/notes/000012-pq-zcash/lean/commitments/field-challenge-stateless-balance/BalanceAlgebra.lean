import Mathlib
/-! Balance: the deterministic algebra over a field F. -/
open Finset
namespace BalanceAlgebra
variable {F : Type*} [Field F]

/-- tag: a wrong row word vs ≠ v meets both tag equations for exactly one x0 -/
theorem tag_one (v w vs ws : F) (h : vs ≠ v) (x : F) :
    w + x * v = ws + x * vs ↔ x = (w - ws) / (vs - v) := by
  rw [eq_div_iff (sub_ne_zero.2 h)]; constructor <;> intro e <;> linear_combination -e

/-- edge: p+p' ≠ P passes for exactly one x (k=2 form: p,p',P := v*,v*',V) -/
theorem edge_one (p p' n n' P Nu : F) (h : p + p' ≠ P) (x : F) :
    (n + x * p) + (n' + x * p') = Nu + x * P ↔ x = (Nu - n - n') / (p + p' - P) := by
  rw [eq_div_iff (sub_ne_zero.2 h)]; constructor <;> intro e <;> linear_combination e

theorem telescope {G : Type*} [AddCommGroup G] {k : ℕ} (p : Fin k → Fin k → G) :
    ∑ i, ∑ j with j ≠ i, p i j = ∑ i, ∑ j with i < j, (p i j + p j i) := by
  simp only [sum_add_distrib, sum_filter]
  have e : ∀ i j : Fin k, (if j ≠ i then p i j else 0)
      = (if i < j then p i j else 0) + (if j < i then p i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with c | rfl | c
    · simp [c, c.not_gt, c.ne']
    · simp
    · simp [c, c.not_gt, c.ne]
  simp only [e, sum_add_distrib]
  congr 1
  exact sum_comm

theorem lift (N : ℕ) [CharP F N] (a b : ℤ) (h : (a : F) = b) (hr : |a - b| < N) : a = b := by
  have : (N : ℤ) ∣ a - b := (CharP.intCast_eq_zero_iff F N _).1 (by push_cast; rw [h, sub_self])
  have := Int.eq_zero_of_abs_lt_dvd this hr
  omega

theorem range_ok {k : ℕ} (hk : k ≤ 2 ^ 11) (v : Fin k → ℤ) (hv : ∀ i, v i ∈ Set.Ico (-2 ^ 51) (2 ^ 51)) (V : ℤ)
    (hV : |V| < 2 ^ 63) : |∑ i, v i - V| < 2 ^ 64 := by
  have h1 : |∑ i, v i| ≤ ∑ _i : Fin k, (2 ^ 51 : ℤ) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_le.2 ⟨(hv i).1, (hv i).2.le⟩)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : (k : ℤ) ≤ 2 ^ 11 := by exact_mod_cast hk
  have := abs_sub (∑ i, v i) V
  nlinarith

/-- Balance, composed. v,w: the extracted values. vs,ws,p,n: the (unique) row words, which satisfy
each accepted field-challenge system. P,Nu,x are read at i<j only. A wrong sum forces a hash value onto a single
point that is a function of data fixed before it (x0: v,w,vs,ws; x: four words, P, Nu). -/
theorem balance_form (N : ℕ) [CharP F N] (hN : 2 ^ 64 ≤ N) {k : ℕ} (hk : k ≤ 2 ^ 11)
    (v : Fin k → ℤ) (hv : ∀ i, v i ∈ Set.Ico (-2 ^ 51) (2 ^ 51)) (V : ℤ) (hV : |V| < 2 ^ 63)
    (w vs ws tag x0 z : Fin k → F) (p n y x P Nu : Fin k → Fin k → F)
    (early : ∀ i, tag i = w i + x0 i * v i)
    (fcTag : ∀ i, tag i = ws i + x0 i * vs i)
    (fcY : ∀ i j, i ≠ j → y i j = n i j + x (min i j) (max i j) * p i j)
    (fcZ : ∀ i, z i = vs i + ∑ j with j ≠ i, p i j)
    (edge : ∀ i j, i < j → y i j + y j i = Nu i j + x i j * P i j)
    (total : ∑ i, z i - ∑ i, ∑ j with i < j, P i j = V) :
    ∑ i, v i = V ∨ (∃ i, vs i ≠ v i ∧ x0 i = (w i - ws i) / (vs i - v i)) ∨
      ∃ i j, i < j ∧ p i j + p j i ≠ P i j ∧
        x i j = (Nu i j - n i j - n j i) / (p i j + p j i - P i j) := by
  by_cases h1 : ∃ i, vs i ≠ v i
  · obtain ⟨i, h⟩ := h1
    exact .inr (.inl ⟨i, h, (tag_one _ _ _ _ h _).1 ((early i).symm.trans (fcTag i))⟩)
  by_cases h2 : ∃ i j, i < j ∧ p i j + p j i ≠ P i j
  · obtain ⟨i, j, c, h⟩ := h2
    refine .inr (.inr ⟨i, j, c, h, (edge_one _ _ _ _ _ _ h _).1 ?_⟩)
    have := edge i j c
    rwa [fcY i j c.ne, fcY j i c.ne', min_comm j, max_comm j, min_eq_left c.le, max_eq_right c.le] at this
  push Not at h1 h2
  left
  refine lift (F := F) N _ _ ?_ ((range_ok hk v hv V hV).trans_le (by exact_mod_cast hN))
  rw [← total]
  simp only [fcZ, h1]
  rw [sum_add_distrib, telescope,
    sum_congr rfl fun i _ => sum_congr rfl fun j hj => h2 i j (mem_filter.1 hj).2]
  push_cast; ring

/-- k=2 form -/
theorem balance_check_k2 (N : ℕ) [CharP F N] (hN : 2 ^ 64 ≤ N)
    (v : Fin 2 → ℤ) (hv : ∀ i, v i ∈ Set.Ico (-2 ^ 51) (2 ^ 51)) (V : ℤ) (hV : |V| < 2 ^ 63)
    (w vs ws tag x0 n y : Fin 2 → F) (x Nu : F)
    (early : ∀ i, tag i = w i + x0 i * v i) (fcTag : ∀ i, tag i = ws i + x0 i * vs i)
    (fcY : ∀ i, y i = n i + x * vs i) (edge : y 0 + y 1 = Nu + x * V) :
    v 0 + v 1 = V ∨ (∃ i, vs i ≠ v i ∧ x0 i = (w i - ws i) / (vs i - v i)) ∨
      (vs 0 + vs 1 ≠ V ∧ x = (Nu - n 0 - n 1) / (vs 0 + vs 1 - V)) := by
  by_cases h1 : ∃ i, vs i ≠ v i
  · obtain ⟨i, h⟩ := h1
    exact .inr (.inl ⟨i, h, (tag_one _ _ _ _ h _).1 ((early i).symm.trans (fcTag i))⟩)
  by_cases h : vs 0 + vs 1 = V
  · push Not at h1
    left
    have := range_ok (by norm_num) v hv V hV
    rw [Fin.sum_univ_two] at this
    exact lift (F := F) N _ _ (by push_cast; rw [← h1, ← h1, h]) (this.trans_le (by exact_mod_cast hN))
  · exact .inr (.inr ⟨h, (edge_one _ _ _ _ _ _ h _).1 (by rw [← fcY, ← fcY, edge])⟩)

end BalanceAlgebra
#print axioms BalanceAlgebra.telescope
#print axioms BalanceAlgebra.balance_form
#print axioms BalanceAlgebra.balance_check_k2
