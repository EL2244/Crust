import LowerBounds.Generic.Statement
/-! # Lagrange coefficients for the simulation of partial signatures

The shares lie on a polynomial of degree `T - 1`, so a share at an honest point is a combination of the key, at the point
`0`, and of the `T - 1` corrupt shares. The coefficient of the key, times `N!`, is an integer of size at most `N^N`. -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common Polynomial
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime]

/-- The point of party `i`, as a number. -/
def ptZ (N : ℕ) (P : ℕ) (i : Fin N) : ZMod P := ((i.val + 1 : ℕ) : ZMod P)

theorem ptZ_ne_zero {N : ℕ} (hN : N < P) (i : Fin N) : ptZ N P i ≠ 0 := by
  intro h
  rw [ptZ, ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd (Nat.succ_pos _) h) (by omega)

omit [Fact P.Prime] in
theorem ptZ_injective {N : ℕ} (hN : N < P) : Function.Injective (ptZ N P) := by
  intro i j h
  rw [ptZ, ptZ, ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact Fin.ext (by omega)

/-- The Lagrange coefficient, as in the statement. -/
def lagZ (S : Finset (ZMod P)) (s x : ZMod P) : ZMod P := ∏ s' ∈ S.erase s, (x - s') * (s - s')⁻¹

theorem eval_basis (S : Finset (ZMod P)) (s x : ZMod P) :
    (Lagrange.basis S id s).eval x = lagZ S s x := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X, id, lagZ]
  exact prod_congr rfl fun _ _ => mul_comm _ _

/-- Interpolation: a polynomial of degree below `#S` is the sum of its values at `S` times the Lagrange coefficients. -/
theorem interp (S : Finset (ZMod P)) (f : (ZMod P)[X]) (hf : f.degree < S.card) (x : ZMod P) :
    f.eval x = ∑ s ∈ S, f.eval s * lagZ S s x := by
  have h := Lagrange.eq_interpolate (s := S) (v := id) (Set.injOn_id _) hf
  conv_lhs => rw [h]
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, id, eval_basis]

section Shares
variable {N T n : ℕ} (C : Finset (Fin N))

/-- The nodes: `0` and the corrupt points. -/
def nodes : Finset (ZMod P) := insert 0 (C.image (ptZ N P))

theorem zero_not_mem_image (hN : N < P) : (0 : ZMod P) ∉ C.image (ptZ N P) := by
  simp only [mem_image, not_exists, not_and]
  exact fun i _ h => ptZ_ne_zero hN i h

theorem card_nodes (hN : N < P) : (nodes C : Finset (ZMod P)).card = C.card + 1 := by
  rw [nodes, card_insert_of_notMem (zero_not_mem_image C hN), card_image_of_injective _ (ptZ_injective hN)]

/-- The polynomial of one coordinate of the dealing. -/
def sharePoly (k0 : ZMod P) (c : Fin (T - 1) → ZMod P) : (ZMod P)[X] :=
  Polynomial.C k0 + ∑ d : Fin (T - 1), Polynomial.C (c d) * X ^ (d.val + 1)

theorem sharePoly_degree (k0 : ZMod P) (c : Fin (T - 1) → ZMod P) (hT : 1 ≤ T) :
    (sharePoly k0 c).degree < T := by
  refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ((degree_C_le).trans_lt (by exact_mod_cast (show 0 < T by omega))) ?_)
  refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun d _ => ?_)
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact_mod_cast (by omega : d.val + 1 < T)

theorem sharePoly_eval (k0 : ZMod P) (c : Fin (T - 1) → ZMod P) (x : ZMod P) :
    (sharePoly k0 c).eval x = k0 + ∑ d : Fin (T - 1), c d * x ^ (d.val + 1) := by
  simp [sharePoly, eval_finsetSum]

/-- A share at any point is the key's coefficient times the key plus the corrupt shares' coefficients times them. -/
theorem share_split (hN : N < P) (hT : C.card + 1 = T) (k0 : ZMod P) (c : Fin (T - 1) → ZMod P) (i : Fin N) :
    k0 + ∑ d : Fin (T - 1), c d * ptZ N P i ^ (d.val + 1) =
      lagZ (nodes C) 0 (ptZ N P i) * k0 + ∑ j ∈ C, lagZ (nodes C) (ptZ N P j) (ptZ N P i) *
        (k0 + ∑ d : Fin (T - 1), c d * ptZ N P j ^ (d.val + 1)) := by
  have hdeg : (sharePoly k0 c).degree < (nodes C : Finset (ZMod P)).card := by
    rw [card_nodes C hN, hT]; exact sharePoly_degree k0 c (by omega)
  have h := interp (nodes C) (sharePoly k0 c) hdeg (ptZ N P i)
  rw [nodes, sum_insert (zero_not_mem_image C hN), sum_image fun a _ b _ h => ptZ_injective hN h] at h
  simp only [sharePoly_eval, zero_pow (Nat.succ_ne_zero _), mul_zero, sum_const_zero, add_zero] at h
  rw [← nodes] at h
  rw [h, mul_comm (k0) _]
  congr 1
  exact sum_congr rfl fun j _ => mul_comm _ _

end Shares

section Zero
variable {N : ℕ} (C : Finset (Fin N))

theorem erase_nodes (hN : N < P) : (nodes C : Finset (ZMod P)).erase 0 = C.image (ptZ N P) := by
  rw [nodes, erase_insert (zero_not_mem_image C hN)]

theorem factorial_eq : ((N.factorial : ℕ) : ZMod P) = ∏ k : Fin N, ptZ N P k := by
  rw [← Finset.prod_range_add_one_eq_factorial, ← Fin.prod_univ_eq_prod_range (fun k => k + 1) N, Nat.cast_prod]
  rfl

/-- The key's coefficient, times `N!`, is an integer of size at most `N^N`. -/
theorem zero_coeff (hN : N < P) (i : Fin N) : ∃ z : ℤ, |z| ≤ (N : ℤ) ^ N ∧
    ((N.factorial : ℕ) : ZMod P) * lagZ (nodes C) 0 (ptZ N P i) = (z : ZMod P) := by
  refine ⟨(∏ k ∈ Cᶜ, ((k.val + 1 : ℕ) : ℤ)) * ∏ j ∈ C, ((j.val : ℤ) - i.val), ?_, ?_⟩
  · rw [abs_mul, abs_prod, abs_prod]
    have h1 : ∏ k ∈ Cᶜ, |((k.val + 1 : ℕ) : ℤ)| ≤ ∏ _k ∈ Cᶜ, (N : ℤ) :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => by rw [abs_of_nonneg (by positivity)]; exact_mod_cast k.isLt
    have h2 : ∏ j ∈ C, |(j.val : ℤ) - i.val| ≤ ∏ _j ∈ C, (N : ℤ) :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => by
        rw [abs_le]; constructor <;> (have := j.isLt; have := i.isLt; omega)
    calc _ ≤ (∏ _k ∈ Cᶜ, (N : ℤ)) * ∏ _j ∈ C, (N : ℤ) :=
          mul_le_mul h1 h2 (prod_nonneg fun _ _ => abs_nonneg _) (prod_nonneg fun _ _ => by positivity)
      _ = (N : ℤ) ^ N := by
          have hc : C.card ≤ N := by simpa using card_le_univ C
          rw [prod_const, prod_const, ← pow_add, card_compl, Fintype.card_fin, Nat.sub_add_cancel hc]
  · rw [factorial_eq, ← prod_mul_prod_compl C, lagZ, erase_nodes C hN, prod_image fun a _ b _ h => ptZ_injective hN h]
    push_cast
    rw [mul_comm (∏ k ∈ C, ptZ N P k), mul_assoc, ← prod_mul_distrib]
    congr 1
    · exact prod_congr rfl fun k _ => by simp [ptZ]
    · refine prod_congr rfl fun j _ => ?_
      have hj := ptZ_ne_zero hN j
      simp only [ptZ] at hj ⊢
      field_simp
      push_cast
      ring

end Zero

end LowerBounds.Generic
