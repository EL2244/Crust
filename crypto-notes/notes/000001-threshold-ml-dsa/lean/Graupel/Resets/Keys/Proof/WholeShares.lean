import Common.Tools.Same
import Graupel.Adaptive.Proof.Points
import Graupel.Resets.Keys.Statement.Whole
/-! # Shares at the threshold #C + 1: interpolation, and the law of the shares -/
noncomputable section
namespace Graupel.Resets.After.Whole
open Classical Finset Function Common
open Polynomial hiding C
open Graupel.Adaptive (point point_unit gap_unit vanish)
open Graupel.Tamper (away)
variable {C : Finset Party} {n m : ℕ}

variable (C) in
/-- The polynomial of degree at most #C that is 0 at 0, 1 at party j and 0 at the other parties of C. -/
def basis (j : Party) : Polynomial ZQ := X * Polynomial.C (Ring.inverse (point j)) *
  ∏ k ∈ C.erase j, (X - Polynomial.C (point k)) * Polynomial.C (Ring.inverse (point j - point k))
theorem joining_eq (v i) : joining C v i = ∑ j ∈ C, (basis C j).eval (point i) • v j := by
  simp only [basis, eval_mul, eval_prod, eval_sub, eval_X, eval_C]; rfl
theorem basis_degree {j} (h : j ∈ C) : (basis C j).natDegree ≤ #C := by
  have one : (∏ k ∈ C.erase j, (X - Polynomial.C (point k)) * Polynomial.C (Ring.inverse (point j - point k))).natDegree ≤ #C - 1 :=
    (natDegree_prod_le ..).trans ((sum_le_sum fun k _ => (natDegree_mul_C_le ..).trans (natDegree_X_sub_C_le _)).trans
      (by simp [card_erase_of_mem h]))
  have := card_pos.2 ⟨j, h⟩
  exact natDegree_mul_le.trans ((add_le_add ((natDegree_mul_C_le ..).trans natDegree_X_le) one).trans (by omega))
theorem basis_zero (j) : (basis C j).eval 0 = 0 := by simp [basis]
theorem basis_sum {M : Type} [AddCommGroup M] [Module ZQ M] (v : Party → M) {i} (h : i ∈ C) :
    ∑ j ∈ C, (basis C j).eval (point i) • v j = v i := by
  rw [sum_eq_single i (fun j _ e => ?_) fun e => absurd h e] <;> simp only [basis, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
  · rw [prod_eq_one fun k hk => Ring.mul_inverse_cancel _ (gap_unit (ne_of_mem_erase hk).symm),
      Ring.mul_inverse_cancel _ (point_unit i), one_mul, one_smul]
  · rw [prod_eq_zero (mem_erase.2 ⟨e.symm, h⟩) (by simp), mul_zero, zero_smul]
theorem joining_at (v) {i} (h : i ∈ C) : joining C v i = v i := (joining_eq v i).trans (basis_sum v h)
theorem joining_congr {v v' : Party → RQ} (h : ∀ j ∈ C, v j = v' j) (i) : joining C v i = joining C v' i :=
  sum_congr rfl fun j m => by rw [h j m]
/-- A polynomial of degree at most #C that is 0 at 0 is fixed by its values at C. -/
theorem through (p : Polynomial ZQ) (low : p.natDegree ≤ #C) (zero : p.eval 0 = 0) (x : ZQ) :
    ∑ j ∈ C, (basis C j).eval x * p.eval (point j) = p.eval x := by
  have z := vanish (fun o : Option Party => o.elim 0 point) C.insertNone (∑ j ∈ C, basis C j * Polynomial.C (p.eval (point j)) - p)
    (by
      rintro (_ | i) - (_ | j) - e
      · exact (e rfl).elim
      · simpa using (point_unit j).neg
      · simpa using point_unit i
      · exact gap_unit fun u => e (congrArg some u))
    (degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((natDegree_sub_le ..).trans_lt (by
      rw [card_insertNone, Nat.lt_succ_iff]
      exact max_le (natDegree_sum_le_of_forall_le _ _ fun j h => (natDegree_mul_C_le ..).trans (basis_degree h)) low))))
    (by
      rintro (_ | i) h <;> simp only [eval_sub, eval_finsetSum, eval_mul, eval_C, Option.elim]
      · simp [basis_zero, zero]
      · exact sub_eq_zero.2 (basis_sum (fun j => p.eval (point j)) (some_mem_insertNone.1 h)))
  simpa only [eval_finsetSum, eval_mul, eval_C] using congrArg (Polynomial.eval x) (sub_eq_zero.1 z)
section
variable {M : Type} [AddCommGroup M] [Module ZQ M]
/-- The value at party i of the polynomial with the coefficients a and no constant term. -/
def curve (a : Fin n → M) (i : Party) : M := ∑ k, point i ^ (k.val + 1) • a k
theorem curve_add (a b : Fin n → M) (i) : curve (a + b) i = curve a i + curve b i := by
  simp only [curve, Pi.add_apply, smul_add, sum_add_distrib]
theorem curve_sub (a b : Fin n → M) (i) : curve (a - b) i = curve a i - curve b i := by
  simp only [curve, Pi.sub_apply, smul_sub, sum_sub_distrib]
theorem curve_fixed (h : n = #C) (Y : M) (a : Fin n → M) (i) :
    Y + curve a i = away C i • Y + ∑ j ∈ C, (basis C j).eval (point i) • (Y + curve a j) := by
  let p : Polynomial ZQ := 1 - ∏ j ∈ C, (1 - Polynomial.C (Ring.inverse (point j)) * X)
  have value (j) : p.eval (point j) = 1 - away C j := by
    simp only [p, eval_sub, eval_prod, eval_one, eval_mul, eval_C, eval_X]; rfl
  have one := through (C := C) p ((natDegree_sub_le ..).trans (max_le (by simp) ((natDegree_prod_le ..).trans
    ((sum_le_sum (g := fun _ => 1) fun j _ => (natDegree_sub_le ..).trans (max_le (by simp)
      ((natDegree_C_mul_le ..).trans natDegree_X_le))).trans (by simp))))) (by simp [p, eval_prod]) (point i)
  rw [value, sum_congr rfl fun j m => by
    rw [value, show away C j = 0 from prod_eq_zero m (sub_eq_zero.2 (Ring.inverse_mul_cancel _ (point_unit j)).symm),
      sub_zero, mul_one]] at one
  have power (k : Fin n) : ∑ j ∈ C, (basis C j).eval (point i) * point j ^ (k.val + 1) = point i ^ (k.val + 1) := by
    simpa only [eval_pow, eval_X] using through (C := C) (X ^ (k.val + 1)) ((natDegree_X_pow_le _).trans (by omega)) (by simp) (point i)
  simp only [curve, smul_add, sum_add_distrib, smul_sum, smul_smul]
  rw [← sum_smul, one, sum_comm, ← add_assoc, ← add_smul, add_sub_cancel, one_smul]
  exact congrArg (Y + ·) (sum_congr rfl fun k _ => by rw [← sum_smul, power])
theorem curve_through (h : n = #C) (v : Party → M) :
    ∃ c : Fin n → M, ∀ i, curve c i = ∑ j ∈ C, (basis C j).eval (point i) • v j := by
  refine ⟨fun k => ∑ j ∈ C, (basis C j).coeff (k.val + 1) • v j, fun i => ?_⟩
  simp only [curve, smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j u => ?_
  rw [← sum_smul, eval_eq_sum_range' (Nat.lt_succ_of_le (basis_degree u)), sum_range_succ', coeff_zero_eq_eval_zero, basis_zero,
    zero_mul, add_zero, ← h, sum_range]
  exact congrArg (· • v j) (sum_congr rfl fun k _ => mul_comm ..)
theorem curve_pad (h : n ≤ m) (a : Fin n → M) : ∃ b : Fin m → M, ∀ i, curve b i = curve a i :=
  ⟨extend (Fin.castLE h) a 0, fun i => (Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _
    (fun k u => by rw [extend_apply' _ _ _ u, Pi.zero_apply, smul_zero])
    fun k => by rw [(Fin.castLE_injective h).extend_apply]; rfl).symm⟩
end
/-- A dealt share at the threshold #C + 1 is fixed by the key and the shares of C. -/
theorem share_eq (h : n = #C) (Y : RQ) (a : Fin n → RQ) (i) :
    Y + curve a i = away C i • Y + joining C (fun j => Y + curve a j) i :=
  (curve_fixed h Y a i).trans (congrArg (_ + ·) (joining_eq _ i).symm)
/-- Uniform coefficients of degree #C, plus a uniform polynomial less its part that C fixes, give uniform coefficients. -/
theorem law {Q β : Type} {R : Q → Type} (h : n = #C) (le : n ≤ m) (f : (Party → RQ) → Prog Q R β) :
    (sample (unif (Fin n → RQ)) >>= fun a => sample (unif (Fin m → RQ)) >>= fun b =>
      f fun i => curve a i + (curve b i - joining C (curve b) i)).Same (sample (unif (Fin m → RQ)) >>= fun b => f (curve b)) := by
  refine (Prog.Same.sample_swap _ _ _).trans (Prog.Same.trans (.right _ fun b => ?_) ((Prog.Same.sample_swap _ _ fun b (a : Fin n → RQ) =>
    f fun i => curve a i + curve b i).trans (Prog.Same.trans (.right _ fun a => ?_) (.sample_const (unif (Fin n → RQ)) _))))
  · obtain ⟨c, e⟩ := curve_through (C := C) h (curve b)
    refine Prog.Same.trans (.of_eq ?_) (.sample_unif_equiv (Equiv.subRight c) fun a => f fun i => curve a i + curve b i)
    refine bind_congr fun a => congrArg f (funext fun i => ?_)
    rw [Equiv.subRight_apply, curve_sub, e, joining_eq]; abel
  · obtain ⟨c, e⟩ := curve_pad le a
    refine Prog.Same.trans (.of_eq ?_) (.sample_unif_equiv (Equiv.addLeft c) fun b => f (curve b))
    refine bind_congr fun b => congrArg f (funext fun i => ?_)
    rw [Equiv.coe_addLeft, curve_add, e]
end Graupel.Resets.After.Whole
