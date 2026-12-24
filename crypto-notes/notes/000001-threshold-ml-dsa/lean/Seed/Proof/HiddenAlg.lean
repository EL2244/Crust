import Seed.Statement.Values
/-! # Interpolation facts for the shift of tested views -/
noncomputable section
namespace Seed.HiddenAlg
open Classical Finset Polynomial
variable {F M N ι : Type} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

/-- The function g is a polynomial of degree below m, with coefficients in M. -/
def Poly (m : ℕ) (g : F → M) : Prop := ∃ c : ℕ → M, ∀ x, g x = ∑ k ∈ range m, x ^ k • c k

theorem weight_eq (J : Finset F) (i x : F) :
    ∏ l ∈ J.erase i, (x - l) / (i - l) = (Lagrange.basis J id i).eval x := by
  rw [Lagrange.basis, Polynomial.eval_prod]
  refine prod_congr rfl fun l _ => ?_
  simp [Lagrange.basisDivisor, div_eq_inv_mul]

theorem sum_weight_pow (J : Finset F) {k : ℕ} (hk : k < #J) (x : F) :
    ∑ i ∈ J, (∏ l ∈ J.erase i, (x - l) / (i - l)) * i ^ k = x ^ k := by
  have h := Lagrange.eq_interpolate (s := J) (v := id) (f := (Polynomial.X : Polynomial F) ^ k)
    (Set.injOn_id _) (by rw [Polynomial.degree_X_pow]; exact_mod_cast hk)
  have h' := congrArg (Polynomial.eval x) h
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h'
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, id] at h'
  rw [h']
  exact sum_congr rfl fun i _ => by rw [weight_eq, mul_comm]

theorem through_congr {J : Finset F} {y y' : F → M} (h : ∀ i ∈ J, y i = y' i) (x : F) :
    through J y x = through J y' x :=
  sum_congr rfl fun i hi => by rw [h i hi]
theorem through_node {J : Finset F} {i : F} (hi : i ∈ J) (y : F → M) : through J y i = y i := by
  unfold through
  rw [sum_eq_single_of_mem i hi]
  · rw [prod_eq_one fun l hl => div_self (sub_ne_zero.2 (ne_of_mem_erase hl).symm), one_smul]
  · intro b _ hb
    rw [prod_eq_zero (i := i) (mem_erase.2 ⟨hb.symm, hi⟩) (by simp), zero_smul]
theorem through_add (J : Finset F) (y y' : F → M) (x : F) :
    through J (fun i => y i + y' i) x = through J y x + through J y' x := by
  simp only [through, smul_add, sum_add_distrib]
theorem through_sub (J : Finset F) (y y' : F → M) (x : F) :
    through J (fun i => y i - y' i) x = through J y x - through J y' x := by
  simp only [through, smul_sub, sum_sub_distrib]
theorem through_map (J : Finset F) (g : M →ₗ[F] N) (y : F → M) (x : F) :
    through J (fun i => g (y i)) x = g (through J y x) := by
  simp only [through, map_sum, map_smul]
theorem through_smul_const (J : Finset F) (a : F → F) (e : M) (x : F) :
    through J (fun i => a i • e) x = through J a x • e := by
  simp only [through, smul_smul, sum_smul, smul_eq_mul]
theorem through_zero (J : Finset F) (x : F) : through J (fun _ => (0 : M)) x = 0 := by
  simp only [through, smul_zero, sum_const_zero]

/-- through reproduces a polynomial of degree below the size of J. -/
theorem through_poly {m : ℕ} {g : F → M} (hg : Poly m g) {J : Finset F} (hJ : m ≤ #J) (x : F) :
    through J g x = g x := by
  obtain ⟨c, hc⟩ := hg
  have e : g = fun x => ∑ k ∈ range m, x ^ k • c k := funext hc
  subst e
  simp only [through, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  simp only [smul_smul]
  rw [← sum_smul, sum_weight_pow J (lt_of_lt_of_le (mem_range.1 hk) hJ)]

/-- A polynomial's values, times a fixed vector, form a polynomial function of degree below its natDegree + 1. -/
theorem poly_eval (q : Polynomial F) (e : M) : Poly (q.natDegree + 1) fun x => q.eval x • e :=
  ⟨fun k => q.coeff k • e, fun x => by
    show q.eval x • e = _
    rw [eval_eq_sum_range, sum_smul]
    exact sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]⟩

/-- The polynomial prod over Z of (1 - X/z): 1 at 0, 0 on Z, of degree at most the size of Z. -/
def vanish (Z : Finset F) : Polynomial F := ∏ z ∈ Z, (1 - C z⁻¹ * X)

theorem vanish_zero (Z : Finset F) : (vanish Z).eval 0 = 1 := by
  simp [vanish, eval_prod]
theorem vanish_mem {Z : Finset F} {x : F} (hx : x ∈ Z) (h0 : x ≠ 0) : (vanish Z).eval x = 0 := by
  rw [vanish, eval_prod]
  exact prod_eq_zero hx (by simp [inv_mul_cancel₀ h0])
theorem natDegree_vanish (Z : Finset F) : (vanish Z).natDegree ≤ #Z := by
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => 1) fun z _ => ?_).trans (by simp)
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

/-- The value at x of vanish Z, as 1 plus its higher coefficients. -/
theorem vanish_eval_eq {Z : Finset F} {m : ℕ} (hm : #Z ≤ m) (x : F) :
    (vanish Z).eval x = 1 + ∑ k : Fin m, x ^ (k.val + 1) * (vanish Z).coeff (k.val + 1) := by
  have hd : (vanish Z).natDegree < m + 1 := lt_of_le_of_lt ((natDegree_vanish Z).trans hm) (Nat.lt_succ_self m)
  rw [eval_eq_sum_range' hd, sum_range_succ', Fin.sum_univ_eq_sum_range (fun k => x ^ (k + 1) * (vanish Z).coeff (k + 1))]
  have h0 : (vanish Z).coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, vanish_zero]
  rw [h0]
  simp only [pow_zero, mul_one]
  rw [add_comm]
  exact congrArg₂ _ rfl (sum_congr rfl fun k _ => mul_comm _ _)
end Seed.HiddenAlg
