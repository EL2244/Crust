import Refine.Freshet.Proof.Setting
import Refine.Freshet.Proof.DecodeNewton
/-! # Lists of coefficients as polynomials -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Polynomial ControlFlow
open Refine.RangeKeys (fq Red)

theorem get_past {l : List U32} {k : ℕ} (h : l.length ≤ k) : (l[k]!.val : Fq) = 0 := by
  rw [getElem!_neg l k (by omega)]; rfl
theorem get_set {l : List U32} {i : ℕ} (h : i < l.length) (a : U32) (k : ℕ) : (l.set i a)[k]! = if k = i then a else l[k]! := by
  split
  · subst_vars; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
theorem get_zero (l : List U32) (k : ℕ) : ((l ++ [0#u32])[k]!.val : Fq) = l[k]!.val := by
  rcases lt_trichotomy k l.length with c | rfl | c
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left c]
  · rw [get_past le_rfl]; simp
  · rw [get_past c.le, get_past (by simp; omega)]
theorem polyOf_coeff (l : List U32) (k : ℕ) : (polyOf l).coeff k = l[k]!.val := by
  simp only [polyOf, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split
  · rfl
  · rw [get_past (by omega)]
@[simp] theorem polyOf_nil : polyOf [] = 0 := by simp [polyOf]
theorem polyOf_one : polyOf [1#u32] = 1 := by simp [polyOf]
theorem polyOf_zero (l : List U32) : polyOf (l ++ [0#u32]) = polyOf l := by
  ext k; rw [polyOf_coeff, polyOf_coeff, get_zero]
theorem polyOf_zeros (n : ℕ) : polyOf (List.replicate n 0#u32) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ', polyOf_zero, ih]
theorem polyOf_set {l : List U32} {i : ℕ} (h : i < l.length) (a : U32) :
    polyOf (l.set i a) = polyOf l + monomial i ((a.val : Fq) - l[i]!.val) := by
  ext k
  rw [coeff_add, polyOf_coeff, polyOf_coeff, get_set h, coeff_monomial]
  by_cases c : k = i
  · subst c; simp
  · simp [c, Ne.symm c]

/-- The number of coefficients up to the last that is not zero. -/
def size (p : Fq[X]) : ℕ := if p = 0 then 0 else p.natDegree + 1
@[simp] theorem size_zero : size 0 = 0 := by simp [size]
theorem size_of_ne {p : Fq[X]} (h : p ≠ 0) : size p = p.natDegree + 1 := if_neg h
theorem size_le_succ (p : Fq[X]) : size p ≤ p.natDegree + 1 := by unfold size; split <;> omega
theorem size_lt {a b : Fq[X]} : size a < size b ↔ a.degree < b.degree := by
  by_cases hb : b = 0
  · simp [hb]
  by_cases ha : a = 0
  · simp [ha, size_of_ne hb, bot_lt_iff_ne_bot, hb]
  · rw [size_of_ne ha, size_of_ne hb, Nat.add_lt_add_iff_right, natDegree_lt_natDegree_iff ha]
theorem size_le (l : List U32) : size (polyOf l) ≤ l.length := by
  by_cases h : polyOf l = 0
  · simp [h]
  · rw [size_of_ne h]
    by_contra c
    exact leadingCoeff_ne_zero.2 h (by rw [leadingCoeff, polyOf_coeff, get_past (by omega)])
/-- The words lie below q, and the last is not zero. -/
def Tight (l : List U32) : Prop := Red l ∧ l.length = size (polyOf l)
theorem tight_nil : Tight [] := by simp [Tight]
theorem tight_of_last {l : List U32} (h : Red l) (hl : (l[l.length - 1]!.val : Fq) ≠ 0) : Tight l := by
  rw [← polyOf_coeff] at hl
  have h0 : polyOf l ≠ 0 := fun c => hl (by simp [c])
  have := le_natDegree_of_ne_zero hl
  have := size_le l
  exact ⟨h, by rw [size_of_ne h0] at *; omega⟩
theorem Tight.ne_zero {l : List U32} (h : Tight l) (hl : 0 < l.length) : polyOf l ≠ 0 := fun c => by
  have := h.2; simp [c] at this; simp [this] at hl
theorem Tight.last {l : List U32} (h : Tight l) (hl : 0 < l.length) :
    (l[l.length - 1]!.val : Fq) = (polyOf l).leadingCoeff := by
  rw [leadingCoeff, polyOf_coeff, h.2, size_of_ne (h.ne_zero hl), Nat.add_sub_cancel]

theorem div_mod_unique {a b c r : Fq[X]} (e : a = c * b + r) (h : r.degree < b.degree) : a / b = c ∧ a % b = r := by
  have hb := ne_zero_of_lt h
  have m : a % b = r := by
    rw [e, add_mod, EuclideanDomain.mod_eq_zero.2 (dvd_mul_left _ _), zero_add, (mod_eq_self_iff hb).2 h]
  have := EuclideanDomain.div_add_mod a b
  rw [m] at this
  exact ⟨mul_left_cancel₀ hb (by linear_combination this + e), m⟩
theorem size_div {a b : Fq[X]} (hb : b ≠ 0) : size (a / b) = size a + 1 - size b := by
  rcases lt_or_ge a.degree b.degree with c | c
  · have := size_lt.2 c
    rw [(Polynomial.div_eq_zero_iff hb).2 c, size_zero]; omega
  · obtain ⟨h0, e⟩ := natDegree_div_add hb c
    have ha : a ≠ 0 := fun z => h0 (by simp [z])
    rw [size_of_ne h0, size_of_ne ha, size_of_ne hb]; omega
/-- One step of long division lowers the degree. -/
theorem lead_falls {a b : Fq[X]} (ha : a ≠ 0) (hb : b ≠ 0) {k : ℕ} (hk : k + b.natDegree = a.natDegree) :
    (a - monomial k (a.leadingCoeff * b.leadingCoeff⁻¹) * b).degree < a.degree := by
  have la := leadingCoeff_ne_zero.2 ha
  have lb := leadingCoeff_ne_zero.2 hb
  have c : a.leadingCoeff * b.leadingCoeff⁻¹ ≠ 0 := mul_ne_zero la (inv_ne_zero lb)
  refine degree_sub_lt_left ?_ ha ?_
  · rw [degree_mul, degree_monomial _ c, degree_eq_natDegree ha, degree_eq_natDegree hb, ← hk, Nat.cast_add]
  · rw [leadingCoeff_mul, leadingCoeff_monomial, inv_mul_cancel_right₀ lb]

end Refine.Freshet
