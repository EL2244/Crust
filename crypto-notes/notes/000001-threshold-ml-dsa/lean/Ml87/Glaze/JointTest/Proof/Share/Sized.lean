import Ml87.Glaze.JointTest.Proof.Share.Series
-- A copy of `JointTest.Proof.Share.Sized`, cut to what is used here, with no constant changed.
/-! # Series that are products over the roots, and series in one linear form -/
noncomputable section
namespace JointTest.Share
open Finset Classical Polynomial Ser
variable {R : Type} [CommRing R]

/-- A product over the five roots. -/
def across (g : Fin 5 → ℕ × ℕ → R) : Ser R := fun α => ∏ i, g i (α i)
theorem across_mul (g g' : Fin 5 → ℕ × ℕ → R) : across g * across g' = across fun i a => ∑ b ∈ Iic a, g i b * g' i (a - b) := funext fun α => by
  rw [Ser.mul_apply, across, prod_univ_sum]
  exact sum_congr (by ext; simp [Pi.le_def]) fun β _ => prod_mul_distrib.symm
theorem sum_Iic_pair {M : Type} [AddCommMonoid M] (a : ℕ × ℕ) (f : ℕ × ℕ → M) :
    ∑ b ∈ Iic a, f b = ∑ x ∈ range (a.1 + 1), ∑ y ∈ range (a.2 + 1), f (x, y) := by
  rw [← sum_product']
  exact sum_congr (by ext; simp [Prod.le_def, Nat.lt_succ_iff]) fun _ _ => rfl
def mono (u : Fin 5 → R × R) (α : Deg) : R := ∏ i, ((u i).1 ^ (α i).1 * (u i).2 ^ (α i).2)
theorem mono_add (u : Fin 5 → R × R) (α β : Deg) : mono u (α + β) = mono u α * mono u β := by
  simp only [mono, ← prod_mul_distrib, Pi.add_apply, Prod.fst_add, Prod.snd_add, pow_add]
  exact prod_congr rfl fun _ _ => by ring
theorem mono_smul (x : R) (u : Fin 5 → R × R) (α : Deg) : mono (x • u) α = x ^ size α * mono u α := by
  simp only [mono, size, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, pow_add]
  exact prod_congr rfl fun _ _ => by ring
theorem mono_one (α : Deg) : mono (1 : Fin 5 → R × R) α = 1 := by simp [mono]
variable [Algebra ℚ R]
/-- The series `Σ m_n L^n / n!` in the linear form `L` with the coefficients `u`. -/
def sized (m : ℕ → R) (u : Fin 5 → R × R) : Ser R := fun α => (fact α : ℚ)⁻¹ • (m (size α) * mono u α)
/-- The exponential of a linear form. -/
def ex (u : Fin 5 → R × R) : Ser R := sized 1 u
theorem ex_eq (u : Fin 5 → R × R) : ex u = across fun i a => ((a.1.factorial : ℚ)⁻¹ • (u i).1 ^ a.1) * ((a.2.factorial : ℚ)⁻¹ • (u i).2 ^ a.2) :=
  funext fun α => by
    simp only [ex, sized, across, fact, mono, Pi.one_apply, one_mul, smul_mul_smul_comm, prod_smul, Nat.cast_prod, Nat.cast_mul, ← prod_inv_distrib, mul_inv]
theorem binom (x y : R) (n : ℕ) : ∑ j ∈ range (n + 1), ((j.factorial : ℚ)⁻¹ • x ^ j) * (((n - j).factorial : ℚ)⁻¹ • y ^ (n - j)) =
    (n.factorial : ℚ)⁻¹ • (x + y) ^ n := by
  rw [add_pow, smul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [smul_mul_smul_comm, mul_comm _ (n.choose j : R), ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    Nat.cast_choose ℚ (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  congr 1
  field_simp
theorem ex_add (u v : Fin 5 → R × R) : ex (u + v) = ex u * ex v := by
  rw [ex_eq, ex_eq, ex_eq, across_mul]
  refine congrArg across (funext fun i => funext fun a => ?_)
  rw [sum_Iic_pair, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← binom, ← binom, sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm ..
theorem ex_zero : ex (0 : Fin 5 → R × R) = 1 := funext fun α => by
  rw [ex, sized, Ser.one_apply, ← zero_smul R (1 : Fin 5 → R × R), mono_smul, mono_one]
  split_ifs with h
  · simp [h, fact, size_zero]
  · simp [zero_pow (mt size_zero_iff.1 h)]
theorem ex_sum {ι : Type} (s : Finset ι) (u : ι → Fin 5 → R × R) : ex (∑ p ∈ s, u p) = ∏ p ∈ s, ex (u p) := by
  induction s using Finset.cons_induction with
  | empty => exact ex_zero
  | cons i s _ ih => rw [sum_cons, prod_cons, ex_add, ih]
theorem vandermonde (α : Deg) (j : ℕ) : ∑ β ∈ Iic α with size β = j, (fact β : ℚ)⁻¹ * (fact (α - β) : ℚ)⁻¹ = (fact α : ℚ)⁻¹ * (size α).choose j := by
  have h := congrArg (coeff · j) (congrFun (ex_add (R := ℚ[X]) ((X : ℚ[X]) • 1) 1) α)
  rw [show (X : ℚ[X]) • (1 : Fin 5 → ℚ[X] × ℚ[X]) + 1 = (X + 1 : ℚ[X]) • 1 by rw [add_smul, one_smul]] at h
  simp only [Ser.mul_apply, ex, sized, mono_smul, mono_one, Pi.one_apply, one_mul, mul_one, coeff_smul, coeff_X_add_one_pow, finset_sum_coeff,
    smul_mul_smul_comm, coeff_X_pow, smul_eq_mul] at h
  rw [h, sum_filter]
  exact sum_congr rfl fun β _ => by simp only [eq_comm (a := j), mul_ite, mul_one, mul_zero]
theorem sized_mul (m m' : ℕ → R) (u : Fin 5 → R × R) :
    sized m u * sized m' u = sized (fun n => ∑ j ∈ range (n + 1), n.choose j * (m j * m' (n - j))) u := by
  funext α
  have maps : ∀ β ∈ Iic α, size β ∈ range (size α + 1) := fun β h => mem_range.2 (Nat.lt_succ_of_le (size_mono (mem_Iic.1 h)))
  have e (j) (x : R) : (fact α : ℚ)⁻¹ • (((size α).choose j : R) * x) = ((fact α : ℚ)⁻¹ * (size α).choose j) • x := by
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  have one (β) (h : β ≤ α) : sized m u β * sized m' u (α - β) =
      ((fact β : ℚ)⁻¹ * (fact (α - β) : ℚ)⁻¹) • (m (size β) * m' (size α - size β) * mono u α) := by
    have s := size_split h
    have a : mono u α = mono u β * mono u (α - β) := by rw [← mono_add, add_tsub_cancel_of_le h]
    rw [sized, sized, smul_mul_smul_comm, show size α - size β = size (α - β) by omega, a, mul_mul_mul_comm]
  rw [Ser.mul_apply, sum_congr rfl fun β h => one β (mem_Iic.1 h), ← sum_fiberwise_of_maps_to maps, sized, sum_mul, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc (_ : R) (m j * _), e, ← vandermonde, sum_smul, sum_filter, sum_filter]
  refine sum_congr rfl fun β _ => ?_
  split_ifs with h
  · rw [h]
  · rfl
/-- Cumulants `κ` and moments `m` in one variable give an exponential in each linear form. -/
theorem isExp_sized {κ m : ℕ → R} (h0 : m 0 = 1) (h : ∀ n ≤ 20, n * m n = ∑ j ∈ range (n + 1), n.choose j * (j * κ j * m (n - j)))
    (u : Fin 5 → R × R) : IsExp (sized κ u) (sized m u) := isExp_iff.2 ⟨by simp [sized, fact, mono, size_zero, h0], fun α a => by
  have t (f : ℕ → R) : (sized f u).θ = sized (fun n => n * f n) u := funext fun β => by rw [θ, sized, sized, mul_smul_comm, mul_assoc]
  rw [t, t, sized_mul, sized, sized, h _ a]⟩

/-- `exp (s Σ t_i t̄_i)`. -/
def gauss (s : R) : Ser R := across fun _ a => if a.1 = a.2 then (a.1.factorial : ℚ)⁻¹ • s ^ a.1 else 0
theorem gauss_apply (s : R) (β : Deg) : gauss s β = if Level β then ∏ i, ((β i).1.factorial : ℚ)⁻¹ • s ^ (β i).1 else 0 := by
  rw [gauss, across, prod_ite_zero]; simp only [Level, mem_univ, true_imp_iff]; congr
theorem isExp_gauss (s : R) : IsExp (fun β => if Level β ∧ size β = 2 then s else 0) (gauss s) := by
  let one (i : Fin 5) (f : ℕ × ℕ → R) : Ser R := across fun j a => if j = i then f a else if a = 0 then 1 else 0
  have at_ (i f α) : one i f α = if ∀ j ≠ i, α j = 0 then f (α i) else 0 := by
    simp only [one, across]
    rw [← mul_prod_erase _ _ (mem_univ i), if_pos rfl, prod_congr rfl fun j hj => if_neg (ne_of_mem_erase hj), prod_ite_zero]
    simp
  have mul (i f g) : one i f * one i g = one i fun a => ∑ b ∈ Iic a, f b * g (a - b) := by
    simp only [one]
    rw [across_mul]
    refine congrArg across (funext fun j => funext fun a => ?_)
    split_ifs with h h'
    · rfl
    · simp [h', show Iic (0 : ℕ × ℕ) = {0} from Iic_bot]
    · exact sum_eq_zero fun b hb => by
        by_cases e : b = 0
        · simp [e, h']
        · simp [e]
  have th (i f) : (one i f).θ = one i fun a => (a.1 + a.2 : ℕ) * f a := funext fun α => by
    rw [θ, at_, at_]
    split_ifs with h
    · rw [size, sum_eq_single i (fun j _ e => by simp [h j e]) (by simp)]
    · exact mul_zero _
  have each (i) : IsExp (one i fun a => if a = (1, 1) then s else 0) (one i fun a => if a.1 = a.2 then (a.1.factorial : ℚ)⁻¹ • s ^ a.1 else 0) :=
    isExp_iff.2 ⟨by simp [at_], fun α _ => by
      rw [th, th, mul]
      refine congrFun (congrArg (one i) (funext fun ⟨x, y⟩ => ?_)) α
      simp only [mul_ite _ (((_ : ℕ × ℕ).1 + _ : ℕ) : R), mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_Iic, Prod.mk_le_mk, Prod.fst_sub, Prod.snd_sub]
      by_cases e : x = y
      · subst e
        cases x with
        | zero => simp
        | succ x =>
          simp only [if_true, le_add_iff_nonneg_left, zero_le, and_self, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
          have c (n : ℕ) (q : ℚ) (y : R) : (n : R) * (q • y) = (n * q : ℚ) • y := by rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
          rw [mul_assoc, mul_smul_comm _ s, c, c, mul_comm s]
          congr 1
          push_cast; field_simp; ring
      · rw [if_neg e]; split_ifs with a b
        · omega
        · simp
        · simp⟩
  refine (congrArg₂ IsExp ?_ ?_).mpr (IsExp.prod univ fun i _ => each i)
  · funext β
    simp only [Ser.sum_apply, at_]
    split_ifs with h
    · obtain ⟨l, e⟩ := h
      have s2 : ∑ i, (β i).1 = 1 := by
        have : size β = 2 * ∑ i, (β i).1 := by rw [size, mul_sum]; exact sum_congr rfl fun i _ => by rw [← l i]; ring
        omega
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (s2.trans_ne one_ne_zero)
      have rest := add_sum_erase _ (fun i => (β i).1) (mem_univ i)
      have z (j) (e : j ≠ i) : β j = 0 := by
        have := single_le_sum (f := fun i => (β i).1) (fun _ _ => zero_le) (mem_erase.2 ⟨e, mem_univ j⟩)
        have := l j
        exact Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega)
      have o : β i = (1, 1) := by have := l i; exact Prod.ext (by omega) (by omega)
      rw [sum_eq_single i (fun j _ e => if_neg fun c => by rw [c i e.symm] at o; exact absurd (congrArg Prod.fst o) zero_ne_one) (by simp), if_pos z, if_pos o]
    · refine (sum_eq_zero fun i _ => ?_).symm
      split_ifs with a b
      · refine (h ⟨fun j => ?_, ?_⟩).elim
        · by_cases e : j = i
          · simp [e, b]
          · simp [a j e]
        · rw [size, sum_eq_single i (fun j _ e => by simp [a j e]) (by simp), b]; rfl
      · rfl
      · rfl
  · have step (t : Finset (Fin 5)) (f : ℕ × ℕ → R) : ∏ i ∈ t, one i f = across fun j a => if j ∈ t then f a else if a = 0 then 1 else 0 := by
      induction t using Finset.cons_induction with
      | empty =>
        funext α
        simp only [prod_empty, Ser.one_apply, across, notMem_empty, if_false, prod_ite_zero, prod_const_one, mem_univ, true_imp_iff, funext_iff, Pi.zero_apply]
      | cons i t hi ih =>
        rw [prod_cons, ih]
        simp only [one]
        rw [across_mul]
        refine congrArg across (funext fun j => funext fun a => ?_)
        by_cases e : j = i
        · subst e
          simp only [if_true, hi, if_false, mem_cons, true_or, mul_ite, mul_one, mul_zero]
          rw [sum_eq_single_of_mem a (mem_Iic.2 le_rfl) fun b hb ne => if_neg fun c => ne (le_antisymm (mem_Iic.1 hb) (tsub_eq_zero_iff_le.1 c))]
          simp
        · simp only [e, if_false, mem_cons, false_or, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_Iic, zero_le, if_true, tsub_zero]
    rw [step]; simp only [gauss, mem_univ, if_true]; congr

end JointTest.Share
