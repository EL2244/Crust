import Sylvanite.Spec.Math.Ntt
import Sylvanite.Spec.Lemmas.Eqns.Spec.Ring
/-!
Coefficients of `Neg A N` under base change, negacyclic convolution and centred lifts from `ZMod q`; squared-norm
bounds; splitting into slots along `incl`.
-/
open Polynomial
namespace Sylvanite.Neg
variable {A B : Type} [CommRing A] [CommRing B] {N : ℕ}

theorem ofCoeff_apply (c : Fin N → A) : ofCoeff c = ∑ i, c i • x A N ^ (i : ℕ) := rfl

theorem smul_eq (c : A) (a : Neg A N) : c • a = AdjoinRoot.of _ c * a := by
  rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq]

@[simp] theorem map_x (f : A →+* B) : map f (x A N) = x B N := evalAt_x _ _ _

@[simp] theorem map_of (f : A →+* B) (c : A) :
    map f (AdjoinRoot.of _ c : Neg A N) = AdjoinRoot.of _ (f c) := evalAt_of _ _ _ _

theorem map_smul' (f : A →+* B) (c : A) (a : Neg A N) : map f (c • a) = f c • map f a := by
  rw [smul_eq, smul_eq, map_mul, map_of]

theorem map_ofCoeff (f : A →+* B) (c : Fin N → A) :
    map f (ofCoeff c) = ofCoeff fun i => f (c i) := by
  simp only [ofCoeff_apply, map_sum, map_smul', map_pow, map_x]

section Incl
variable {s d : ℕ} (h : N = s * d)

@[simp] theorem incl_x : incl h (x A d) = x A N ^ s := evalAt_x _ _ _

@[simp] theorem incl_of (c : A) : incl h (AdjoinRoot.of _ c : Neg A d) = AdjoinRoot.of _ c :=
  evalAt_of _ _ _ _

theorem incl_smul (c : A) (a : Neg A d) : incl h (c • a) = c • incl h a := by
  rw [smul_eq, smul_eq, map_mul, incl_of]

theorem incl_ofCoeff (c : Fin d → A) :
    incl h (ofCoeff c) = ∑ k, c k • x A N ^ (s * k) := by
  simp only [ofCoeff_apply, map_sum, incl_smul, map_pow, incl_x, pow_mul]

/-- Slot and coefficient number against position. -/
def posEquiv : Fin s × Fin d ≃ Fin N :=
  ((Equiv.prodComm _ _).trans finProdFinEquiv).trans (finCongr (by rw [h, mul_comm]))

@[simp] theorem posEquiv_apply (i : Fin s) (k : Fin d) : posEquiv h (i, k) = pos h i k := rfl

theorem sum_pos {M : Type} [AddCommMonoid M] (f : Fin N → M) :
    ∑ j, f j = ∑ i, ∑ k, f (pos h i k) := by
  rw [← (posEquiv h).sum_comp, Fintype.sum_prod_type]; rfl
end Incl

variable [NeZero N]

@[ext] theorem ext {a b : Neg A N} (h : ∀ i, coeff a i = coeff b i) : a = b :=
  coeff.injective (funext h)

theorem eq_sum (a : Neg A N) : a = ∑ i, coeff a i • x A N ^ (i : ℕ) := (ofCoeff_coeff a).symm

theorem evalAt_eq (f : A →+* B) (y : B) (hy : y ^ N = -1) (a : Neg A N) :
    evalAt f y hy a = ∑ i, f (coeff a i) * y ^ (i : ℕ) := by
  rw [← evalAt_ofCoeff f y hy, ofCoeff_coeff]

@[simp] theorem coeff_map (f : A →+* B) (a : Neg A N) (i : Fin N) :
    coeff (map f a) i = f (coeff a i) := by
  conv_lhs => rw [← ofCoeff_coeff a, map_ofCoeff, coeff_ofCoeff]

theorem coeff_natCast_mul (n : ℕ) (a : Neg A N) (i : Fin N) :
    coeff ((n : Neg A N) * a) i = n * coeff a i := by
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]

/-- The sign picked up when `X^i * X^j` is reduced. -/
def sgn (A : Type) [CommRing A] (i j : Fin N) : A := if (i : ℕ) + j < N then 1 else -1

omit [NeZero N] in
theorem sgn_sq (i j : Fin N) : sgn A i j ^ 2 = 1 := by unfold sgn; split <;> simp

omit [NeZero N] in
theorem x_pow_mul_x_pow (i j : Fin N) :
    x A N ^ (i : ℕ) * x A N ^ (j : ℕ) = sgn A i j • x A N ^ ((i + j : Fin N) : ℕ) := by
  rw [← pow_add, Fin.val_add_eq_ite, sgn]
  by_cases h : (i : ℕ) + j < N
  · simp [h, not_le.2 h]
  · rw [if_neg h, if_pos (not_lt.1 h)]
    conv_lhs => rw [← Nat.sub_add_cancel (not_lt.1 h), pow_add, x_pow]
    simp

theorem coeff_x_pow_mul (i k : Fin N) (b : Neg A N) :
    coeff (x A N ^ (i : ℕ) * b) k = sgn A i (k - i) * coeff b (k - i) := by
  conv_lhs => rw [eq_sum b]
  simp only [Finset.mul_sum, mul_smul_comm, x_pow_mul_x_pow, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, coeff_x_pow, smul_eq_mul]
  rw [Finset.sum_eq_single (k - i)]
  · simp [mul_comm]
  · intro j _ hj
    rw [if_neg fun e => hj (by rw [e]; simp)]; simp
  · simp

/-- Negacyclic convolution. -/
theorem coeff_mul (a b : Neg A N) (k : Fin N) :
    coeff (a * b) k = ∑ i, coeff a i * (sgn A i (k - i) * coeff b (k - i)) := by
  conv_lhs => rw [eq_sum a]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    coeff_x_pow_mul, smul_eq_mul]

/-! ### Lifts -/
section Lift
variable {q : ℕ}

@[simp] theorem coeff_lift (a : Neg (ZMod q) N) (i : Fin N) :
    coeff (lift a) i = (coeff a i).valMinAbs := by simp [lift]

@[simp] theorem lift_zero : lift (0 : Neg (ZMod q) N) = 0 := by ext i; simp

theorem lift_cast [NeZero q] {a : Neg ℤ N} (h : ∀ i, 2 * |coeff a i| < q) :
    lift (cast (ZMod q) a) = a := by
  ext i
  have := h i
  simp only [coeff_lift, coeff_map, eq_intCast]
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_, ?_⟩ <;> cases abs_cases (coeff a i) <;> omega

/-- A lift is determined by its class and smallness. -/
theorem lift_eq_of_cast [NeZero q] {a : Neg ℤ N} {b : Neg (ZMod q) N} (e : cast (ZMod q) a = b)
    (h : ∀ i, 2 * |coeff a i| < q) : lift b = a := e ▸ lift_cast h

end Lift

/-! ### Norms -/

theorem nsq_nonneg (a : Neg ℤ N) : 0 ≤ nsq a := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem nsqV_nonneg {ι : Type} [Fintype ι] (v : ι → Neg ℤ N) : 0 ≤ nsqV v :=
  Finset.sum_nonneg fun _ _ => nsq_nonneg _

theorem nsq_le_nsqV {ι : Type} [Fintype ι] (v : ι → Neg ℤ N) (i : ι) : nsq (v i) ≤ nsqV v :=
  Finset.single_le_sum (f := fun i => nsq (v i)) (fun _ _ => nsq_nonneg _) (Finset.mem_univ i)

@[simp] theorem nsq_zero : nsq (0 : Neg ℤ N) = 0 := by simp [nsq]

@[simp] theorem nsq_neg (a : Neg ℤ N) : nsq (-a) = nsq a := by simp [nsq]

@[simp] theorem nsq_one : nsq (1 : Neg ℤ N) = 1 := by
  have h := fun k => coeff_x_pow (A := ℤ) (0 : Fin N) k
  simp only [Fin.val_zero, pow_zero] at h
  simp [nsq, h]

/-- Cauchy-Schwarz for one coefficient of an inner product of ring vectors. -/
theorem coeff_sum_mul_sq_le {ι : Type} [Fintype ι] (a b : ι → Neg ℤ N) (k : Fin N) :
    coeff (∑ i, a i * b i) k ^ 2 ≤ nsqV a * nsqV b := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × Fin N))
    (fun z => coeff (a z.1) z.2) fun z => sgn ℤ z.2 (k - z.2) * coeff (b z.1) (k - z.2)
  simp only [Fintype.sum_prod_type, mul_pow, sgn_sq, one_mul] at h
  simp only [map_sum, Finset.sum_apply, coeff_mul]
  refine h.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    (Equiv.subLeft k).sum_comp fun j => coeff (b i) j ^ 2

theorem abs_coeff_mul_le (a b : Neg ℤ N) {M : ℤ} (hb : ∀ j, |coeff b j| ≤ M) (k : Fin N) :
    |coeff (a * b) k| ≤ (∑ i, |coeff a i|) * M := by
  rw [coeff_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have : |sgn ℤ i (k - i)| = 1 := by unfold sgn; split <;> simp
  rw [abs_mul, abs_mul, this, one_mul]
  gcongr; exact hb _

/-! ### Slots -/
section Slot
variable {s d : ℕ} [NeZero d] (h : N = s * d)

@[simp] theorem coeff_slot (a : Neg A N) (i : Fin s) (k : Fin d) :
    coeff (slot h a i) k = coeff a (pos h i k) := by simp [slot]

omit [NeZero N] in
theorem ofSlots_eq (a : Fin s → Neg A d) : ofSlots h a
    = ofCoeff fun j => coeff (a ((posEquiv h).symm j).1) ((posEquiv h).symm j).2 := by
  rw [ofCoeff_apply, sum_pos h, ofSlots]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← ofCoeff_coeff (a i), incl_ofCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← posEquiv_apply, Equiv.symm_apply_apply, mul_smul_comm, ← pow_add]; rfl

@[simp] theorem coeff_ofSlots (a : Fin s → Neg A d) (i : Fin s) (k : Fin d) :
    coeff (ofSlots h a) (pos h i k) = coeff (a i) k := by
  rw [ofSlots_eq, coeff_ofCoeff, ← posEquiv_apply, Equiv.symm_apply_apply]

@[simp] theorem slot_ofSlots (a : Fin s → Neg A d) (i : Fin s) : slot h (ofSlots h a) i = a i := by
  ext k; simp

theorem ext_slot {a b : Neg A N} (e : ∀ i, slot h a i = slot h b i) : a = b := by
  ext j
  obtain ⟨⟨i, k⟩, rfl⟩ := (posEquiv h).surjective j
  simpa using congrArg (coeff · k) (e i)

@[simp] theorem ofSlots_slot (a : Neg A N) : ofSlots h (slot h a) = a :=
  ext_slot h fun i => slot_ofSlots h _ i

theorem slot_add (a b : Neg A N) (i : Fin s) : slot h (a + b) i = slot h a i + slot h b i := by
  ext k; simp
omit [NeZero N] [NeZero d] in
theorem incl_mul_ofSlots (a : Neg A d) (c : Fin s → Neg A d) :
    incl h a * ofSlots h c = ofSlots h fun i => a * c i := by
  simp only [ofSlots, Finset.mul_sum, map_mul, mul_left_comm]

/-- The subring acts slot by slot. -/
theorem slot_incl_mul (a : Neg A d) (b : Neg A N) (i : Fin s) :
    slot h (incl h a * b) i = a * slot h b i := by
  conv_lhs => rw [← ofSlots_slot h b, incl_mul_ofSlots, slot_ofSlots]

theorem slot_incl (a : Neg A d) (i : Fin s) :
    slot h (incl h a) i = if (i : ℕ) = 0 then a else 0 := by
  have : incl h a = ofSlots h fun i => if (i : ℕ) = 0 then a else 0 := by
    have hs : 0 < s := i.pos
    rw [ofSlots, Finset.sum_eq_single ⟨0, hs⟩]
    · simp
    · intro j _ hj
      rw [if_neg fun e => hj (Fin.ext e)]; simp
    · simp
  rw [this, slot_ofSlots]

include h in
omit [NeZero d] in
theorem s_pos : 0 < s := Nat.pos_of_ne_zero fun e => NeZero.ne N (by simp [h, e])

theorem nsq_eq_sum_slot (a : Neg ℤ N) : nsq a = ∑ i, nsq (slot h a i) := by
  simp only [nsq, coeff_slot]; exact sum_pos h _

theorem nsq_incl (a : Neg ℤ d) : nsq (incl h a) = nsq a := by
  rw [nsq_eq_sum_slot h, Finset.sum_eq_single ⟨0, s_pos h⟩]
  · simp [slot_incl]
  · intro j _ hj
    rw [slot_incl, if_neg fun e => hj (Fin.ext e), nsq_zero]
  · simp

end Slot

end Sylvanite.Neg
