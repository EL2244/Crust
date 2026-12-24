import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The ring α[X]/(X^n + 1), by coefficients

An element is the vector of its n coefficients. The product is the negacyclic convolution, so that
X^n = -1.
-/

namespace Digest

open Finset

/-- An element of α[X]/(X^n + 1): coefficient u is the value at u. -/
def Poly (n : ℕ) (α : Type) : Type := Fin n → α

namespace Poly

variable {n : ℕ} {α β : Type}

instance [AddCommGroup α] : AddCommGroup (Poly n α) := inferInstanceAs (AddCommGroup (Fin n → α))
instance [Fintype α] : Fintype (Poly n α) := inferInstanceAs (Fintype (Fin n → α))
instance [DecidableEq α] : DecidableEq (Poly n α) := inferInstanceAs (DecidableEq (Fin n → α))
instance : CoeFun (Poly n α) (fun _ => Fin n → α) := ⟨id⟩

/-- The element with the given coefficients. -/
def of (f : Fin n → α) : Poly n α := f
@[simp] theorem of_apply (f : Fin n → α) (u : Fin n) : of f u = f u := rfl

@[ext] theorem ext {f g : Poly n α} (h : ∀ u, f u = g u) : f = g := funext h

variable [NeZero n] [CommRing α] [CommRing β]

/-- The sign with which coefficient v of one factor enters coefficient u of a product. -/
def sign (u v : Fin n) : α := if v ≤ u then 1 else -1

/-- The negacyclic product. The difference u - v is taken modulo n. -/
instance : Mul (Poly n α) := ⟨fun f g u => ∑ v, sign u v * (f (u - v) * g v)⟩
instance : One (Poly n α) := ⟨fun u => if u = 0 then 1 else 0⟩

omit [NeZero n] in
theorem mul_apply (f g : Poly n α) (u : Fin n) :
    (f * g) u = ∑ v, sign u v * (f (u - v) * g v) := rfl
theorem one_apply (u : Fin n) : (1 : Poly n α) u = if u = 0 then 1 else 0 := rfl
omit [NeZero n] in
@[simp] theorem add_apply (f g : Poly n α) (u : Fin n) : (f + g) u = f u + g u := rfl
omit [NeZero n] in
@[simp] theorem sub_apply (f g : Poly n α) (u : Fin n) : (f - g) u = f u - g u := rfl
omit [NeZero n] in
@[simp] theorem neg_apply (f : Poly n α) (u : Fin n) : (-f) u = -f u := rfl
omit [NeZero n] in
@[simp] theorem zero_apply (u : Fin n) : (0 : Poly n α) u = 0 := rfl
omit [NeZero n] in
theorem sum_apply {ι : Type} (s : Finset ι) (f : ι → Poly n α) (u : Fin n) :
    (∑ i ∈ s, f i) u = ∑ i ∈ s, f i u := Finset.sum_apply u s f

omit [NeZero n] in
theorem sub_val (u v : Fin n) :
    (u - v).val = if v ≤ u then u.val - v.val else n + u.val - v.val := by
  have hu := u.isLt; have hv := v.isLt
  rw [Fin.sub_def]; simp only [Fin.le_def]
  split_ifs with h
  · rw [show n - v.val + u.val = u.val - v.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

omit [NeZero n] in
private theorem sign_swap (u v : Fin n) : (sign u (u - v) : α) = sign u v := by
  have hu := u.isLt; have hv := v.isLt
  have := sub_val u v
  unfold sign; simp only [Fin.le_def] at *
  split_ifs at * <;> first | rfl | omega

omit [NeZero n] in
private theorem sign_cocycle (u v c : Fin n) :
    (sign u c : α) * sign (u - c) (v - c) = sign u v * sign v c := by
  have hu := u.isLt; have hv := v.isLt; have hc := c.isLt
  have h1 := sub_val u c; have h2 := sub_val v c
  unfold sign; simp only [Fin.le_def] at *
  split_ifs at * <;> first | (exfalso; omega) | simp

protected theorem mul_comm (f g : Poly n α) : f * g = g * f := by
  ext u
  rw [mul_apply, mul_apply, ← Equiv.sum_comp (Equiv.subLeft u)]
  refine sum_congr rfl fun v _ => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel, sign_swap]; ring

protected theorem mul_assoc (f g h : Poly n α) : f * g * h = f * (g * h) := by
  ext u
  simp only [mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm (f := fun v c => sign u v * (f (u - v) * (sign v c * (g (v - c) * h c))))]
  refine sum_congr rfl fun c _ => ?_
  rw [← Equiv.sum_comp (Equiv.subRight c)]
  refine sum_congr rfl fun v _ => ?_
  have := sign_cocycle (α := α) u v c
  simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right]
  linear_combination (f (u - v) * g (v - c) * h c) * this

protected theorem mul_one (f : Poly n α) : f * 1 = f := by
  ext u
  simp [mul_apply, one_apply, sign]

instance : CommRing (Poly n α) where
  mul_comm := Poly.mul_comm
  mul_assoc := Poly.mul_assoc
  mul_one := Poly.mul_one
  one_mul f := by rw [Poly.mul_comm, Poly.mul_one]
  zero_mul f := by ext u; simp [mul_apply]
  mul_zero f := by ext u; simp [mul_apply]
  left_distrib f g h := by ext u; simp [mul_apply, mul_add, sum_add_distrib]
  right_distrib f g h := by ext u; simp [mul_apply, mul_add, add_mul, sum_add_distrib]

/-- A map of coefficient rings, applied to each coefficient. -/
def map (φ : α →+* β) : Poly n α →+* Poly n β where
  toFun f := of fun u => φ (f u)
  map_one' := by ext u; simp only [of_apply, one_apply]; split_ifs <;> simp
  map_mul' f g := by
    ext u; simp only [of_apply, mul_apply, map_sum, map_mul, sign]; simp [apply_ite φ]
  map_zero' := by ext u; simp
  map_add' f g := by ext u; simp

@[simp] theorem map_apply (φ : α →+* β) (f : Poly n α) (u : Fin n) : map φ f u = φ (f u) := rfl

theorem natCast_mul_apply (m : ℕ) (f : Poly n α) (u : Fin n) : ((m : Poly n α) * f) u = m * f u := by
  induction m with
  | zero => simp
  | succ m ih => simp [add_mul, ih]

/-- A coefficient of a product is at most the sum of the sizes of the first factor's coefficients,
times a bound on the second's. -/
theorem abs_mul_le (f g : Poly n ℤ) (b : ℤ) (hg : ∀ v, |g v| ≤ b) (u : Fin n) :
    |(f * g) u| ≤ (∑ v, |f v|) * b := by
  rw [mul_apply, ← Equiv.sum_comp (Equiv.subLeft u) (fun v => |f v|), sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  have : |(sign u v : ℤ)| = 1 := by unfold sign; split_ifs <;> simp
  rw [abs_mul, this, one_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg v) (abs_nonneg _)

end Poly
end Digest
