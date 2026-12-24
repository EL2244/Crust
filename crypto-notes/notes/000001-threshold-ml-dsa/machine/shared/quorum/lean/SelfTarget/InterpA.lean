import Model.Base
import Model.Skel.Base
/-! Sizes, products and factorials. -/
namespace Threshold.Target.Ip
open MM
variable {ι : Type} {a b c e : Rat}

/-- a is at most b in size. -/
def Bd (a b : Rat) : Prop := -b ≤ a ∧ a ≤ b
theorem Bd.nn (h : Bd a b) : 0 ≤ b := by have := h.1; have := h.2; grind
theorem Bd.mono (h : Bd a b) (l : b ≤ c) : Bd a c := ⟨by have := h.1; grind, by have := h.2; grind⟩
theorem Bd.add (h : Bd a b) (h' : Bd c e) : Bd (a + c) (b + e) :=
  ⟨by have := h.1; have := h'.1; grind, by have := h.2; have := h'.2; grind⟩
theorem Bd.mul (h : Bd a b) (h' : Bd c e) : Bd (a * c) (b * e) := by
  have p1 : 0 ≤ b - a := by have := h.2; grind
  have p2 : 0 ≤ b + a := by have := h.1; grind
  have p3 : 0 ≤ e - c := by have := h'.2; grind
  have p4 : 0 ≤ e + c := by have := h'.1; grind
  have q1 := Rat.mul_nonneg p1 p4
  have q2 := Rat.mul_nonneg p2 p3
  have q3 := Rat.mul_nonneg p1 p3
  have q4 := Rat.mul_nonneg p2 p4
  exact ⟨by grind, by grind⟩
theorem Bd.self (h : 0 ≤ a) : Bd a a := ⟨by grind, Rat.le_refl⟩
theorem Bd.neg (h : Bd a b) : Bd (-a) b := ⟨by have := h.2; grind, by have := h.1; grind⟩
theorem Bd.lprod {l : List ι} {f g : ι → Rat} (h : ∀ j ∈ l, Bd (f j) (g j)) : Bd (lprod l f) (lprod l g) := by
  induction l with
  | nil => exact Bd.self (a := 1) (by decide)
  | cons x l ih => exact (h x List.mem_cons_self).mul (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
theorem Bd.lsum {l : List ι} {f g : ι → Rat} (h : ∀ j ∈ l, Bd (f j) (g j)) : Bd (lsum l f) (lsum l g) := by
  induction l with
  | nil => exact Bd.self (a := 0) Rat.le_refl
  | cons x l ih => exact (h x List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
theorem prod_nn {l : List ι} {f : ι → Rat} (h : ∀ j ∈ l, 0 ≤ f j) : 0 ≤ lprod l f :=
  (Bd.lprod fun j hj => Bd.self (h j hj)).nn
theorem prod_succ (n : Nat) (f : Nat → Rat) : lprod (List.range (n + 1)) f = lprod (List.range n) f * f n := by
  rw [List.range_succ, lprod_append, lprod_cons, lprod_nil]; grind
theorem prod_succ' (n : Nat) (f : Nat → Rat) : lprod (List.range (n + 1)) f = f 0 * lprod (List.range n) fun k => f (k + 1) := by
  rw [List.range_succ_eq_map, lprod_cons, lprod_map]
theorem cancel (h : 0 < a) : a * a⁻¹ = 1 := Rat.mul_inv_cancel a fun e => by rw [e] at h; exact absurd h (by decide)
theorem inv_pos (h : 0 < a) : 0 < a⁻¹ := Rat.inv_pos.2 h
theorem inv_anti (h : 0 < a) (l : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := by grind
  have c1 := cancel h
  have c2 := cancel hb
  have q := Rat.mul_nonneg (show 0 ≤ b - a by grind) (Rat.le_of_lt (Rat.mul_pos (inv_pos h) (inv_pos hb)))
  have e : (b - a) * (a⁻¹ * b⁻¹) = (b * b⁻¹) * a⁻¹ - (a * a⁻¹) * b⁻¹ := by grind
  rw [e, c1, c2] at q
  grind
/-- From a * c ≤ b * c. -/
theorem le_of_mul (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  have q := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (inv_pos hc))
  rwa [Rat.mul_assoc, Rat.mul_assoc, cancel hc, Rat.mul_one, Rat.mul_one] at q
theorem cast_nn (n : Nat) : (0 : Rat) ≤ n := Rat.natCast_nonneg
theorem cast_succ (n : Nat) : ((n + 1 : Nat) : Rat) = n + 1 := by rw [Rat.natCast_add]; rfl

theorem sum_inv_sq (d : Nat) :
    lsum (List.range (d + 2)) (fun j : Nat => ((j : Rat) * j)⁻¹) ≤ 5 / 3 - ((d : Rat) + 3 / 2)⁻¹ := by
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    have d0 := cast_nn d
    have p1 : (0 : Rat) < d + 3 / 2 := by grind
    have p2 : (0 : Rat) < d + 1 + 3 / 2 := by grind
    have c1 := cancel p1
    have c2 := cancel p2
    have q := inv_anti (Rat.mul_pos p1 p2) (show ((d : Rat) + 3 / 2) * (d + 1 + 3 / 2) ≤ (d + 1 + 1) * (d + 1 + 1) by grind)
    have e : (((d : Rat) + 3 / 2) * (d + 1 + 3 / 2))⁻¹ = ((d : Rat) + 3 / 2)⁻¹ - ((d : Rat) + 1 + 3 / 2)⁻¹ := by
      refine Rat.inv_eq_of_mul_eq_one ?_
      generalize ((d : Rat) + 3 / 2)⁻¹ = u at *
      generalize ((d : Rat) + 1 + 3 / 2)⁻¹ = v at *
      grind
    rw [lsum_range_succ, cast_succ, cast_succ]
    rw [e] at q
    grind
theorem sum_inv_sq' (d : Nat) : lsum (List.range (d + 1)) (fun j : Nat => ((j : Rat) * j)⁻¹) ≤ 5 / 3 := by
  cases d with
  | zero => decide +kernel
  | succ d =>
    have := sum_inv_sq d
    have := inv_pos (show (0 : Rat) < d + 3 / 2 by have := cast_nn d; grind)
    grind
def F : Nat → Rat
  | 0 => 1
  | n + 1 => ((n : Rat) + 1) * F n
theorem F_pos (n : Nat) : 0 < F n := by
  induction n with
  | zero => exact (by decide : (0 : Rat) < 1)
  | succ n ih => exact Rat.mul_pos (by have := cast_nn n; grind) ih
/-- j^2 / (i^2 - j^2). -/
def ratio (i j : Rat) : Rat := j * j * ((i - j) * (i + j))⁻¹
theorem lower (k r : Nat) : lprod (List.range k) (fun j => ratio ((k : Rat) + r + 1) ((j : Rat) + 1)) * (F (k + r) * F (2 * k + r + 1)) =
    F k * F k * F r * F (k + r + 1) := by
  induction k generalizing r with
  | zero => simp only [List.range_zero, lprod_nil, Nat.zero_add, Nat.mul_zero, F]; grind
  | succ k ih =>
    have i := ih (r + 1)
    have k0 := cast_nn k
    have r0 := cast_nn r
    have c := cancel (Rat.mul_pos (show (0 : Rat) < r + 1 by grind) (show (0 : Rat) < 2 * k + r + 3 by grind))
    have e1 : ((k + 1 : Nat) : Rat) + r + 1 = k + (r + 1 : Nat) + 1 := by rw [cast_succ, cast_succ]; grind
    have e2 : ratio (k + (r + 1 : Nat) + 1) (k + 1) = (k + 1) * (k + 1) * (((r : Rat) + 1) * (2 * k + r + 3))⁻¹ := by
      unfold ratio
      rw [cast_succ]
      congr 2
      grind
    have e3 : F (2 * (k + 1) + r + 1) = (2 * k + r + 3) * F (2 * k + (r + 1) + 1) := by
      rw [show 2 * (k + 1) + r + 1 = 2 * k + (r + 1) + 1 + 1 by omega, F]
      congr 1
      simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]
      grind
    rw [prod_succ, e1, e2, e3, show k + 1 + r = k + (r + 1) by omega, show F (k + 1) = (k + 1) * F k from rfl]
    rw [show F (r + 1) = (r + 1) * F r from rfl] at i
    generalize (((r : Rat) + 1) * (2 * k + r + 3))⁻¹ = u at *
    grind
end Threshold.Target.Ip
