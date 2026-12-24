import Aggregate.Flat.Statement.DigestRing
/-! # Extensions of a prime field, by coordinates -/
noncomputable section
namespace Refine.Flat
open Finset
open Aggregate.Flat (Ext eqR)

variable {R : Type} [CommRing R] {A : Ext R} {m k : ℕ}

theorem of_congr {v w : ℕ → ℕ} (h : ∀ t < A.d, (v t : R) = w t) : A.of v = A.of w :=
  sum_congr rfl fun t ht => by rw [h t (mem_range.1 ht)]
theorem of_add {u v w : ℕ → ℕ} (h : ∀ t < A.d, (u t : R) = v t + w t) : A.of u = A.of v + A.of w := by
  rw [Ext.of, Ext.of, Ext.of, ← sum_add_distrib]
  exact sum_congr rfl fun t ht => by rw [h t (mem_range.1 ht), add_mul]
theorem of_sub {u v w : ℕ → ℕ} (h : ∀ t < A.d, (u t : R) = v t - w t) : A.of u = A.of v - A.of w := by
  rw [Ext.of, Ext.of, Ext.of, ← sum_sub_distrib]
  exact sum_congr rfl fun t ht => by rw [h t (mem_range.1 ht), sub_mul]
theorem of_scale {u v : ℕ → ℕ} {c : R} (h : ∀ t < A.d, (u t : R) = v t * c) : A.of u = A.of v * c := by
  rw [Ext.of, Ext.of, sum_mul]
  exact sum_congr rfl fun t ht => by rw [h t (mem_range.1 ht)]; ring
theorem of_single {u : ℕ → ℕ} {j c : ℕ} (hj : j < A.d) (h : ∀ t < A.d, u t = if t = j then c else 0) :
    A.of u = c * A.x ^ j := by
  rw [Ext.of, sum_eq_single_of_mem j (mem_range.2 hj), h j hj, if_pos rfl]
  intro t ht hne
  rw [h t (mem_range.1 ht), if_neg hne, Nat.cast_zero, zero_mul]

/-- The coordinates of b times the power u of the generator, whose power d is ν. -/
def shifted (d ν u : ℕ) (b : ℕ → ℕ) (t : ℕ) : ℕ := if u ≤ t then b (t - u) else ν * b (t + d - u)

theorem of_shifted {ν u : ℕ} (hx : A.x ^ A.d = ν) (hu : u ≤ A.d) (b : ℕ → ℕ) :
    A.of (shifted A.d ν u b) = A.of b * A.x ^ u := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hu
  have e1 : A.of (shifted A.d ν u b) = ∑ t ∈ range u, (ν * b (c + t) : R) * A.x ^ t + ∑ i ∈ range c, (b i : R) * A.x ^ (u + i) := by
    rw [Ext.of]
    conv_lhs => rw [hc, sum_range_add]
    congr 1
    · refine sum_congr rfl fun t ht => ?_
      rw [shifted, if_neg (by simpa using ht), show t + (u + c) - u = c + t by omega, Nat.cast_mul]
    · refine sum_congr rfl fun i _ => ?_
      rw [shifted, if_pos (by omega), Nat.add_sub_cancel_left]
  have e2 : A.of b = ∑ i ∈ range c, (b i : R) * A.x ^ i + ∑ t ∈ range u, (b (c + t) : R) * A.x ^ (c + t) := by
    rw [Ext.of]
    conv_lhs => rw [hc, add_comm u c, sum_range_add]
  rw [e1, e2, add_mul, sum_mul, sum_mul, add_comm]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · refine sum_congr rfl fun t _ => ?_
    rw [← hx, hc]; ring
theorem of_mul {ν : ℕ} (hx : A.x ^ A.d = ν) {c a b : ℕ → ℕ}
    (h : ∀ t < A.d, (c t : R) = (∑ u ∈ range A.d, a u * shifted A.d ν u b t : ℕ)) : A.of c = A.of a * A.of b := by
  rw [of_congr h]
  have : A.of a * A.of b = ∑ u ∈ range A.d, (a u : R) * A.of (shifted A.d ν u b) := by
    rw [Ext.of, sum_mul]
    exact sum_congr rfl fun u hu => by rw [of_shifted hx (mem_range.1 hu).le]; ring
  rw [this]
  simp only [Ext.of, Nat.cast_sum, Nat.cast_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun t _ => by ring

variable [Algebra (ZMod m) R]
theorem cast_mod (n : ℕ) : ((n % m : ℕ) : R) = n := by
  rw [← map_natCast (algebraMap (ZMod m) R), ZMod.natCast_mod, map_natCast]
theorem cast_self : (m : R) = 0 := by
  rw [← map_natCast (algebraMap (ZMod m) R), ZMod.natCast_self, map_zero]
theorem of_inj (hA : A.Ok m k) {v w : ℕ → ℕ} (hv : ∀ t < A.d, v t < m) (hw : ∀ t < A.d, w t < m) (h : A.of v = A.of w) :
    ∀ t < A.d, v t = w t := fun t ht => by
  have := hA.2.2.2.1 (fun t => (v t : ZMod m) - w t) (by
    simp only [map_sub, map_natCast, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.2 h) t ht
  have e := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (sub_eq_zero.1 this)
  rwa [Nat.mod_eq_of_lt (hv t ht), Nat.mod_eq_of_lt (hw t ht)] at e
theorem coord_of (hA : A.Ok m k) {v : ℕ → ℕ} (hv : ∀ t < A.d, v t < m) {t : ℕ} (ht : t < A.d) :
    A.coord (A.of v) t = v t := of_inj hA (fun t _ => hA.2.1 _ t) hv (hA.2.2.1 _) t ht

/-! ## Tables of eq -/

omit [Algebra (ZMod m) R]
theorem eqR_zero (p : ℕ → R) (j : ℕ) : eqR 0 p j = 1 := rfl
theorem eqR_low {n j : ℕ} (p : ℕ → R) (h : j < 2 ^ n) : eqR (n + 1) p j = eqR n p j * (1 - p n) := by
  rw [eqR, prod_range_succ, Nat.testBit_lt_two_pow h]; rfl
theorem eqR_high {n j : ℕ} (p : ℕ → R) (h : j < 2 ^ n) : eqR (n + 1) p (2 ^ n + j) = eqR n p j * p n := by
  rw [eqR, prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]
  congr 1
  exact prod_congr rfl fun b hb => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 hb)]
theorem eqR_congr {n : ℕ} {p q : ℕ → R} (h : ∀ b < n, p b = q b) (j : ℕ) : eqR n p j = eqR n q j :=
  prod_congr rfl fun b hb => by rw [h b (mem_range.1 hb)]

end Refine.Flat
