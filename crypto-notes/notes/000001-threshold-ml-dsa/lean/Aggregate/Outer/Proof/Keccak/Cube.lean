import Aggregate.Outer.Proof.Keccak.Model
import Aggregate.Outer.Proof.Keccak.Rounds

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Keccak

variable {E : Type} [Field E] [Fintype E] [CharP E 2] {ly : Layout}

section Degrees
omit [Fintype E] [CharP E 2]

theorem degIn_pl (k y : ℕ) : DegIn 1 k fun p : ℕ → E => pl p y := degIn_eqv 6 3 y

theorem degIn_pl_out {k : ℕ} (y : ℕ) (h : k < 6 ∨ 9 ≤ k) : DegIn 0 k fun p : ℕ → E => pl p y :=
  degIn_eqv_out (s := 6) (len := 3) y h

theorem degIn_eqT (k t : ℕ) : DegIn 1 k fun p : ℕ → E => eqT ly p t := degIn_eqv 9 ly.fv t

theorem degIn_eqT_out {k : ℕ} (t : ℕ) (h : k < 9) : DegIn 0 k fun p : ℕ → E => eqT ly p t :=
  degIn_eqv_out (s := 9) (len := ly.fv) t (Or.inl h)

theorem degIn_ext_aux (F : ℕ → ℕ → Fin 64 → E) {k a b c : ℕ}
    (ha : ∀ t, DegIn a k fun p : ℕ → E => eqT ly p t)
    (hb : ∀ z : ℕ, DegIn b k fun p : ℕ → E => eqv 6 p z)
    (hc : ∀ y, DegIn c k fun p : ℕ → E => pl p y) : DegIn (a + (b + (c + 0))) k (ext ly F) :=
  DegIn.sum _ fun t _ => (ha t).mul (DegIn.sum _ fun z _ => (hb z).mul
    (DegIn.sum _ fun y _ => (hc y).mul (degIn_const _)))

theorem degIn_extTZ_aux (F : ℕ → Fin 64 → E) {k a b : ℕ}
    (ha : ∀ t, DegIn a k fun p : ℕ → E => eqT ly p t)
    (hb : ∀ z : ℕ, DegIn b k fun p : ℕ → E => eqv 6 p z) : DegIn (a + (b + 0)) k (extTZ ly F) :=
  DegIn.sum _ fun t _ => (ha t).mul (DegIn.sum _ fun z _ => (hb z).mul (degIn_const _))

end Degrees

theorem degIn_ext (F : ℕ → ℕ → Fin 64 → E) (k : ℕ) : DegIn 1 k (ext ly F) := by
  by_cases h6 : k < 6
  · exact degIn_ext_aux F (fun t => degIn_eqT_out t (by omega)) (degIn_eqv_low 6)
      fun y => degIn_pl_out y (Or.inl h6)
  by_cases h9 : k < 9
  · exact degIn_ext_aux F (fun t => degIn_eqT_out t h9) (fun z => degIn_eqv_low_out z (by omega))
      (degIn_pl k)
  · exact degIn_ext_aux F (degIn_eqT k) (fun z => degIn_eqv_low_out z (by omega))
      fun y => degIn_pl_out y (Or.inr (by omega))

theorem degIn_extTZ (F : ℕ → Fin 64 → E) (k : ℕ) : DegIn 1 k (extTZ ly F) := by
  by_cases h9 : k < 9
  · exact degIn_extTZ_aux F (fun t => degIn_eqT_out t h9) (degIn_eqv_low 6)
  · exact degIn_extTZ_aux F (degIn_eqT k) fun z => degIn_eqv_low_out z (by omega)

theorem pl_bitsOf (j : ℕ) {y : ℕ} (hy : y < 8) :
    pl (bitsOf j : ℕ → E) y = if j / 64 % 8 = y then 1 else 0 :=
  eqv_bitsOf (n := 3) (i := j) 6 hy

theorem eqv6_bitsOf (j : ℕ) (z : Fin 64) :
    eqv 6 (bitsOf j : ℕ → E) z = if zOf j = z then 1 else 0 := by
  rw [eqv_bitsOf_low (n := 6) z.2]
  simp [zOf, Fin.ext_iff]

theorem div_lt_of_cube {j : ℕ} (hj : j < 2 ^ (9 + ly.fv)) : j / 512 < 2 ^ ly.fv := by
  rw [pow_add] at hj
  exact Nat.div_lt_of_lt_mul hj

theorem eqT_bitsOf {j t : ℕ} (hj : j < 2 ^ (9 + ly.fv)) (ht : t < 2 ^ ly.fv) :
    eqT ly (bitsOf j : ℕ → E) t = if j / 512 = t then 1 else 0 := by
  have := eqv_bitsOf (E := E) (n := ly.fv) (i := j) 9 ht
  rwa [show (2 : ℕ) ^ 9 = 512 from rfl, Nat.mod_eq_of_lt (div_lt_of_cube hj)] at this

theorem extTZ_bitsOf (F : ℕ → Fin 64 → E) {j : ℕ} (hj : j < 2 ^ (9 + ly.fv)) :
    extTZ ly F (bitsOf j) = F (j / 512) (zOf j) := by
  unfold extTZ
  rw [Finset.sum_congr rfl fun t ht => by rw [eqT_bitsOf hj (mem_range.1 ht)]]
  simp [eqv6_bitsOf, div_lt_of_cube hj]

theorem ext_bitsOf (F : ℕ → ℕ → Fin 64 → E) {j : ℕ} (hj : j < 2 ^ (9 + ly.fv)) :
    ext ly F (bitsOf j) = F (j / 512) (j / 64 % 8) (zOf j) := by
  have h := extTZ_bitsOf (ly := ly)
    (fun t z => ∑ y ∈ range 8, pl (bitsOf j : ℕ → E) y * F t y z) hj
  refine h.trans ?_
  rw [Finset.sum_congr rfl fun y hy => by rw [pl_bitsOf j (mem_range.1 hy)]]
  have : j / 64 % 8 < 8 := Nat.mod_lt _ (by norm_num)
  simp [this]

theorem sum_cube {M : Type} [AddCommMonoid M] (F : ℕ → ℕ → Fin 64 → M) :
    ∑ j ∈ range (2 ^ (9 + ly.fv)), F (j / 512) (j / 64 % 8) (zOf j) =
      ∑ t ∈ range (2 ^ ly.fv), ∑ z : Fin 64, ∑ y ∈ range 8, F t y z := by
  rw [sum_range_two_pow_add, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show 9 = 6 + 3 from rfl, sum_range_two_pow_add, show (2 : ℕ) ^ 6 = 64 from rfl,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y hy => ?_
  have hy' : y < 8 := mem_range.1 hy
  have hz := z.2
  have e : (2 : ℕ) ^ (6 + 3) = 512 := rfl
  rw [e]
  congr 1
  · omega
  · omega
  · apply Fin.ext
    simp only [zOf]
    omega

section Adjoint
omit [CharP E 2]

def piEquiv : Fin 5 × Fin 5 ≃ Fin 5 × Fin 5 where
  toFun p := (p.1 + 3 * p.2, p.1)
  invFun q := (q.2, 2 * q.1 + 3 * q.2)
  left_inv := by rintro ⟨a, b⟩; revert a b; decide
  right_inv := by rintro ⟨a, b⟩; revert a b; decide

theorem shifted_theta (f : Form E) (A : State E) (x y : Fin 5) (d : Fin 64) :
    shifted f (theta A x y) d = shifted f (A x y) d + ∑ y', shifted f (A (x - 1) y') d +
      ∑ y', shifted f (A (x + 1) y') (d + 1) := by
  unfold shifted theta
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 64))]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [add_assoc, add_comm 1 d]

end Adjoint

theorem adjoint (f : Form E) (A : State E) :
    ∑ z : Fin 64, eqv 6 f.r z * ∑ x : Fin 5, ∑ y : Fin 5, f.η ^ (x.1 + 1) * pl f.r y * lin3 A x y z =
      ∑ x, ∑ y, Wt f (A x y) x y := by
  have h1 : ∀ z : Fin 64, ∑ x : Fin 5, ∑ y : Fin 5, f.η ^ (x.1 + 1) * pl f.r y * lin3 A x y z =
      ∑ x : Fin 5, ∑ y : Fin 5, gamPi f x y * theta A x y (z - RHO x y) := by
    intro z
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv piEquiv _ _ ?_
    rintro ⟨x, y⟩
    have : ∀ x y : Fin 5, 2 * (x + 3 * y) + 3 * x = y := by decide
    simp only [piEquiv, Equiv.coe_fn_mk, gamPi, this]
    rfl
  have h2 : ∑ z : Fin 64, eqv 6 f.r z *
      ∑ x : Fin 5, ∑ y : Fin 5, gamPi f x y * theta A x y (z - RHO x y) =
      ∑ x : Fin 5, ∑ y : Fin 5, gamPi f x y * shifted f (theta A x y) (RHO x y) := by
    simp only [Finset.mul_sum, shifted]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (RHO x y))]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    ring
  simp only [h1]
  rw [h2]
  simp only [shifted_theta, Wt, Ga, Gb, mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
  congr 2
  · rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 5))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    exact Finset.sum_comm
  · rw [← Equiv.sum_comp (Equiv.addRight (4 : Fin 5))]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∀ x : Fin 5, x + 4 + 1 = x := by decide
    simp only [Equiv.coe_addRight, this]
    exact Finset.sum_comm

theorem shifted_eq_sum (f : Form E) (s : Fin 64 → E) (d : Fin 64) :
    shifted f s d = ∑ z, s z * shifted f (fun z' => if z = z' then 1 else 0) d := by
  unfold shifted
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [mul_comm]

theorem Wt_eq_sum (f : Form E) (s : Fin 64 → E) (x y : Fin 5) :
    Wt f s x y = ∑ z, s z * Wt f (fun z' => if z = z' then 1 else 0) x y := by
  have ha : ∀ x y, Ga f s x y = ∑ z, s z * Ga f (fun z' => if z = z' then 1 else 0) x y := by
    intro x y
    rw [Ga, shifted_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [Ga]; ring
  have hb : ∀ x y, Gb f s x y = ∑ z, s z * Gb f (fun z' => if z = z' then 1 else 0) x y := by
    intro x y
    rw [Gb, shifted_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [Gb]; ring
  simp only [Wt, ha, hb, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 2 <;> exact Finset.sum_comm

end Aggregate.Iop.Keccak
