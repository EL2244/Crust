import Refine.MoulinUnaided.Proof.Ring.Nega
/-! # The layers of the transform

After β layers a vector stands in 2^β blocks of s places. Block b holds the element modulo X^m - pointOf psi β b, where m
is the count of rows in a block. -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Finset
variable {R : Type} [CommRing R] {psi : R}

/-- Place i of block b after β layers, for blocks of s places. -/
def fold (psi : R) (x : ℕ → R) (β s b i : ℕ) : R := ∑ t ∈ range (2 ^ β), pointOf psi β b ^ t * x (i + s * t)
/-- Place n after β layers. -/
def level (psi : R) (x : ℕ → R) (β s n : ℕ) : R := fold psi x β s (n / s) (n % s)
/-- The root at place k of the table. -/
def rootAt (psi : R) (k : ℕ) : R := psi ^ brv 14 k

theorem brv_zero (e : ℕ) : brv e 0 = 0 := by induction e <;> simp_all [brv]
theorem brv_even (β b : ℕ) : brv (β + 1) (2 * b) = brv β b := by simp [brv]
theorem brv_odd (β b : ℕ) : brv (β + 1) (2 * b + 1) = 2 ^ β + brv β b := by
  rw [brv, show (2 * b + 1) % 2 = 1 by omega, show (2 * b + 1) / 2 = b by omega, mul_one]
theorem brv_top (β c b : ℕ) (h : b < 2 ^ β) : brv (c + 1 + β) (2 ^ β + b) = 2 ^ c * (2 * brv β b + 1) := by
  induction β generalizing b with
  | zero => obtain rfl : b = 0 := by simpa using h
            simp [brv, brv_zero]
  | succ β ih =>
    rw [pow_succ] at h
    rw [← add_assoc, brv, pow_succ 2 β, show (2 ^ β * 2 + b) / 2 = 2 ^ β + b / 2 by omega, ih _ (by omega),
      show (2 ^ β * 2 + b) % 2 = b % 2 by omega, brv]
    ring
theorem brv_compl (β b b' : ℕ) (h : b + b' + 1 = 2 ^ β) : brv β b + brv β b' + 1 = 2 ^ β := by
  induction β generalizing b b' with
  | zero => simp [brv]
  | succ β ih =>
    rw [pow_succ] at h
    have := ih (b / 2) (b' / 2) (by omega)
    have e : b % 2 + b' % 2 = 1 := by omega
    rw [brv, brv, pow_succ]
    have : 2 ^ β * (b % 2) + 2 ^ β * (b' % 2) = 2 ^ β := by rw [← mul_add, e, mul_one]
    omega
theorem rootAt_eq {β b : ℕ} (hβ : β < 14) (h : b < 2 ^ β) : rootAt psi (2 ^ β + b) = psi ^ (2 ^ (13 - β) * (2 * brv β b + 1)) := by
  rw [rootAt, ← brv_top β (13 - β) b h, show 13 - β + 1 + β = 14 by omega]
theorem point_even {β b : ℕ} (hβ : β < 14) (h : b < 2 ^ β) : pointOf psi (β + 1) (2 * b) = rootAt psi (2 ^ β + b) := by
  rw [rootAt_eq hβ h, pointOf, brv_even, ← pow_mul, show 14 - (β + 1) = 13 - β by omega]
theorem rootAt_sq {β b : ℕ} (hβ : β < 14) (h : b < 2 ^ β) : rootAt psi (2 ^ β + b) ^ 2 = pointOf psi β b := by
  rw [rootAt_eq hβ h, pointOf, ← pow_mul, ← pow_mul, show 14 - β = 13 - β + 1 by omega]
  congr 1; ring
variable (root : psi ^ 2 ^ 14 = -1)
include root
theorem point_odd {β b : ℕ} (hβ : β < 14) (h : b < 2 ^ β) : pointOf psi (β + 1) (2 * b + 1) = -rootAt psi (2 ^ β + b) := by
  have e : 2 ^ 14 = 2 ^ (13 - β) * (2 * 2 ^ β) := by rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [rootAt_eq hβ h, pointOf, brv_odd, ← pow_mul, show 14 - (β + 1) = 13 - β by omega, ← neg_one_mul, ← root, ← pow_add, e]
  congr 1; ring
/-- The root at place 2 m - 1 - b is minus the inverse of that at place m + b. -/
theorem rootAt_inverse {β b : ℕ} (hβ : β < 14) (h : b < 2 ^ β) :
    rootAt psi (2 ^ β + b) * rootAt psi (2 * 2 ^ β - 1 - b) = -1 := by
  have e : 2 ^ 14 = 2 ^ (13 - β) * (2 * 2 ^ β) := by rw [← pow_succ', ← pow_add]; congr 1; omega
  have c := brv_compl β b (2 ^ β - 1 - b) (by omega)
  rw [show 2 * 2 ^ β - 1 - b = 2 ^ β + (2 ^ β - 1 - b) by omega, rootAt_eq hβ h, rootAt_eq hβ (by omega), ← pow_add, ← root, e,
    ← mul_add]
  congr 2; omega
omit root in
theorem sum_two (f : ℕ → R) (n : ℕ) : ∑ t ∈ range (n * 2), f t = ∑ u ∈ range n, (f (2 * u) + f (2 * u + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [add_mul, one_mul, sum_range_succ, sum_range_succ, ih, sum_range_succ, mul_comm n 2, add_assoc]
omit root in
theorem fold_succ {x : ℕ → R} {β s b b' i : ℕ} {r : R} (e : pointOf psi (β + 1) b' = r) (sq : r ^ 2 = pointOf psi β b) :
    fold psi x (β + 1) s b' i = fold psi x β (2 * s) b i + fold psi x β (2 * s) b (s + i) * r := by
  simp only [fold, pow_succ 2 β, sum_two, e, ← sq, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [show i + s * (2 * u) = i + 2 * s * u by ring, show i + s * (2 * u + 1) = s + i + 2 * s * u by ring]
  ring
omit root in
theorem fold_even (x : ℕ → R) {β b : ℕ} (hβ : β < 14) (h : b < 2 ^ β) (s i : ℕ) : fold psi x (β + 1) s (2 * b) i =
    fold psi x β (2 * s) b i + fold psi x β (2 * s) b (s + i) * rootAt psi (2 ^ β + b) :=
  fold_succ (point_even hβ h) (rootAt_sq hβ h)
theorem fold_odd (x : ℕ → R) {β b : ℕ} (hβ : β < 14) (h : b < 2 ^ β) (s i : ℕ) : fold psi x (β + 1) s (2 * b + 1) i =
    fold psi x β (2 * s) b i - fold psi x β (2 * s) b (s + i) * rootAt psi (2 ^ β + b) := by
  rw [fold_succ (point_odd root hβ h) (by rw [neg_sq, rootAt_sq hβ h])]; ring
omit root in
theorem level_at (x : ℕ → R) (β : ℕ) {s i : ℕ} (b : ℕ) (h : i < s) : level psi x β s (s * b + i) = fold psi x β s b i := by
  rw [level, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.mul_add_mod, Nat.mod_eq_of_lt h, add_zero]
omit root in
theorem level_zero (x : ℕ → R) {s n : ℕ} (h : n < s) : level psi x 0 s n = x n := by
  simp [level, fold, Nat.mod_eq_of_lt h]
omit root in
theorem level_last (x : ℕ → R) (e w n : ℕ) :
    level psi x e w n = at' (2 ^ e) (fun i => x (w * i + n % w)) (pointOf psi e (n / w)) := by
  unfold level fold at'
  exact sum_congr rfl fun t _ => by rw [mul_comm, add_comm]

/-- Two layers forward on block b, at place i of each quarter. -/
theorem two_forward (x : ℕ → R) {β b : ℕ} (hβ : β + 2 ≤ 14) (h : b < 2 ^ β) (q i : ℕ) :
    let f j := fold psi x β (4 * q) b (q * j + i); let g j := fold psi x (β + 2) q (4 * b + j) i
    let r := rootAt psi (2 ^ β + b); let r₀ := rootAt psi (2 * (2 ^ β + b)); let r₁ := rootAt psi (2 * (2 ^ β + b) + 1)
    g 0 = f 0 + f 2 * r + (f 1 + f 3 * r) * r₀ ∧ g 1 = f 0 + f 2 * r - (f 1 + f 3 * r) * r₀ ∧
    g 2 = f 0 - f 2 * r + (f 1 - f 3 * r) * r₁ ∧ g 3 = f 0 - f 2 * r - (f 1 - f 3 * r) * r₁ := by
  have l0 : 2 * b < 2 ^ (β + 1) := by rw [pow_succ]; omega
  have l1 : 2 * b + 1 < 2 ^ (β + 1) := by rw [pow_succ]; omega
  have a0 := fold_even (psi := psi) x (by omega) l0 q i
  have a1 := fold_odd root x (by omega) l0 q i
  have a2 := fold_even (psi := psi) x (by omega) l1 q i
  have a3 := fold_odd root x (by omega) l1 q i
  rw [fold_even x (by omega) h, fold_even x (by omega) h] at a0 a1
  rw [fold_odd root x (by omega) h, fold_odd root x (by omega) h] at a2 a3
  rw [show 2 * (2 * q) = 4 * q by ring, show 2 * q + (q + i) = q * 3 + i by ring, show 2 * q + i = q * 2 + i by ring] at a0 a1 a2 a3
  rw [show 2 ^ (β + 1) + 2 * b = 2 * (2 ^ β + b) by ring] at a0 a1
  rw [show 2 ^ (β + 1) + (2 * b + 1) = 2 * (2 ^ β + b) + 1 by ring] at a2 a3
  dsimp only
  rw [mul_zero, zero_add, mul_one, add_zero, show 4 * b = 2 * (2 * b) by ring, show 2 * (2 * b) + 2 = 2 * (2 * b + 1) by ring,
    show 2 * (2 * b) + 3 = 2 * (2 * b + 1) + 1 by ring]
  exact ⟨a0, a1, a2, a3⟩
/-- Two layers backward on block b give four times the values. -/
theorem two_backward (x : ℕ → R) {β b : ℕ} (hβ : β + 2 ≤ 14) (h : b < 2 ^ β) (q i : ℕ) (c : R) :
    let f j := 4 * c * fold psi x β (4 * q) b (q * j + i); let g j := c * fold psi x (β + 2) q (4 * b + j) i
    let k := 2 * 2 ^ β - 1 - b; let r := rootAt psi k; let r₀ := rootAt psi (2 * k + 1); let r₁ := rootAt psi (2 * k)
    g 0 + g 1 + (g 2 + g 3) = f 0 ∧ (g 1 - g 0) * r₀ + (g 3 - g 2) * r₁ = f 1 ∧
    (g 2 + g 3 - (g 0 + g 1)) * r = f 2 ∧ ((g 3 - g 2) * r₁ - (g 1 - g 0) * r₀) * r = f 3 := by
  obtain ⟨a0, a1, a2, a3⟩ := two_forward root x hβ h q i
  have i0 := rootAt_inverse root (show β < 14 by omega) h
  have i1 := rootAt_inverse root (β := β + 1) (b := 2 * b) (by omega) (by rw [pow_succ]; omega)
  have i2 := rootAt_inverse root (β := β + 1) (b := 2 * b + 1) (by omega) (by rw [pow_succ]; omega)
  rw [show 2 ^ (β + 1) + 2 * b = 2 * (2 ^ β + b) by ring, show 2 * 2 ^ (β + 1) - 1 - 2 * b = 2 * (2 * 2 ^ β - 1 - b) + 1 by
    rw [pow_succ]; omega] at i1
  rw [show 2 ^ (β + 1) + (2 * b + 1) = 2 * (2 ^ β + b) + 1 by ring, show 2 * 2 ^ (β + 1) - 1 - (2 * b + 1) = 2 * (2 * 2 ^ β - 1 - b) by
    rw [pow_succ]; omega] at i2
  dsimp only at *
  rw [a0, a1, a2, a3]
  generalize fold psi x β (4 * q) b (q * 0 + i) = f0 at *
  generalize fold psi x β (4 * q) b (q * 1 + i) = f1 at *
  generalize fold psi x β (4 * q) b (q * 2 + i) = f2 at *
  generalize fold psi x β (4 * q) b (q * 3 + i) = f3 at *
  generalize rootAt psi (2 ^ β + b) = r at *
  refine ⟨by ring, ?_, ?_, ?_⟩
  · linear_combination (-2 * c * (f1 + f3 * r)) * i1 + (-2 * c * (f1 - f3 * r)) * i2
  · linear_combination (-4 * c * f2) * i0
  · linear_combination (-2 * c * (f1 - f3 * r) * rootAt psi (2 * 2 ^ β - 1 - b)) * i2 +
      (2 * c * (f1 + f3 * r) * rootAt psi (2 * 2 ^ β - 1 - b)) * i1 + (-4 * c * f3) * i0
end Refine.MoulinUnaided.Ring
