import Refine.MoulinCore.Proof.Ntt.Math
import Fips204.Statement.Algorithms
/-! # The layers of the two transforms, over any ring with a root psi of X^256 + 1 -/
namespace Refine.GlazeLasting.Ring
open Finset Refine.Moulin.Slots
variable {R : Type} [CommRing R] {psi : R}

theorem brv_eq : ∀ i < 256, Fips204.bitRev8 i = brv i := by decide +kernel
/-- After β layers, block b holds the element modulo X^s - psi^(expo β b). -/
def expo (β b : ℕ) : ℕ := if β = 0 then 256 else brv (2 ^ (β - 1) + b / 2) + 256 * (b % 2)
theorem expo_sq : ∀ β < 8, ∀ b < 2 ^ β, (brv (2 ^ β + b) * 2) % 512 = expo β b % 512 := by decide +kernel
theorem expo_last : ∀ b < 256, expo 8 b = 2 * brv b + 1 := by decide +kernel
def fold (psi : R) (x : ℕ → R) (β s b i : ℕ) : R := ∑ t ∈ range (2 ^ β), (psi ^ expo β b) ^ t * x (i + s * t)
def level (psi : R) (x : ℕ → R) (β s n : ℕ) : R := fold psi x β s (n / s) (n % s)

theorem fold_succ {x : ℕ → R} {β s b b' i : ℕ} {r : R} (e : psi ^ expo (β + 1) b' = r) (sq : r ^ 2 = psi ^ expo β b) :
    fold psi x (β + 1) s b' i = fold psi x β (2 * s) b i + fold psi x β (2 * s) b (s + i) * r := by
  simp only [fold, pow_succ' 2 β, sum_even_odd, e, ← sq, sum_mul]
  congr 1
  · exact sum_congr rfl fun u _ => by rw [show i + s * (2 * u) = i + 2 * s * u by ring]; ring
  · exact sum_congr rfl fun u _ => by rw [show i + s * (2 * u + 1) = s + i + 2 * s * u by ring]; ring
theorem pow_mod (h : psi ^ 256 = -1) (n : ℕ) : psi ^ (n % 512) = psi ^ n := by
  have : psi ^ 512 = 1 := by rw [show 512 = 256 * 2 by rfl, pow_mul, h]; ring
  conv_rhs => rw [← Nat.mod_add_div n 512, pow_add, pow_mul, this, one_pow, mul_one]
theorem level_at (x : ℕ → R) (β : ℕ) {s i : ℕ} (b : ℕ) (h : i < s) : level psi x β s (s * b + i) = fold psi x β s b i := by
  rw [level, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.mul_add_mod, Nat.mod_eq_of_lt h, add_zero]
theorem level_zero (x : ℕ → R) {n : ℕ} (h : n < 256) : level psi x 0 256 n = x n := by
  simp [level, fold, Nat.mod_eq_of_lt h]
theorem level_last (x : ℕ → R) {n : ℕ} (h : n < 256) :
    level psi x 8 1 n = ∑ u ∈ range 256, x u * (psi ^ (2 * Fips204.bitRev8 n + 1)) ^ u := by
  rw [level, fold, Nat.div_one, expo_last n h, brv_eq n h, Nat.mod_one]
  exact sum_congr rfl fun t _ => by rw [mul_comm, zero_add, one_mul]
/-- One butterfly forward. -/
theorem level_step (h : psi ^ 256 = -1) (x : ℕ → R) {β s b i : ℕ} (hβ : β < 8) (hb : b < 2 ^ β) (hi : i < s) :
    level psi x (β + 1) s (2 * s * b + i) = level psi x β (2 * s) (2 * s * b + i) + level psi x β (2 * s) (2 * s * b + i + s) * psi ^ brv (2 ^ β + b) ∧
    level psi x (β + 1) s (2 * s * b + i + s) = level psi x β (2 * s) (2 * s * b + i) - level psi x β (2 * s) (2 * s * b + i + s) * psi ^ brv (2 ^ β + b) := by
  have sq : (psi ^ brv (2 ^ β + b)) ^ 2 = psi ^ expo β b := by rw [← pow_mul, ← pow_mod h, expo_sq β hβ b hb, pow_mod h]
  have a1 := level_at (psi := psi) x β (s := 2 * s) (i := i) b (by omega)
  have a2 := level_at (psi := psi) x β (s := 2 * s) (i := s + i) b (by omega)
  have b1 := level_at (psi := psi) x (β + 1) (2 * b) hi
  have b2 := level_at (psi := psi) x (β + 1) (2 * b + 1) hi
  rw [show s * (2 * b) + i = 2 * s * b + i by ring] at b1
  rw [show s * (2 * b + 1) + i = 2 * s * b + i + s by ring] at b2
  rw [show 2 * s * b + (s + i) = 2 * s * b + i + s by ring] at a2
  rw [a1, a2, b1, b2]
  constructor
  · exact fold_succ (by simp [expo]) sq
  · rw [fold_succ (r := -psi ^ brv (2 ^ β + b)) _ (by rw [neg_sq, sq])]
    · ring
    · rw [expo, if_neg (by omega), show (2 * b + 1) / 2 = b by omega, show (2 * b + 1) % 2 = 1 by omega, pow_add, mul_one, h]; simp

/-- One butterfly backward, on the root chi = 1 / psi. -/
theorem stage_pair {chi : R} (h : chi ^ 256 = -1) (a : ℕ → R) {t b j : ℕ} (ht : t < 8) (hb : 2 * 2 ^ t * b + 2 * 2 ^ t ≤ 256) (hj : j < 2 ^ t) :
    let m := 2 ^ t; let w := chi ^ 2; let n := 2 * m * b + j
    stage w a (2 * m) n = stage w a m n + stage w a m (n + m) * chi ^ (j * (256 / m)) ∧
    stage w a (2 * m) (n + m) = stage w a m n - stage w a m (n + m) * chi ^ (j * (256 / m)) := by
  intro m w n
  have hw : w ^ 128 = -1 := by rw [← h, ← pow_mul]
  have e : w ^ (j * (128 / m)) = chi ^ (j * (256 / m)) := by
    have : ∀ t < 8, 256 / 2 ^ t = 2 * (128 / 2 ^ t) := by decide
    rw [← pow_mul, this t ht]; congr 1; ring
  have m0 : 0 < m := by positivity
  have hb' : 2 * m * b + 2 * m ≤ 256 := hb
  have hj' : j < m := hj
  have hn : n = 2 * m * b + j := rfl
  have d1 : n % (2 * m) = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have d2 : n % m = j := by rw [show n = m * (2 * b) + j by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have d3 : (n + m) % (2 * m) = j + m := by rw [show n + m = 2 * m * b + (j + m) by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have d4 : (n + m) % m = j := by rw [Nat.add_mod_right, d2]
  constructor
  · rw [stage_step hw a ht (by omega), layer, d1, if_pos hj, d2, e]
  · rw [stage_step hw a ht (by omega), layer, d3, if_neg (by omega), d4, e, Nat.add_sub_cancel]
theorem stage_first (w : R) (x : ℕ → R) {k : ℕ} (h : k < 256) : stage w (fun i => x (brv i)) 1 k = x k := by rw [stage_one, brv_brv k h]
theorem stage_last {chi : R} (x : ℕ → R) {k : ℕ} (h : k < 256) :
    stage (chi ^ 2) (fun i => x (brv i)) 256 k * chi ^ k = ∑ i ∈ range 256, x i * (chi ^ (2 * Fips204.bitRev8 i + 1)) ^ k := by
  rw [stage_all _ _ h, sum_mul]
  refine sum_nbij' brv brv (fun i hi => mem_range.2 (brv_lt i (mem_range.1 hi))) (fun i hi => mem_range.2 (brv_lt i (mem_range.1 hi)))
    (fun i hi => brv_brv i (mem_range.1 hi)) (fun i hi => brv_brv i (mem_range.1 hi)) fun i hi => ?_
  rw [brv_eq _ (brv_lt i (mem_range.1 hi)), brv_brv i (mem_range.1 hi)]; ring
end Refine.GlazeLasting.Ring
