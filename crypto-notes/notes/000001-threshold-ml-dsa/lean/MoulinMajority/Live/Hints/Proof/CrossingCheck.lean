import Mathlib
import MoulinMajority.Live.Hints.Data
/-! # The tables of tails and the check of the lines, in the kernel -/
namespace MoulinMajority.Live.Hints.Cross

def force (x : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun n _ => k (n + 1)) x
theorem force_eq (x : ℕ) (k : ℕ → Bool) : force x k = k x := by cases x <;> rfl
def allLt (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun m ih => p m && ih) n
theorem allLt_sound {p : ℕ → Bool} : ∀ {n}, allLt n p = true → ∀ m < n, p m = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, e, m, h => by
    have e' : (p n && allLt n p) = true := e
    rw [Bool.and_eq_true] at e'
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    exacts [allLt_sound e'.2 m h, e'.1]
def field (P i : ℕ) : ℕ := (P >>> (64 * i)) % 2 ^ 64
def win (P lo : ℕ) : ℕ := (P >>> (64 * lo)) % 2 ^ 2048
theorem field_win (P lo : ℕ) {t : ℕ} (h : t < 32) : field (win P lo) t = field P (lo + t) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [field, win, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases c : i < 64
  · have : 64 * t + i < 2048 := by omega
    simp only [c, this, decide_true, Bool.true_and]; congr 1; ring
  · simp [c]
theorem field_zero {P n k : ℕ} (h : P >>> (64 * n) = 0) (hk : n ≤ k) : field P k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [field, Nat.mul_add, Nat.shiftRight_add, h, Nat.zero_shiftRight, Nat.zero_mod]

def zed : ℕ := 39133359767552
/-- An upper bound on 2^40 exp (-(p/32)²/(2 · 17279²)). -/
def ex (p : ℕ) : ℕ := 2 ^ 40 * (6 * zed ^ 3) ^ 64 / (6 * zed ^ 3 + 6 * zed ^ 2 * p ^ 2 + 3 * zed * p ^ 4 + p ^ 6) ^ 64 + 1
/-- The bound at the point (1023 i - 2807472)/32. -/
def at' (i : ℕ) : ℕ := ex (1023 * i - 2807472 + (2807472 - 1023 * i))
/-- The value that stands for 1. -/
def top : ℕ := 1489230998481355
def fill (x n P : ℕ) (k : ℕ → Bool) : Bool := force (P <<< (64 * n) + x * ((2 ^ (64 * n) - 1) / (2 ^ 64 - 1))) k
def tails (n : ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool := Nat.rec (fun _ P k => k P) (fun m ih S P k =>
  force (at' (2 * m)) fun e => force (S + e + at' (2 * m + 1)) fun S' => force (P <<< 64 + (S' + 6 * e)) fun P' => ih S' P' k) n
def sums (P n : ℕ) : ℕ → (ℕ → Bool) → Bool := Nat.rec (fun D k => k D) (fun m ih D k =>
  force (field P m + field D 7) fun x => force (D <<< 64 + x) fun D' => ih D' k) n
/-- Builds both tables and hands them on. -/
def build (k : ℕ → ℕ → Bool) : Bool := force (at' 5472 + 109 * at' 5473) fun S => fill (S + 6 * at' 5472) 960 0 fun P₀ =>
  tails 2736 S P₀ fun P₁ => fill top 704 P₁ fun P => sums P 3440 0 (k P)
theorem tails_sound : ∀ n S P k, tails n S P k = true → ∃ P, k P = true
  | 0, _, P, _, h => ⟨P, h⟩
  | n + 1, S, P, k, h => by
    have e : tails (n + 1) S P k = force (at' (2 * n)) fun e => force (S + e + at' (2 * n + 1)) fun S' =>
      force (P <<< 64 + (S' + 6 * e)) fun P' => tails n S' P' k := rfl
    rw [e] at h; simp only [force_eq] at h; exact tails_sound n _ _ k h
theorem sums_sound (P : ℕ) : ∀ n D k, sums P n D k = true → ∃ D, k D = true
  | 0, D, _, h => ⟨D, h⟩
  | n + 1, D, k, h => by
    have e : sums P (n + 1) D k = force (field P n + field D 7) fun x => force (D <<< 64 + x) fun D' => sums P n D' k := rfl
    rw [e] at h; simp only [force_eq] at h; exact sums_sound P n _ k h
theorem build_sound {k} (h : build k = true) : ∃ P D, k P D = true := by
  simp only [build, fill, force_eq] at h
  obtain ⟨P₁, h⟩ := tails_sound _ _ _ _ h
  obtain ⟨D, h⟩ := sums_sound _ _ _ _ h
  exact ⟨_, D, h⟩

/-- The number of blocks of 32 steps of L that are checked one by one. -/
def cuts : List ℕ := [14, 27, 19, 18, 18, 17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 
  17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 
  21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 
  30, 30, 30, 31, 31, 31, 32, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 36, 37, 37, 37, 38, 38, 38, 
  39, 39, 39, 39, 40, 40, 40, 41, 41, 41, 42, 95]
/-- The sum x of table values lies under n lines with the coefficients a and b, at step j. -/
def fits (n a b j x : ℕ) : Bool := Nat.ble (1023 * 2 ^ 40 * x) (n * 1385600 * (a * 2 ^ 40 + b * 1046529 * j ^ 2))
/-- For each step j below 32 m, with the entries at c + j and c - (j + 1). -/
def cells (P c m : ℕ) (p : ℕ → ℕ → ℕ → Bool) : Bool := Nat.ble (32 * m) c && allLt m fun u =>
  force (win P (c + 32 * u)) fun X => force (win P (c - 32 * (u + 1))) fun Y => allLt 32 fun t => p (32 * u + t) (field X t) (field Y (31 - t))
theorem cells_sound {P c m p} (h : cells P c m p = true) {j : ℕ} (hj : j < 32 * m) : j + 1 ≤ c ∧ p j (field P (c + j)) (field P (c - (j + 1))) = true := by
  simp only [cells, force_eq, Bool.and_eq_true, Nat.ble_eq] at h
  have := allLt_sound (allLt_sound h.2 (j / 32) (by omega)) (j % 32) (by omega)
  rw [field_win _ _ (by omega), field_win _ _ (by omega)] at this
  refine ⟨by omega, ?_⟩
  convert this using 2 <;> first | omega | (congr 1; omega)
def one (P far a : ℕ) : Bool := force (lineA.getD a 0) fun x => force (lineB.getD a 0) fun y => force (cuts.getD a 0) fun m =>
  Nat.ble (8 * a + 32 * m) 2327 &&
  cells P (2072 + 8 * a) m (fun j u v => if a = 0 then fits 1 x y j (v + far) else fits 2 x y j (u + v + 2 * far)) &&
    if a = 0 then fits 1 x y (32 * m) (top + far) else fits 2 x y (32 * m) (top + field P (2072 + 8 * a + 32 * m) + 2 * far)
def check (P D : ℕ) : Bool := force (field P 3440) fun far =>
  allLt 704 (fun k => Nat.ble top (field P k)) &&
  allLt 2736 (fun k => Nat.ble (7 * at' (2 * k) + at' (2 * k + 1) + field P (705 + k)) (field P (704 + k) + 6 * at' (2 * k + 2))) &&
  Nat.ble (7 * at' 5472 + 109 * at' 5473) far && allLt 960 (fun k => Nat.ble far (field P (3440 + k))) &&
  allLt 3440 (fun k => Nat.ble (field P k + field D (k + 8)) (field D k)) && Nat.ble (D >>> (64 * 3440)) 0 &&
  allLt 122 (one P far) && cells D 3048 95 fun j u v => fits 781 (lineA.getD 122 0) (lineB.getD 122 0) j (u + v + 1562 * far)
theorem checked : build check = true := by decide +kernel
end MoulinMajority.Live.Hints.Cross
