import NistP.GoSmall.Check.TraceSteps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Bitwise
/-! # Laws of the tables and of the marks of cells -/
namespace NistP.GoSmall
namespace Tab
variable {α : Type}
theorem get_const (x : α) : ∀ n k, get n (const x n) k = x
  | 0, _ => rfl
  | n + 1, k => by simp only [get, const, Bool.cond_self]; exact get_const x n k

theorem bit (k n : Nat) : Nat.beq (Nat.land k (2 ^ n)) 0 = !k.testBit n := by
  show Nat.beq (k &&& 2 ^ n) 0 = _
  rw [Nat.and_two_pow]
  cases k.testBit n
  · simp
  · have := Nat.two_pow_pos n
    simp only [Bool.toNat_true, Nat.one_mul, Bool.not_true]
    cases e : Nat.beq (2 ^ n) 0
    · rfl
    · have := Nat.eq_of_beq_eq_true e; omega

theorem get_set : ∀ n (t : Tab α n) k j x, get n (set n t k x) j = if j % 2 ^ n = k % 2 ^ n then x else get n t j
  | 0, _, _, _, _ => by simp [get, set, Nat.mod_one]
  | n + 1, t, k, j, x => by
    have h (a : Nat) : a % 2 ^ (n + 1) = a % 2 ^ n + 2 ^ n * (a.testBit n).toNat := by
      rw [Nat.pow_succ, Nat.mod_mul, Nat.toNat_testBit]
    have p := Nat.two_pow_pos n
    have lj := Nat.mod_lt j p
    have lk := Nat.mod_lt k p
    simp only [get, set, bit, h]
    have ih (u : Tab α n) := get_set n u k j x
    cases k.testBit n <;> cases j.testBit n
    · exact (ih t.1).trans (by simp; rfl)
    · rw [if_neg (by simp; omega)]; rfl
    · rw [if_neg (by simp; omega)]; rfl
    · exact (ih t.2).trans (by simp; rfl)

theorem get_set_lt {n} (t : Tab α n) {k j} (x) (hk : k < 2 ^ n) (hj : j < 2 ^ n) : get n (set n t k x) j = if j = k then x else get n t j := by
  rw [get_set, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hj]
end Tab

namespace Mem
/-- Digit `i` in base 2^32. -/
def dig (s i : ℕ) : ℕ := s >>> (32 * i) % 2 ^ 32

theorem shift12 (a : ℕ) : Nat.shiftRight a 12 = a / 4096 := Nat.shiftRight_eq_div_pow a 12
theorem dig_lt (s i) : dig s i < 2 ^ 32 := Nat.mod_lt _ (by decide)
theorem bit_dig (s i b) : (dig s i).testBit b = (decide (b < 32) && s.testBit (32 * i + b)) := by simp only [dig, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
theorem near_eq (m : Mem) (a n) : m.near a n = Tab.get 7 m (a / 4096) >>> (32 * (a % 4096)) % 2 ^ (32 * n) := by
  have : Nat.land a 4095 = a % 4096 := Nat.and_two_pow_sub_one_eq_mod a 12
  simp only [near, forced_eq, forcedC, part_eq, partC, this, shift12]; rfl
theorem near_lt (m : Mem) (a n) : m.near a n < 2 ^ (32 * n) := near_eq .. ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
theorem inside_iff {a n} : inside a n = true ↔ a % 4096 + n ≤ 4096 ∧ a + n ≤ 524288 := by
  have : Nat.land a 4095 = a % 4096 := Nat.and_two_pow_sub_one_eq_mod a 12
  simp only [inside, this, Bool.and_eq_true, Nat.ble_eq]; rfl
theorem get_eq (m : Mem) (a) : m.get a = if a < 524288 then dig (Tab.get 7 m (a / 4096)) (a % 4096) else 0 := by
  simp only [get, near_eq, dig, Bool.cond_eq_ite, Nat.ble_eq]; split <;> split <;> first | rfl | omega
theorem get_lt (m : Mem) (a) : m.get a < 2 ^ 32 := by rw [get_eq]; split; exacts [dig_lt .., by decide]

theorem dig_near {m : Mem} {a n k} (h : inside a n) (hk : k < n) : dig (m.near a n) k = m.get (a + k) := by
  obtain ⟨h1, h2⟩ := inside_iff.1 h
  rw [get_eq, if_pos (by omega), near_eq, show (a + k) / 4096 = a / 4096 by omega, show (a + k) % 4096 = a % 4096 + k by omega]
  refine Nat.eq_of_testBit_eq fun b => ?_
  simp only [bit_dig, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases c : b < 32
  · simp [c, show 32 * k + b < 32 * n by omega, Nat.mul_add, Nat.add_assoc]
  · simp [c]

theorem get_putNear {m : Mem} {a n x} (h : inside a n) (hx : x < 2 ^ (32 * n)) (b) :
    (m.putNear a n x).get b = if a ≤ b ∧ b < a + n then dig x (b - a) else m.get b := by
  obtain ⟨h1, h2⟩ := inside_iff.1 h
  have l : Nat.land a 4095 = a % 4096 := Nat.and_two_pow_sub_one_eq_mod a 12
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · obtain rfl : x = 0 := by simpa using hx
    have z : m.near a 0 = 0 := by simp [near_eq, Nat.mod_one]
    rw [if_neg (by omega), get_eq, get_eq]
    split; swap; · rfl
    simp only [putNear, forced_eq, forcedC, withPart_eq, withPartC, part_eq, partC, Tab.get_set, z]
    split
    · rename_i e; congr 1
      have g : ∀ n (t : Tab ℕ n) i j, i % 2 ^ n = j % 2 ^ n → Tab.get n t i = Tab.get n t j := by
        intro n; induction n with
        | zero => intros; rfl
        | succ n ih =>
          intro t i j e
          have : i.testBit n = j.testBit n := by have := congrArg (·.testBit n) e; simpa [Nat.testBit_mod_two_pow] using this
          simp only [Tab.get, Tab.bit, this]
          exact ih _ _ _ (by have := congrArg (· % 2 ^ n) e; simpa [Nat.pow_succ, Nat.mod_mul_right_mod] using this)
      exact (by simp [Nat.xor, Nat.shiftLeft_eq] : _ = _).trans (g _ _ _ _ e.symm)
    · rfl
  rw [get_eq, get_eq]
  by_cases hb : b < 524288
  swap; · rw [if_neg hb, if_neg hb, if_neg (by omega)]
  have e : (m.putNear a n x) = Tab.set 7 m (a / 4096) (Tab.get 7 m (a / 4096) ^^^ (m.near a n ^^^ x) <<< (32 * (a % 4096))) := by
    simp only [putNear, forced_eq, forcedC, withPart_eq, withPartC, part_eq, partC, l, shift12]; rfl
  rw [if_pos hb, if_pos hb, e, Tab.get_set_lt _ _ (by omega) (by omega)]
  by_cases c : b / 4096 = a / 4096
  swap; · rw [if_neg c, if_neg (by omega)]
  rw [if_pos c, c]
  refine Nat.eq_of_testBit_eq fun i => ?_
  have hi (j) (hj : 32 * n ≤ j) : x.testBit j = false := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hj))
  by_cases i32 : i < 32
  swap; · split <;> simp [bit_dig, i32]
  split <;> rename_i w <;> simp only [bit_dig, i32, decide_true, Bool.true_and, Nat.testBit_xor, Nat.testBit_shiftLeft, near_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  · rw [decide_eq_true (show 32 * (b % 4096) + i ≥ 32 * (a % 4096) by omega), decide_eq_true (show 32 * (b % 4096) + i - 32 * (a % 4096) < 32 * n by omega),
      show 32 * (a % 4096) + (32 * (b % 4096) + i - 32 * (a % 4096)) = 32 * (b % 4096) + i by omega, show 32 * (b % 4096) + i - 32 * (a % 4096) = 32 * (b - a) + i by omega]
    simp
  · by_cases u : 32 * (b % 4096) + i ≥ 32 * (a % 4096)
    · rw [decide_eq_false (show ¬ 32 * (b % 4096) + i - 32 * (a % 4096) < 32 * n by omega), hi _ (by omega)]; simp
    · simp [u]

theorem dig_zero {x} (hx : x < 2 ^ 32) : dig x 0 = x := Nat.mod_eq_of_lt hx
theorem get_put (m : Mem) {x} (hx : x < 2 ^ 32) (a b) : (m.put a x).get b = if b = a ∧ a < 524288 then x else m.get b := by
  simp only [put, Bool.cond_eq_ite, Nat.ble_eq]
  split
  · rw [if_neg (by omega)]
  · rw [get_putNear (inside_iff.2 (by omega)) hx]
    split <;> split <;> first | rfl | omega | (rw [show b - a = 0 by omega, dig_zero hx])

theorem dig_cons {x} (hx : x < 2 ^ 32) (r k) : dig (x + 4294967296 * r) (k + 1) = dig r k ∧ dig (x + 4294967296 * r) 0 = x := by
  simp only [dig, Nat.shiftRight_eq_div_pow, Nat.mul_add, Nat.pow_add, Nat.mul_one, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  rw [Nat.mul_comm (2 ^ (32 * k)), ← Nat.div_div_eq_div_mul, show (x + 4294967296 * r) / 2 ^ 32 = r by omega]
  exact ⟨rfl, by omega⟩
theorem rising_spec : ∀ n x, x + n ≤ 2 ^ 32 → rising x n < 2 ^ (32 * n) ∧ ∀ k < n, dig (rising x n) k = x + k
  | 0, _, _ => ⟨by simp [rising], nofun⟩
  | n + 1, x, h => by
    obtain ⟨a, b⟩ := rising_spec n (x + 1) (by omega)
    refine ⟨by rw [rising, Nat.mul_add, Nat.pow_add]; omega, fun k hk => ?_⟩
    cases k with
    | zero => exact (dig_cons (by omega) _ 0).2
    | succ k => rw [rising, (dig_cons (by omega) _ k).1, b k (by omega)]; omega
theorem ones_succ (n) : ones (n + 1) = 1 + 4294967296 * ones n ∧ 2 ^ (32 * n) = 4294967295 * ones n + 1 := by
  have : ∀ n, ∃ q, 2 ^ (32 * n) = 4294967295 * q + 1 := fun n => by
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ n ih => obtain ⟨q, e⟩ := ih; exact ⟨4294967296 * q + 1, by rw [Nat.mul_add, Nat.pow_add, e]; ring⟩
  obtain ⟨q, e⟩ := this n
  have a : ones n = 2 ^ (32 * n) / 4294967295 := rfl
  have b : ones (n + 1) = 2 ^ (32 * (n + 1)) / 4294967295 := rfl
  rw [Nat.mul_add, Nat.pow_add, e] at b; rw [e] at a ⊢
  omega
theorem risingFrom_eq (x) : ∀ n y, x * ones n + rising y n = rising (x + y) n
  | 0, _ => by rw [show ones 0 = 0 from rfl]; rfl
  | n + 1, y => by rw [(ones_succ n).1, rising, rising, Nat.add_assoc x y 1, ← risingFrom_eq x n]; ring
theorem from_spec {x n} (h : x + n ≤ 2 ^ 32) : risingFrom x n < 2 ^ (32 * n) ∧ ∀ k < n, dig (risingFrom x n) k = x + k :=
  (show risingFrom x n = rising x n from risingFrom_eq x n 0) ▸ rising_spec n x h
theorem ones_spec {x} (h : x ≤ 1) : ∀ n, x * ones n < 2 ^ (32 * n) ∧ ∀ k < n, dig (x * ones n) k = x := fun n => by
  refine ⟨by have := (ones_succ n).2; nlinarith, ?_⟩
  induction n with
  | zero => nofun
  | succ n ih =>
    intro k hk
    rw [(ones_succ n).1, show x * (1 + 4294967296 * ones n) = x + 4294967296 * (x * ones n) by ring]
    cases k with
    | zero => exact (dig_cons (by omega) _ 0).2
    | succ k => rw [(dig_cons (by omega) _ k).1, ih k (by omega)]

theorem get_fill {x} (h : x ≤ 1) : ∀ {l} {m m' : Mem} {d n}, fill x l m d n = some m' → ∀ b, m'.get b = if d ≤ b ∧ b < d + n then x else m.get b
  | [], _, _, _, _, e, b => by
    simp only [fill, Bool.cond_eq_ite, Nat.beq_eq, Option.ite_none_right_eq_some, Option.some.injEq] at e
    rw [e.2, if_neg (by omega)]
  | _ :: r, m, _, d, n, e, b => by
    simp only [fill, Bool.cond_eq_ite, Option.ite_none_right_eq_some] at e
    have k := Nat.min_le_left n (4096 - Nat.land d 4095)
    rw [get_fill h e.2, get_putNear e.1 (ones_spec h _).1]
    generalize min n _ = j at *
    split <;> split <;> (try split) <;> first | rfl | omega | exact (ones_spec h _).2 _ (by omega)

theorem get_copy {o : Mem} : ∀ {l} {m m' : Mem} {d a n}, copy o l m d a n = some m' → ∀ b, m'.get b = if d ≤ b ∧ b < d + n then o.get (a + (b - d)) else m.get b
  | [], _, _, _, _, _, e, b => by
    simp only [copy, Bool.cond_eq_ite, Nat.beq_eq, Option.ite_none_right_eq_some, Option.some.injEq] at e
    rw [e.2, if_neg (by omega)]
  | _ :: r, m, _, d, a, n, e, b => by
    simp only [copy, Bool.cond_eq_ite, Option.ite_none_right_eq_some, Bool.and_eq_true] at e
    have k := Nat.min_le_left n (min (4096 - Nat.land d 4095) (4096 - Nat.land a 4095))
    rw [get_copy e.2, get_putNear e.1.1 (near_lt ..)]
    generalize min n _ = j at *
    split <;> split <;> (try split) <;> first | rfl | omega | exact dig_near e.1.2 (by omega) | (congr 1; omega)
end Mem
end NistP.GoSmall
