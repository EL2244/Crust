import NistP.Protocol.Recoder
import Batteries.Tactic.OpenPrivate
/-! # Sliding Booth windows, some places at a time -/
namespace NistP.Vartime.Recode
open private boothSteps_bounds from NistP.Protocol.Recoder

variable {w t : ℕ} {neg : Bool}

theorem booth_zero (p : ℕ) : boothSteps w t neg p 0 = [] := boothSteps_zero w t neg p

theorem booth_bounds (hw : 1 ≤ w) (p : ℕ) {x L : ℕ} (hx : x < 2 ^ L) :
    (∀ s ∈ boothSteps w t neg p x, s.pos < p + L) ∧ (boothSteps w t neg p x).length * w < L + w :=
  boothSteps_bounds hw t neg p x hx

theorem booth_skip (hw : 1 ≤ w) (z : ℕ) {p x : ℕ} (h : ∀ j < z, x.testBit j = x.testBit (j + 1)) :
    boothSteps w t neg p x = boothSteps w t neg (p + z) (x / 2 ^ z) := by
  induction z generalizing p x with
  | zero => simp
  | succ z ih =>
    have h0 := h 0 (by omega)
    rw [Nat.testBit_succ, Nat.testBit_zero, Nat.testBit_zero, decide_eq_decide] at h0
    rw [boothSteps_step hw, ite_eq_left (by omega), ih fun j hj => by
      rw [← Nat.testBit_succ, ← Nat.testBit_succ]; exact h _ (by omega)]
    rw [Nat.div_div_eq_div_mul, ← pow_succ', Nat.add_assoc, Nat.add_comm 1]

theorem booth_from (hw : 1 ≤ w) (p x : ℕ) :
    (∀ s ∈ boothSteps w t neg p x, p ≤ s.pos) ∧ (boothSteps w t neg p x).Pairwise fun a b => a.pos < b.pos := by
  fun_induction boothSteps w t neg p x with
  | case1 => simp
  | case2 p x _ _ ih => exact ⟨fun s hs => by have := ih.1 s hs; omega, ih.2⟩
  | case3 p x _ _ d ih =>
    exact ⟨List.forall_mem_cons.2 ⟨le_rfl, fun s hs => by have := ih.1 s hs; omega⟩,
      List.pairwise_cons.2 ⟨fun s hs => by have := ih.1 s hs; simp only; omega, ih.2⟩⟩

/-- The digit of a window that begins where two bits differ. -/
theorem window_parts (hw : 2 ≤ w) {x : ℕ} (h : x % 2 ≠ x / 2 % 2) :
    (windowDigit w x < 0 ↔ x.testBit w = true) ∧
    (windowDigit w x).natAbs / 2 = if x.testBit w then 2 ^ (w - 2) - 1 - x / 4 % 2 ^ (w - 2) else x / 4 % 2 ^ (w - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have e : x / 2 % 2 ^ (m + 2) = x / 2 % 2 + 2 * (x / 4 % 2 ^ m) + 2 * 2 ^ m * (x / 2 ^ (m + 2) % 2) := by
    have a : x / 2 % 2 ^ (m + 2) = x / 2 % (2 * 2 ^ m) + 2 * 2 ^ m * (x / 2 / (2 * 2 ^ m) % 2) := by
      rw [← Nat.mod_mul]; congr 1; ring
    rw [a, Nat.mod_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, show 2 * (2 * 2 ^ m) = 2 ^ (m + 2) by ring]
  have lt : x / 4 % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
  rw [windowDigit, e, Nat.testBit_eq_decide_div_mod_eq, Nat.add_sub_cancel,
    show (2 : ℤ) ^ (m + 2) = 4 * (2 ^ m : ℕ) by push_cast; ring]
  generalize x / 4 % 2 ^ m = a at *
  generalize 2 ^ m = M at *
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ (m + 2)) with b | b <;> rw [b] <;> simp <;> omega

end NistP.Vartime.Recode
