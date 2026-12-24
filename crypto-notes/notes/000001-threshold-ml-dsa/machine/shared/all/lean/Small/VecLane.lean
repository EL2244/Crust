import Small.Mem
/-! Lanes of a word. -/
namespace Small.Vec
open Threshold Threshold.Processor

/-- Lane l of w bits. -/
def lane (w l v : Nat) : Nat := v / 2 ^ (w * l) % 2 ^ w
variable {w l k a b v : Nat}
theorem lane_lt : lane w l v < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem lane_zero : lane w 0 v = v % 2 ^ w := by simp [lane]
theorem lane_succ : lane w (l + 1) v = lane w l (v / 2 ^ w) := by
  rw [lane, lane, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm w]
theorem lane_nought : lane w l 0 = 0 := by simp [lane]
theorem lane_cons (h : a < 2 ^ w) : lane w 0 (a + 2 ^ w * b) = a ∧ lane w (l + 1) (a + 2 ^ w * b) = lane w l b := by
  rw [lane_zero, lane_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt h, Nat.zero_add]
  exact ⟨rfl, rfl⟩
theorem lane_lanes {f : Nat → Nat → Nat} (hf : ∀ j < k, f (lane w j a) (lane w j b) < 2 ^ w) (hl : l < k) :
    lane w l (lanes f w k a b) = f (lane w l a) (lane w l b) := by
  induction k generalizing l a b with
  | zero => omega
  | succ k ih =>
    have h0 := hf 0 (by omega)
    rw [lane_zero, lane_zero] at h0
    rw [lanes]
    cases l with
    | zero => rw [(lane_cons (l := 0) h0).1, lane_zero, lane_zero]
    | succ l =>
      rw [(lane_cons h0).2, lane_succ, lane_succ]
      exact ih (fun j hj => by rw [← lane_succ, ← lane_succ]; exact hf _ (by omega)) (by omega)
theorem lane_splat (h : a < 2 ^ w) (hl : l < k) : lane w l (splat w a k) = a := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    rw [splat]
    cases l with
    | zero => exact (lane_cons (l := 0) h).1
    | succ l => rw [(lane_cons h).2]; exact ih (by omega)
/-- A word of 16 bits, doubled and spread over lanes of 32 bits. -/
theorem lane_splat16 (h : a < 2 ^ 16) (hl : l < 8) : lane 16 l (splat 32 (a * 65537) 4) = a := by
  rw [show splat 32 (a * 65537) 4 = splat 16 a 8 by simp only [splat]; omega]
  exact lane_splat h hl
theorem lane_splat8 (h : a < 2 ^ 8) (hl : l < 16) : lane 8 l (splat 32 (a * 16843009) 4) = a := by
  rw [show splat 32 (a * 16843009) 4 = splat 8 a 16 by simp only [splat]; omega]
  exact lane_splat h hl
theorem lane_load {m : Array Nat} {n : Nat} (hl : l < k) : lane (8 * n) l (load m a (n * k)) = load m (a + n * l) n := by
  induction k generalizing l a with
  | zero => omega
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (n * k), load_add]
    cases l with
    | zero => exact (lane_cons (l := 0) load_lt).1
    | succ l => rw [(lane_cons load_lt).2, ih (by omega), Nat.mul_succ, Nat.add_assoc, Nat.add_comm n]
/-- A lane of a stored word. -/
theorem load_store_lane {m : Array Nat} {n : Nat} (h : a + n * k ≤ m.size) (hl : l < k) :
    load (store m a v (n * k)) (a + n * l) n = lane (8 * n) l v := by
  rw [← lane_load hl, load_store h, lane, lane]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hl
  rw [show 8 * (n * (l + j + 1)) = 8 * n * l + (8 * n + 8 * n * j) by simp only [Nat.mul_add, Nat.mul_assoc]; omega,
    Nat.pow_add, Nat.mod_mul_right_div_self, Nat.pow_add, Nat.mod_mul_right_mod]

theorem lane_testBit {i : Nat} : (lane w l v).testBit i = (decide (i < w) && v.testBit (i + w * l)) := by
  rw [lane, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
theorem lane_sub {r j : Nat} (h : w * k = 64) (hr : r < k) : lane w r (lane 64 j v) = lane w (k * j + r) v := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [lane_testBit]
  by_cases hi : i < w
  · have := Nat.mul_le_mul_left w (show r + 1 ≤ k from hr)
    rw [Nat.mul_succ] at this
    rw [Nat.mul_add, ← Nat.mul_assoc, h, decide_eq_true (show i + w * r < 64 by omega), Bool.true_and, Nat.add_assoc, Nat.add_comm (w * r)]
  · simp [hi]
theorem lane_half {r j : Nat} (hr : r < 2) : lane 8 (2 * j + r) v = lane 8 r (lane 16 j v) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [lane_testBit]
  by_cases hi : i < 8
  · rw [decide_eq_true (show i + 8 * r < 16 by omega), Bool.true_and, show i + 8 * (2 * j + r) = i + 8 * r + 16 * j by omega]
  · simp [hi]
theorem lane_bytes {j : Nat} : lane 8 (2 * j) v = lane 16 j v % 256 ∧ lane 8 (2 * j + 1) v = lane 16 j v / 256 := by
  have := lane_lt (w := 16) (l := j) (v := v)
  rw [← Nat.add_zero (2 * j), lane_half (by omega), Nat.add_zero, lane_half (by omega)]
  generalize lane 16 j v = x at *
  simp only [lane]; omega
theorem lane_and : lane w l (a &&& b) = lane w l a &&& lane w l b := by rw [lane, Nat.and_div_two_pow, Nat.and_mod_two_pow]; rfl
theorem lane_or : lane w l (a ||| b) = lane w l a ||| lane w l b := by rw [lane, Nat.or_div_two_pow, Nat.or_mod_two_pow]; rfl
theorem lane_xor : lane w l (a ^^^ b) = lane w l a ^^^ lane w l b := by rw [lane, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]; rfl
/-- A bitwise operation on two lanes of 64 bits, read in shorter lanes. -/
theorem lane_bits {f : Nat → Nat → Nat} (hf : ∀ w l a b, lane w l (f a b) = f (lane w l a) (lane w l b))
    (lt : ∀ a b, a < 2 ^ 64 → b < 2 ^ 64 → f a b < 2 ^ 64) (h : w * k = 64) (hl : l < k * 2) :
    lane w l (lanes f 64 2 a b) = f (lane w l a) (lane w l b) := by
  have p : 0 < k := Nat.pos_of_ne_zero fun e => by rw [e] at h; cases h
  rw [← Nat.div_add_mod l k, ← lane_sub h (Nat.mod_lt _ p), ← lane_sub h (Nat.mod_lt _ p), ← lane_sub h (Nat.mod_lt _ p),
    lane_lanes (fun _ _ => lt _ _ lane_lt lane_lt) (Nat.div_lt_of_lt_mul hl), hf]

/-- The sum of f 0 to f (k - 1). -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo f k + f k
theorem sumTo_zero : sumTo (fun _ => 0) k = 0 := by induction k <;> simp [sumTo, *]
theorem sumTo_congr {f g : Nat → Nat} (h : ∀ j < k, f j = g j) : sumTo f k = sumTo g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumTo, sumTo, h k (by omega), ih fun j hj => h j (by omega)]
theorem mod_cancel {B x y c : Nat} (h : (x + c) % B = (y + c) % B) : x % B = y % B := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simpa using h
  · have e : ∀ z, (z + c + (B - c % B)) % B = z % B := fun z => by
      have := Nat.mod_lt c hB
      have := Nat.div_add_mod c B
      rw [show z + c + (B - c % B) = z + B * (c / B + 1) by rw [Nat.mul_succ]; omega, Nat.add_mul_mod_self_left]
    rw [← e x, ← e y, Nat.add_mod, h, ← Nat.add_mod]
/-- Each round adds to the sum what its lane gains. -/
theorem telescope {B : Nat} {f a a' : Nat → Nat} (h : ∀ j < k, (f (j + 1) + a j) % B = (f j + a' j) % B) :
    (f k + sumTo a k) % B = (f 0 + sumTo a' k) % B := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have i := ih fun j hj => h j (by omega)
    have e := h k (by omega)
    rw [sumTo, sumTo, show f (k + 1) + (sumTo a k + a k) = (f (k + 1) + a k) + sumTo a k by omega, Nat.add_mod, e, ← Nat.add_mod,
      show f k + a' k + sumTo a k = (f k + sumTo a k) + a' k by omega, Nat.add_mod, i, ← Nat.add_mod, Nat.add_assoc]

end Small.Vec
