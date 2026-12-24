import NistP.Edge.Sponge.Model
/-!
# Words and bytes of the state

The Rust example keeps the state as 25 words and xors bytes into them by shifts.  In memory, which is bytes,
least significant first, this is a xor of the bytes into their places.  Lemmas by place, for the steps of absorb, finish
and squeeze.
-/
namespace NistP.Edge.Sponge
open NistP.Hash

/-- Byte `i` of `n`, from the least significant. -/
def byte (n i : Nat) : UInt8 := UInt8.ofNat (n >>> (8 * i))

/-- The `n` lowest bytes of `x`, least significant first: what a store of an `n`-byte integer writes. -/
def enc (n x : Nat) : Bytes := (List.range n).map (byte x)

/-- `u` in place of the bytes of `s` from `o` on. -/
def splice {α : Type} (s : List α) (o : Nat) (u : List α) : List α := s.take o ++ u ++ s.drop (o + u.length)

/-- `t` xored into `s` from `i` on. -/
def mixAt (s : Bytes) (i : Nat) (t : Bytes) : Bytes := s.take i ++ mix (s.drop i) t

/-- The `n` bytes of `s` from `o` on. -/
def window {α : Type} (s : List α) (o n : Nat) : List α := (s.drop o).take n

@[simp] theorem length_enc (n x : Nat) : (enc n x).length = n := by simp [enc]
@[simp] theorem length_mixAt (s : Bytes) (i : Nat) (t : Bytes) : (mixAt s i t).length = s.length := by
  simp [mixAt]; omega
theorem length_splice {α : Type} (s : List α) (o : Nat) (u : List α) (h : o + u.length ≤ s.length) :
    (splice s o u).length = s.length := by simp [splice]; omega

theorem getElem?_enc (n x i : Nat) : (enc n x)[i]? = if i < n then some (byte x i) else none := by
  simp only [enc, List.getElem?_map]
  by_cases h : i < n
  · simp only [h, ↓reduceIte]; rw [List.getElem?_eq_getElem (by simpa using h)]; simp
  · simp only [h, ↓reduceIte]; rw [List.getElem?_eq_none (by simpa using h)]; rfl

theorem getElem?_mix : ∀ (s t : Bytes) (i : Nat), (mix s t)[i]? = s[i]?.map (· ^^^ t.getD i 0)
  | [], _, _ => by simp
  | a :: s, [], i => by simp
  | a :: s, b :: t, 0 => by simp [mix]
  | a :: s, b :: t, i + 1 => by simp [mix, getElem?_mix s t i]

theorem getElem?_mixAt (s t : Bytes) (i j : Nat) :
    (mixAt s i t)[j]? = s[j]?.map (· ^^^ if i ≤ j then t.getD (j - i) 0 else 0) := by
  unfold mixAt
  by_cases h2 : j < (s.take i).length
  · rw [List.getElem?_append_left h2, List.getElem?_take]
    simp only [List.length_take] at h2
    simp [show j < i by omega, show ¬ i ≤ j by omega]
  · rw [List.getElem?_append_right (by omega), getElem?_mix, List.getElem?_drop]
    simp only [List.length_take] at h2 ⊢
    by_cases hi : i ≤ s.length
    · rw [Nat.min_eq_left hi] at h2 ⊢
      rw [show i + (j - i) = j by omega]
      simp [show i ≤ j by omega]
    · rw [Nat.min_eq_right (by omega)] at h2 ⊢
      rw [List.getElem?_eq_none (l := s) (by omega), List.getElem?_eq_none (l := s) (by omega)]; rfl

theorem getElem?_splice {α : Type} (s u : List α) (o j : Nat) (h : o ≤ s.length) :
    (splice s o u)[j]? = if j < o then s[j]? else if j < o + u.length then u[j - o]? else s[j]? := by
  simp only [splice, List.getElem?_append, List.length_append, List.length_take, Nat.min_eq_left h, List.getElem?_take,
    List.getElem?_drop]
  by_cases h1 : j < o
  · simp [h1, show j < o + u.length by omega]
  · by_cases h2 : j < o + u.length
    · simp [h1, h2]
    · simp [h1, h2]; congr 1; omega

theorem getElem?_xorAt (s : Bytes) (i : Nat) (b : UInt8) (j : Nat) :
    (xorAt s i b)[j]? = s[j]?.map (· ^^^ if j = i then b else 0) := by
  simp only [xorAt, List.getElem?_set]
  by_cases e : i = j
  · subst e
    by_cases h : i < s.length
    · simp [h, List.getD_eq_getElem?_getD]
    · simp [h]
  · simp [e, Ne.symm e]

theorem getElem?_window {α : Type} (s : List α) (o n j : Nat) : (window s o n)[j]? = if j < n then s[o + j]? else none := by
  simp only [window, List.getElem?_take, List.getElem?_drop]

/-! ## Bytes of numbers -/

theorem byte_xor (a b i : Nat) : byte (a ^^^ b) i = byte a i ^^^ byte b i := by
  simp only [byte, Nat.shiftRight_xor_distrib, UInt8.ofNat_xor]

theorem byte_le : ∀ (l : Bytes) (i : Nat), byte (le l) i = l.getD i 0
  | [], i => by simp [byte]
  | b :: l, 0 => by
    simp only [byte, le_cons, Nat.mul_zero, Nat.shiftRight_zero, List.getD_cons_zero]
    apply UInt8.toNat.inj; simp
  | b :: l, i + 1 => by
    rw [List.getD_cons_succ, ← byte_le l i, le_cons]
    simp only [byte]
    rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.shiftRight_add]
    congr 2
    rw [Nat.shiftRight_eq_div_pow]; have := b.toNat_lt; omega

theorem byte_mul (n k i : Nat) : byte (n * 256 ^ k) i = if k ≤ i then byte n (i - k) else 0 := by
  simp only [byte]
  split
  · rename_i h
    congr 1
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show 8 * i = 8 * k + 8 * (i - k) by omega, Nat.pow_add,
      ← Nat.div_div_eq_div_mul, show 2 ^ (8 * k) = 256 ^ k by rw [Nat.pow_mul], Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (by simp))]
  · rename_i h
    apply UInt8.toNat.inj
    simp only [UInt8.toNat_ofNat', UInt8.toNat_zero, Nat.shiftRight_eq_div_pow]
    have e : 256 ^ k = 2 ^ (8 * i) * 2 ^ 8 * 2 ^ (8 * (k - i - 1)) := by
      rw [← Nat.pow_add, ← Nat.pow_add, show 8 * i + 8 + 8 * (k - i - 1) = 8 * k by omega, Nat.pow_mul]
    rw [e, show n * (2 ^ (8 * i) * 2 ^ 8 * 2 ^ (8 * (k - i - 1))) = (n * 2 ^ (8 * (k - i - 1))) * 2 ^ 8 * 2 ^ (8 * i) by
      rw [Nat.mul_comm (2 ^ (8 * i)) (2 ^ 8), Nat.mul_assoc (2 ^ 8), Nat.mul_comm (2 ^ (8 * i)), ← Nat.mul_assoc, ← Nat.mul_assoc,
        Nat.mul_assoc n, Nat.mul_comm (2 ^ 8), ← Nat.mul_assoc], Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (by simp))]
    exact Nat.mul_mod_left _ _

theorem byte_mod (n m i : Nat) (h : i < m) : byte (n % 256 ^ m) i = byte n i := by
  simp only [byte]
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  rw [show 256 ^ m = 2 ^ (8 * i) * 2 ^ (8 * (m - i)) by rw [← Nat.pow_add, show 8 * i + 8 * (m - i) = 8 * m by omega, Nat.pow_mul],
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact Nat.pow_dvd_pow 2 (by omega)

theorem byte_div (n k i : Nat) : byte (n / 256 ^ k) i = byte n (i + k) := by
  simp only [byte, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  congr 2
  rw [show 256 ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul], ← Nat.pow_add]; congr 1; omega

theorem byte_lt (n i : Nat) (h : n < 256 ^ i) : byte n i = 0 := by
  simp only [byte, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_eq_of_lt (by rw [Nat.pow_mul]; exact h)]; rfl

/-! ## Numbers of bytes -/

theorem le_append (a b : Bytes) : le (a ++ b) = le a + 256 ^ a.length * le b := by
  simp only [le, List.reverse_append, beNat_append, List.length_reverse]
  rw [Nat.add_comm, Nat.mul_comm]

theorem le_enc (n x : Nat) : le (enc n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [enc, le, Nat.mod_one]
  | succ n ih =>
    have e : enc (n + 1) x = UInt8.ofNat x :: enc n (x >>> 8) := by
      simp only [enc, List.range_succ_eq_map, List.map_cons, List.map_map, byte, Nat.mul_zero, Nat.shiftRight_zero,
        List.cons.injEq, true_and]
      apply List.map_congr_left; intro i _
      simp only [Function.comp, byte]
      rw [show 8 * i.succ = 8 + 8 * i by omega, Nat.shiftRight_add]
    rw [e, le_cons, ih, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, show 256 ^ (n + 1) = 256 * 256 ^ n from Nat.pow_succ',
      show (2 : Nat) ^ 8 = 256 from rfl, Nat.mod_mul]

theorem le_inj {a b : Bytes} (hl : a.length = b.length) (h : le a = le b) : a = b := by
  have := beNat_inj (as := a.reverse) (bs := b.reverse) (by simp [hl]) h
  simpa using congrArg List.reverse this

theorem enc_le (l : Bytes) : enc l.length (le l) = l :=
  le_inj (by simp) (by rw [le_enc, Nat.mod_eq_of_lt (le_lt l)])

theorem le_zeros (k : Nat) (w : Bytes) : le (zeros k ++ w) = le w * 256 ^ k := by
  have : le (zeros k) = 0 := by rw [le, zeros, List.reverse_replicate]; exact beNat_zeros k
  rw [le_append, length_zeros, this, Nat.zero_add, Nat.mul_comm]

/-! ## Xor by place -/

theorem getD_eq (l : Bytes) (i : Nat) : l.getD i 0 = (l[i]?).getD 0 := by simp [List.getD_eq_getElem?_getD]

theorem mixAt_append (s t u : Bytes) (o : Nat) : mixAt s o (t ++ u) = mixAt (mixAt s o t) (o + t.length) u := by
  apply List.ext_getElem?; intro j
  simp only [getElem?_mixAt]
  cases s[j]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.some.injEq, UInt8.xor_assoc]
    congr 1
    simp only [getD_eq, List.getElem?_append]
    by_cases h1 : o ≤ j
    · by_cases h2 : o + t.length ≤ j
      · simp [h1, h2, show ¬ j - o < t.length by omega, show j - o - t.length = j - (o + t.length) by omega]
      · simp [h1, h2, show j - o < t.length by omega]
    · simp [h1, show ¬ o + t.length ≤ j by omega]

theorem zeros_getD (k i : Nat) : (zeros k).getD i 0 = 0 := by
  simp only [zeros, getD_eq, List.getElem?_replicate]; split <;> rfl

theorem mixAt_zeros_left (s t : Bytes) (o k : Nat) : mixAt s o (zeros k ++ t) = mixAt s (o + k) t := by
  rw [mixAt_append]
  apply List.ext_getElem?; intro j
  simp only [getElem?_mixAt, length_zeros]
  cases s[j]? with
  | none => rfl
  | some x => simp only [Option.map_some, zeros_getD, ite_self, UInt8.xor_zero]

theorem mixAt_zeros_right (s t : Bytes) (o k : Nat) : mixAt s o (t ++ zeros k) = mixAt s o t := by
  rw [mixAt_append]
  apply List.ext_getElem?; intro j
  simp only [getElem?_mixAt]
  cases s[j]? with
  | none => rfl
  | some x => simp only [Option.map_some, zeros_getD, ite_self, UInt8.xor_zero]

theorem xorAt_eq (s : Bytes) (i : Nat) (b : UInt8) : xorAt s i b = mixAt s i [b] := by
  apply List.ext_getElem?; intro j
  simp only [getElem?_xorAt, getElem?_mixAt]
  cases s[j]? with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Option.some.injEq]
    congr 1
    by_cases h : j = i
    · subst h; simp
    · by_cases h2 : i ≤ j
      · simp [h, h2, show j - i ≠ 0 by omega]
      · simp [h, h2]

theorem window_bytes (s : Bytes) (o i : Nat) (hi : i < 8) : byte (le (window s o 8)) i = s.getD (o + i) 0 := by
  rw [byte_le, getD_eq, getD_eq, getElem?_window]; simp [hi]

/-- A word xored into the state in memory is its bytes xored into their places. -/
theorem splice_word (s : Bytes) (o y : Nat) (hs : o + 8 ≤ s.length) :
    splice s o (enc 8 (le (window s o 8) ^^^ y)) = mixAt s o (enc 8 y) := by
  apply List.ext_getElem?; intro j
  rw [getElem?_splice _ _ _ _ (by omega), getElem?_mixAt, length_enc]
  by_cases h1 : j < o
  · simp [h1, show ¬ o ≤ j by omega]
  · by_cases h2 : j < o + 8
    · simp only [h1, h2, ↓reduceIte]
      rw [getElem?_enc]
      simp only [show j - o < 8 by omega, ↓reduceIte]
      rw [ List.getElem?_eq_getElem (by omega)]
      simp only [Option.map_some, Option.some.injEq, byte_xor, show o ≤ j from Nat.le_of_not_lt h1, ite_true,
        window_bytes _ _ _ (show j - o < 8 by omega), show o + (j - o) = j by omega, getD_eq, List.getElem?_eq_getElem (by omega : j < s.length)]
      rw [List.getElem?_eq_getElem (by simp; omega)]; simp [enc]
    · simp only [h1, h2, ↓reduceIte]
      cases s[j]? with
      | none => rfl
      | some x => simp [show o ≤ j by omega, show ¬ j - o < 8 by omega]

end NistP.Edge.Sponge
