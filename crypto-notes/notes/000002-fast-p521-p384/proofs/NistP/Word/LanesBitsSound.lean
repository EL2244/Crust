import NistP.Word.Lanes
/-! # Numbers made of lanes -/
namespace NistP.Word.Lanes

@[simp] theorem force_eq {α : Type} (a : Nat) (k : Nat → α) : force a k = k a := rfl

/-- The sum of the numbers `f c` at the places `w c`. -/
def up (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + 2 ^ w * up w n fun c => f (c + 1)

theorem up_congr {w} : ∀ {n f g}, (∀ c, c < n → f c = g c) → up w n f = up w n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    rw [up, up, h 0 (by omega), up_congr (f := fun c => f (c + 1)) (g := fun c => g (c + 1)) fun c hc => h _ (by omega)]

theorem testBit_up {w} : ∀ {n f c r}, (∀ c, c < n → f c < 2 ^ w) → r < w →
    (up w n f).testBit (w * c + r) = (decide (c < n) && (f c).testBit r)
  | 0, _, _, _, _, _ => by simp [up]
  | n + 1, f, 0, r, h, hr => by
    rw [up, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (h 0 (by omega))]; simp [hr]
  | n + 1, f, c + 1, r, h, hr => by
    rw [up, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (h 0 (by omega)), if_neg (by rw [Nat.mul_succ]; omega),
      show w * (c + 1) + r - w = w * c + r by rw [Nat.mul_succ]; omega, testBit_up (fun c hc => h _ (by omega)) hr]
    simp

theorem rep_up (w) : ∀ n, rep w n = up w n fun _ => 1
  | 0 => rfl
  | n + 1 => by rw [rep, up, rep_up w n]

theorem up_mul (w k) : ∀ n f, up w n f * k = up w n fun c => f c * k
  | 0, _ => by simp [up]
  | n + 1, f => by rw [up, up, Nat.add_mul, Nat.mul_assoc, up_mul w k n]

theorem up_add (w) : ∀ n f g, up w n f + up w n g = up w n fun c => f c + g c
  | 0, _, _ => rfl
  | n + 1, f, g => by rw [up, up, up, ← up_add w n, Nat.mul_add]; omega

theorem up_sub (w n f g) (h : ∀ c, c < n → g c ≤ f c) : up w n f - up w n g = up w n fun c => f c - g c := by
  rw [show up w n f = up w n (fun c => f c - g c) + up w n g by
    rw [up_add]; exact up_congr fun c hc => by have := h c hc; omega]
  exact Nat.add_sub_cancel ..

theorem mul_rep (k w n) : k * rep w n = up w n fun _ => k := by
  rw [rep_up, Nat.mul_comm, up_mul]; simp

theorem split_pos {w} (hw : 0 < w) (q : Nat) : ∃ c r, r < w ∧ q = w * c + r :=
  ⟨q / w, q % w, Nat.mod_lt _ hw, (Nat.div_add_mod q w).symm⟩

theorem mask_up {w k n} (hw : 0 < w) (hk : k < 2 ^ w) (X : Nat) :
    X &&& k * rep w n = up w n fun c => (X >>> (w * c)) &&& k := by
  apply Nat.eq_of_testBit_eq
  intro q
  obtain ⟨c, r, hr, rfl⟩ := split_pos hw q
  rw [Nat.testBit_and, mul_rep, testBit_up (fun _ _ => hk) hr,
    testBit_up (fun _ _ => Nat.lt_of_le_of_lt Nat.and_le_right hk) hr, Nat.testBit_and, Nat.testBit_shiftRight]
  cases decide (c < n) <;> simp

theorem rep_add (w m) : ∀ P, rep w (P + m) = rep w P + 2 ^ (w * P) * rep w m
  | 0 => by simp [rep]
  | P + 1 => by
    rw [Nat.add_right_comm, rep, rep, rep_add w m P, Nat.mul_add, Nat.mul_succ, Nat.pow_add, ← Nat.mul_assoc,
      Nat.mul_comm (2 ^ w) (2 ^ (w * P))]; omega

theorem rep_mul (w P) : ∀ n, rep w P * rep (w * P) n = rep w (P * n)
  | 0 => rfl
  | n + 1 => by
    rw [rep, Nat.mul_succ, Nat.add_comm (P * n), rep_add, ← rep_mul w P n, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]

theorem up_lt {w} : ∀ {n f}, (∀ c, c < n → f c < 2 ^ w) → up w n f < 2 ^ (w * n)
  | 0, _, _ => by simp [up]
  | n + 1, f, h => by
    have a := h 0 (by omega)
    have b := up_lt (w := w) (n := n) (f := fun c => f (c + 1)) fun c hc => h _ (by omega)
    rw [up, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (w * n))]
    calc _ < 2 ^ w * (_ + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ b

theorem testBit_pack {w f c r} (hr : r < w) : ∀ {n}, (pack w f n).testBit (w * c + r) = (decide (c < n) && (f c).testBit r)
  | 0 => by simp [pack]
  | n + 1 => by
    rw [pack, force_eq, Nat.testBit_or, testBit_pack hr, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
    rcases Nat.lt_trichotomy c n with h | rfl | h
    · have : w * (c + 1) ≤ w * n := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this
      simp [h, show ¬ w * n ≤ w * c + r by omega, show c < n + 1 by omega]
    · simp [hr]
    · have : w * (n + 1) ≤ w * c := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this
      simp [show ¬ c < n by omega, show ¬ c < n + 1 by omega, show ¬ w * c + r - w * n < w by omega]

theorem ones_bit (i : Nat) : ones.testBit i = decide (i < 64) := Nat.testBit_two_pow_sub_one 64 i

structure Shape.Ok (S : Shape) : Prop where
  w : S.w = 64 * (S.K + 3)
  starts : S.starts = rep S.w S.n
  planes : S.planes = rep 64 (S.K + 3)
  words : S.words = S.planes * S.starts
  full : S.full = 2 ^ S.w - 1
  first : S.first = ones * S.starts

theorem Shape.of_ok (K n : Nat) : (Shape.of K n).Ok := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace Shape.Ok
variable {S : Shape} (h : S.Ok) {c : Nat} (hc : c < S.n)
include h

theorem pos : 0 < S.w := by rw [h.w]; omega
theorem small {k : Nat} (hk : k < 2 ^ 128) : k < 2 ^ S.w :=
  Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by rw [h.w]; omega))

theorem masked {k : Nat} (hk : k < 2 ^ 128) (X : Nat) :
    X &&& k * S.starts = up S.w S.n fun c => (X >>> (S.w * c)) &&& k := by
  rw [h.starts, mask_up h.pos (h.small hk)]

include hc

theorem const_bit {v r} (hv : v < 2 ^ S.w) (hr : r < S.w) : (v * S.starts).testBit (S.w * c + r) = v.testBit r := by
  rw [h.starts, mul_rep, testBit_up (fun _ _ => hv) hr]; simp [hc]

theorem first_bit {r} (hr : r < S.w) : S.first.testBit (S.w * c + r) = decide (r < 64) := by
  rw [h.first, h.const_bit hc (h.small (by decide)) hr, ones_bit]

theorem starts_bit {r} (hr : r < S.w) : S.starts.testBit (S.w * c + r) = decide (r = 0) := by
  have := h.const_bit hc (v := 1) (h.small (by decide)) hr
  rw [Nat.one_mul] at this
  rw [this]; cases r <;> simp [Nat.testBit_succ]

/-- What lies in plane 0, moved to plane 1. -/
theorem second_bit {k Y r} (hk : k < 2 ^ 64) (hr : r < S.w) : ((Y &&& k * S.starts) <<< 64).testBit (S.w * c + r) =
    (decide (64 ≤ r) && (Y.testBit (S.w * c + (r - 64)) && k.testBit (r - 64))) := by
  have w := h.w
  rw [Nat.testBit_shiftLeft, Nat.testBit_and]
  by_cases e : 64 ≤ r
  · rw [show S.w * c + r - 64 = S.w * c + (r - 64) by omega,
      h.const_bit hc (h.small (Nat.lt_trans hk (by decide))) (by omega)]
    simp [e, show 64 ≤ S.w * c + r by omega]
  · cases c with
    | zero => simp [e]
    | succ c =>
      rw [show S.w * (c + 1) + r - 64 = S.w * c + (S.w + r - 64) by rw [Nat.mul_succ]; omega,
        h.const_bit (by omega) (h.small (Nat.lt_trans hk (by decide))) (by omega),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [e]

theorem choose_bit {b Y Z r} (hr : r < S.w) : (S.choose b Y Z).testBit (S.w * c + r) =
    bif b.testBit (S.w * c) then Y.testBit (S.w * c + r) else Z.testBit (S.w * c + r) := by
  have m : ((b &&& S.starts) * S.full).testBit (S.w * c + r) = b.testBit (S.w * c) := by
    have := h.masked (k := 1) (by decide) b
    rw [Nat.one_mul] at this
    rw [this, up_mul, testBit_up (fun c _ => ?_) hr, h.full, Nat.and_one_is_mod]
    · have e : b.testBit (S.w * c) = decide ((b >>> (S.w * c)) % 2 = 1) := by
        rw [← Nat.testBit_zero, Nat.testBit_shiftRight]; rfl
      rw [e]
      rcases Nat.mod_two_eq_zero_or_one (b >>> (S.w * c)) with t | t <;> simp [t, hc, hr]
    · have : (b >>> (S.w * c) &&& 1) ≤ 1 := Nat.and_le_right
      have := Nat.mul_le_mul_right S.full this
      have := Nat.two_pow_pos S.w
      rw [h.full] at *; omega
  simp only [Shape.choose, force_eq, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, m]
  cases b.testBit (S.w * c) <;> simp

theorem spread_bit {m p i} (hp : p < S.K + 3) (hi : i < 64) :
    (S.spread m).testBit (S.w * c + (64 * p + i)) = m.testBit (S.w * c + i) := by
  have lt : ∀ a, a &&& ones < 2 ^ 64 := fun a => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [Shape.spread, h.first, h.masked (by decide), up_mul, testBit_up (fun c _ => ?_) (by rw [h.w]; omega), h.planes,
    mul_rep, testBit_up (fun _ _ => lt _) hi]
  · simp [hc, hp, hi, ones_bit, Nat.testBit_shiftRight]
  · rw [h.planes, mul_rep, h.w]; exact up_lt fun _ _ => lt _

theorem move_bit {X lo len off p i} (hl : len + off ≤ 64) (hp : p < S.K + 3) (hi : i < 64) :
    (S.move X lo len off).testBit (S.w * c + (64 * p + i)) =
      (decide (off ≤ i) && decide (i - off < len) && X.testBit (S.w * c + (64 * p + (lo + (i - off))))) := by
  have k : 2 ^ len - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show len ≤ 64 by omega)
    have := Nat.two_pow_pos len; omega
  have W : S.words = rep 64 ((S.K + 3) * S.n) := by rw [h.words, h.planes, h.starts, h.w, rep_mul]
  have J : (S.K + 3) * c + p < (S.K + 3) * S.n := by
    have := Nat.mul_le_mul_left (S.K + 3) (show c + 1 ≤ S.n from hc)
    rw [Nat.mul_succ] at this; omega
  have E : S.w * c = 64 * ((S.K + 3) * c) := by rw [h.w, Nat.mul_assoc]
  rw [Shape.move, Nat.testBit_shiftLeft, Nat.testBit_and, W, mul_rep, Nat.testBit_shiftRight, E]
  generalize (S.K + 3) * c = j at J ⊢
  by_cases e : off ≤ i
  · rw [show 64 * j + (64 * p + i) - off = 64 * (j + p) + (i - off) by omega, testBit_up (fun _ _ => k) (by omega),
      Nat.testBit_two_pow_sub_one, show lo + (64 * (j + p) + (i - off)) = 64 * j + (64 * p + (lo + (i - off))) by omega]
    simp [e, J, show off ≤ 64 * j + (64 * p + i) by omega, Bool.and_comm]
  · by_cases z : j + p = 0
    · simp [e, show ¬ off ≤ 64 * j + (64 * p + i) by omega]
    · rw [show 64 * j + (64 * p + i) - off = 64 * (j + p - 1) + (64 + i - off) by omega,
        testBit_up (fun _ _ => k) (by omega), Nat.testBit_two_pow_sub_one]
      simp [e, show ¬ 64 + i - off < len by omega]

end Shape.Ok

theorem lane_bit (S : Shape) (X c r : Nat) : (S.lane X c).testBit r = (decide (r < S.w) && X.testBit (S.w * c + r)) := by
  rw [Shape.lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

end NistP.Word.Lanes
