import NistP.Small.Extra.Half
import NistP.Small.ApiReal
/-! # check_claim and verify_even: what they promise, and the steps on numbers and points -/
namespace NistP.Small
open NistP.SmallBase
set_option exponentiation.threshold 600
variable {C : Curve}

/-- The points A and R are on the curve, s and h are below n, and [s]G = R + [h]A. -/
def Claim (C : Curve) (ax ay rx ry s h : Bytes) : Prop :=
  ∃ A R, Names C ax ay A ∧ Names C rx ry R ∧ beNat s < C.n ∧ beNat h < C.n ∧ (beNat s : C.S) • C.G = R + (beNat h : C.S) • A

namespace Half

/-- or_at -/
def orAt (x k y : ℕ) : ℕ := (x ||| y <<< k) % 2 ^ 576

theorem orAt_above {x k y : ℕ} (hx : x < 2 ^ k) (h : x + 2 ^ k * y < 2 ^ 576) : orAt x k y = x + 2 ^ k * y := by
  rw [orAt, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [mul_comm, add_comm]; exact h), mul_comm, add_comm]

/-- The words of b, put above a one after the other -/
theorem orAt_words {a b h : ℕ} (ha : a < 2 ^ h) (room : a + 2 ^ h * b < 2 ^ 576) : ∀ m, (List.range m).foldl (fun x i => orAt x (h + 64 * i) (b / 2 ^ (64 * i) % 2 ^ 64)) a = a + 2 ^ h * (b % 2 ^ (64 * m))
  | 0 => by simp [Nat.mod_one]
  | m + 1 => by
    have e : b % 2 ^ (64 * (m + 1)) = b % 2 ^ (64 * m) + 2 ^ (64 * m) * (b / 2 ^ (64 * m) % 2 ^ 64) := by rw [mul_add, mul_one, pow_add, Nat.mod_mul]
    have lt := Nat.mod_lt b (Nat.two_pow_pos (64 * m))
    have le := Nat.mul_le_mul_left (2 ^ h) (Nat.mod_le b (2 ^ (64 * (m + 1))))
    rw [List.range_succ, List.foldl_append, orAt_words ha room m, List.foldl_cons, List.foldl_nil, orAt_above, e] <;> rw [pow_add]
    · ring
    · nlinarith [Nat.mul_le_mul_left (2 ^ h) (Nat.succ_le_of_lt lt)]
    · rw [e] at le; nlinarith

/-- Two products of Montgomery's, the first by R² -/
theorem twice_mul {R : C.S} (hR : R ≠ 0) {rr : ℕ} (e : (rr : C.S) = R * R) (a b : ℕ) : ((a : C.S) * (((b : C.S) * rr / R).val : ℕ) / R).val = a * b % C.n := by
  rw [ZMod.natCast_zmod_val, e, ← ZMod.val_natCast, Nat.cast_mul]; congr 1; field_simp

theorem halved {R : C.S} (hR : R ≠ 0) {half : ℕ} (e : 2 * (half : C.S) = R) (a : ℕ) : 2 * ((((a : C.S) * half / R).val : ℕ) : C.S) = a := by
  rw [ZMod.natCast_zmod_val, ← e]; have : (half : C.S) ≠ 0 := fun z => hR (by rw [← e, z, mul_zero]); have := two_S (C := C); field_simp

theorem minus_zero {x} (hn : C.n < 2 ^ 576) (hx : x < C.n) : minus C.n 0 x < C.n ∧ (minus C.n 0 x : C.S) = -x := by
  have := turned_cast (v := 2 ^ 576 - 1) hn hx (by norm_num) x (by simp [size, sub])
  simpa [turned, signed] using this

/-- STATUS: with half of s and half of −h, the claim is the equation that half_size decides. -/
theorem claim_iff {ax ay rx ry s h : Bytes} {A R : C.Point} (a : Names C ax ay A) (r : Names C rx ry R) (hs : beNat s < C.n) (hh : beNat h < C.n) {k₁ k₂ : ℕ}
    (e₁ : 2 * (k₁ : C.S) = beNat s) (e₂ : 2 * (k₂ : C.S) = -beNat h) : Claim C ax ay rx ry s h ↔ (2 * k₁ : C.S) • C.G + (2 * k₂ : C.S) • A = R := by
  rw [e₁, e₂, neg_smul, ← sub_eq_add_neg, sub_eq_iff_eq_add]
  exact ⟨fun ⟨_, _, a', r', _, _, e⟩ => a'.2.2.point_eq a.2.2 ▸ r'.2.2.point_eq r.2.2 ▸ e, fun e => ⟨A, R, a, r, hs, hh, e⟩⟩

/-- STATUS: if the sum of a verification is a point whose x is r, the signature is valid. -/
theorem valid_of_lift {Q R : C.Point} {e r σ k₁ k₂ : ℕ} (r0 : 0 < r) (r1 : r < C.n) (s0 : 0 < σ) (s1 : σ < C.n) (h : Halves C e r σ k₁ k₂) {y : C.F} (l : IsAff R (r : C.F) y)
    (z : (2 * k₁ : C.S) • C.G + (2 * k₂ : C.S) • Q = R) : C.EcdsaValid Q e r σ :=
  (matches_iff r0 r1 s0 s1 h (X := r) (ZZ := 1) (fun _ => ⟨_, _, z ▸ l, (mul_one _).symm⟩) one_ne_zero).2 (.inl (by simp))

theorem room (k : C.bits = 384 ∨ C.bits = 521) : Room C ((C.bits + 5) / 6) := by
  have a := C.n_lower; have b := C.n_lt_p.trans C.p_upper
  rcases k with k | k <;> rw [k] at a b ⊢ <;> exact ⟨by decide, le_trans (by norm_num) a.le, by decide, b.trans (by norm_num)⟩

theorem at_G : At C C.gx C.gy C.G := ⟨C.gx_lt, C.gy_lt, C.G_isAff⟩

/-- STATUS: witness: short_pair accepts pairs of both signs and with each point as the target. -/
theorem short_met : Short P384.n 192 5 1 5 ∧ Short P384.n 192 5 (2 ^ 576 - 1) (P384.n - 5) ∧ Short P384.n 192 6 3 2 ∧ Short P521.n 261 1 (2 ^ 576 - 2) ((P521.n - 1) / 2) ∧
    ¬ Short P384.n 192 6 2 3 ∧ ¬ Short P384.n 192 5 1 6 := by decide +kernel

end Half
end NistP.Small
