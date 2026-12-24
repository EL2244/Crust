import NistP.Vartime.Lattice.Share
import NistP.Vartime.EvenNever
/-! # The proposals of the lattice reduction and `ecdsaVerifyEven` -/
set_option exponentiation.threshold 600

namespace NistP.Vartime
open Curve Shell Api ByteGame Models Models.Vartime

/-- With a uniform digest of `l` bytes, key and nonce, and a signer who makes the y-coordinate even, the model of `ecdsaVerifyEven` with
the sum `g` and the proposals `hint` needs the complete sum with probability at most `ε`. -/
def RareEvenWith {C : Curve} (g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C) (hint : C.S → Hint) (l : ℕ) (ε : ℝ) : Prop :=
  ∀ sh : Shell C, pr (fun x : Signing C l => ∃ rs slow, x.even.Gives rs ∧
    sh.ecdsaVerifyWith (guessEven slow (halfBits C.toParams) g (fun s e => plainSetup (hint e) s e) (rs.take C.bytes)) rs
      (C.encodeXY (pub x.2.1)) x.e ≠ .ok) ≤ ε

theorem RareEven.found {C : Curve} {g} {fits : Hint → Prop} {k l j : ℕ} (H : RareEven (C := C) g plainSetup (fun x => fits x ∧ x.Lowest 16) l (1 / 2 ^ j))
    {hint : C.S → Hint} (h : ∀ e : C.S, (hint e).Found C k e.val) (hf : ∀ e, fits (hint e)) (hj : 2 ^ 33 * 2 ^ j < C.n) :
    RareEvenWith g hint l (2 / 2 ^ j) := fun sh => by
  obtain ⟨W, h1, h2⟩ := exists_tiny (C := C) 16
  have good (e : C.S) : (hint e).Good e := by have := (h e).1; rwa [ZMod.natCast_zmod_val] at this
  refine (H.total sh hint W fun e he => ⟨good e, hf e, (h e).2.2.2.2.2.2, h2 e he _ (good e)⟩).trans ?_
  have w : (W.card : ℝ) ≤ 2 ^ 33 := by exact_mod_cast h1
  have n : (2 : ℝ) ^ 33 * 2 ^ j + 1 ≤ C.n := by exact_mod_cast hj
  have p : (0 : ℝ) < 2 ^ j := by positivity
  have : (W.card : ℝ) / (C.n - 1) ≤ 1 / 2 ^ j := by
    rw [div_le_div_iff₀ (by nlinarith) p]; nlinarith
  rw [show (2 : ℝ) / 2 ^ j = 1 / 2 ^ j + 1 / 2 ^ j by ring]
  linarith

/-- STATUS: P-384, the formulas of `makePortable` with right constant tables: with proposals as `Hint.Found` says, uniform keys, nonces and digests of at least 48 bytes, and a signer who
makes the y-coordinate even, the model of `ecdsaVerifyEven` needs the complete sum with probability at most `2^-189`. -/
theorem p384Portable_found_even {g₄ h₄} (hc : Constants (C := P384) 192 128 128 g₄ h₄) (hint : P384.S → Hint) (h : ∀ e : P384.S, (hint e).Found P384 192 e.val) {l : ℕ} (hl : 48 ≤ l) :
    RareEvenWith (tableSummer (makePortable_ok (C := P384) (mul_inv_cancel₀ P384.two_ne_zero_F)) hc false true 120 384
      (recode [6, 6, 9, 9])).sum4 hint l (2 / 2 ^ 190) :=
  ((p384Portable_rare two384_tables.choose_spec.choose_spec hc).2 l hl).2.2.1.found h (fun e => found_short384 (h e)) (by decide +kernel)

/-- STATUS: P-521, the formulas of `makePortable` with right constant tables: the same with digests of at least 64 bytes and `2^-256`. -/
theorem p521Portable_found_even {g₄ h₄} (hc : Constants (C := P521) 260 128 128 g₄ h₄) (hint : P521.S → Hint) (h : ∀ e : P521.S, (hint e).Found P521 261 e.val) {l : ℕ} (hl : 64 ≤ l) :
    RareEvenWith (tableSummer (makePortable_ok (C := P521) (mul_inv_cancel₀ P521.two_ne_zero_F)) hc false true 176 521
      (recode [6, 6, 9, 9])).sum4 hint l (2 / 2 ^ 257) :=
  ((p521Portable_rare two521_tables.choose_spec.choose_spec hc).2 l hl).2.2.1.found h (fun e => found_short521 (h e)) (by decide +kernel)

/-- STATUS: (Negative) A routine that always returns `Z = 0` does not meet `RareEvenWith` with the bound `1 / 2`, whatever the proposals. -/
theorem not_rareEvenWith_never {C : Curve} {hint l} : ¬ RareEvenWith (C := C) (fun _ _ _ _ _ _ _ => (0, 0, 0)) hint l (1 / 2) := fun H => by
  have one : (1 : ℝ) ≤ _ := le_trans (le_trans (by simp [pr, ind]) (pr_mono (p := fun _ => True) fun x _ => ?_))
    ((pr_or_le _ _).trans (add_le_add pr_not_gives (H (ideal C 1 one_ne_zero))))
  · have n : (2 : ℝ) ^ 255 < C.n := by
      exact_mod_cast (Nat.pow_le_pow_right two_pos (by have := C.bits_large; omega)).trans_lt C.n_lower
    have : 5 / ((C.n : ℝ) - 1) < 1 / 2 := by rw [div_lt_iff₀ n_sub_one_pos]; nlinarith
    rw [mul_one_div] at one
    linarith
  · refine or_iff_not_imp_left.2 fun g => ?_
    obtain ⟨rs, g⟩ := not_not.1 g
    refine ⟨rs, fun _ _ _ => (C.G, true), g, ?_⟩
    simp only [ecdsaVerifyWith, guessEven, halfEquation]
    split <;> simp

end NistP.Vartime
