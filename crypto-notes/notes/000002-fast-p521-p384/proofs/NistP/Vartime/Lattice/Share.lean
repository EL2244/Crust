import NistP.Vartime.LatticeSpec
import NistP.Protocol.RareScheme
import NistP.Protocol.RareSteps
/-! # The proposals of the lattice reduction and the bounds on honest inputs -/
set_option exponentiation.threshold 600

namespace NistP.Vartime
open Curve Curve.Schnorr Models Models.Vartime

theorem Hint.Found.short {C : Curve} {l e b s : ℕ} {p : Hint} (h : p.Found C l e)
    (h1 : C.n < 2 ^ 27 * 2 ^ b) (h2 : 8 * C.n ≤ 2 ^ b * 2 ^ l) (h3 : 10 * C.n < 2 ^ s) : p.Short b s := by
  obtain ⟨-, v, uv, par, -, u, -⟩ := h
  exact ⟨⟨Nat.lt_of_mul_lt_mul_left (u.trans_lt h1), Nat.lt_of_mul_lt_mul_right (v.trans_le h2), par⟩, uv.trans_lt h3⟩

/-- STATUS: P-384: a proposal as `Hint.Found` says is as short as `p384Portable_rare` and
`p384Adx_rare` ask, for every challenge. -/
theorem found_short384 {e : ℕ} {p : Hint} (h : p.Found P384 192 e) : p.Short 370 420 :=
  h.short (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- STATUS: P-521: the same for `p521Portable_rare`. -/
theorem found_short521 {e : ℕ} {p : Hint} (h : p.Found P521 261 e) : p.Short 505 560 :=
  h.short (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem found_share {C : Curve} {l : ℕ} {fits : Hint → Prop} (hint : C.S → Hint) (h : ∀ e : C.S, (hint e).Found C l e.val)
    (hf : ∀ e, fits (hint e)) (w : ℕ) :
    pr (fun c : Wide C => ¬ ((hint c.val).Good (c.val : C.S) ∧ fits (hint c.val) ∧ (hint c.val).Lowest w)) ≤ 2 ^ (2 * w + 2) / C.n := by
  obtain ⟨W, h1, h2⟩ := exists_tiny (C := C) w
  have g (e : C.S) : (hint e).Good e := by have := (h e).1; rwa [ZMod.natCast_zmod_val] at this
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_prime.pos
  refine (pr_mono (q := fun c : Wide C => ∃ a ∈ W, (c.val : C.S) = a) fun c hc =>
    ⟨_, by_contra fun k => hc ⟨g _, hf _, (h _).2.2.2.2.2.2, h2 _ k _ (g _)⟩, rfl⟩).trans
    ((pr_exists_finset_le W fun a _ => pr_natCast_eq (by positivity) a).trans ?_)
  have h3 : (W.card : ℝ) ≤ 2 ^ (2 * w + 1) := by exact_mod_cast h1
  rw [le_div_iff₀ hn, mul_assoc, pow_succ _ (2 * w + 1)]
  exact mul_le_mul h3 (wide_ratio.trans (by norm_num)) (by positivity) (by positivity)

/-- STATUS: P-384: proposals as `Hint.Found` says are all that `p384Portable_rare` and `p384Adx_rare` ask for their stronger bound on
`schnorrCheck`, except for a share `2^34 / n` of the hash values for the challenge. -/
theorem found_share384 (hint : P384.S → Hint) (h : ∀ e : P384.S, (hint e).Found P384 192 e.val) :
    pr (fun c : Wide P384 => ¬ ((hint c.val).Good (c.val : P384.S) ∧ (hint c.val).Short 370 420 ∧ (hint c.val).Lowest 16)) ≤ 2 ^ 34 / P384.n :=
  found_share (fits := (·.Short 370 420)) hint h (fun e => found_short384 (h e)) 16

/-- STATUS: P-521: the same for `p521Portable_rare`. -/
theorem found_share521 (hint : P521.S → Hint) (h : ∀ e : P521.S, (hint e).Found P521 261 e.val) :
    pr (fun c : Wide P521 => ¬ ((hint c.val).Good (c.val : P521.S) ∧ (hint c.val).Short 505 560 ∧ (hint c.val).Lowest 16)) ≤ 2 ^ 34 / P521.n :=
  found_share (fits := (·.Short 505 560)) hint h (fun e => found_short521 (h e)) 16

/-- STATUS: With proposals as `Hint.Found` says, `u` has more than 193 bits on P-384 or 262 on P-521 for a share of at most `2^-18` of the hash
values for the challenge.

Remark: such a `u` costs further doublings. -/
theorem found_long :
    (∀ hint : P384.S → Hint, (∀ e : P384.S, (hint e).Found P384 192 e.val) → pr (fun c : Wide P384 => 2 ^ 193 ≤ (hint c.val).u) ≤ 2 ^ 9 / 2 ^ 27) ∧
    ∀ hint : P521.S → Hint, (∀ e : P521.S, (hint e).Found P521 261 e.val) → pr (fun c : Wide P521 => 2 ^ 262 ≤ (hint c.val).u) ≤ 2 ^ 9 / 2 ^ 27 :=
  ⟨fun _ h => (pr_mono fun c hc => by_contra fun k => absurd ((h c.val).2.2.2.2.1 k) (not_lt.2 hc)).trans
      (pr_largeQuotient_nist (q := 27) (by decide) (by decide)).1,
    fun _ h => (pr_mono fun c hc => by_contra fun k => absurd ((h c.val).2.2.2.2.1 k) (not_lt.2 hc)).trans
      (pr_largeQuotient_nist (q := 27) (by decide) (by decide)).2⟩

theorem euclidHint_found {C : Curve} {l : ℕ} (hl : l = (C.bits + 1) / 2) (h : 2 ^ 27 * 2 ^ l ≤ C.n) (e : C.S) :
    (euclidHint l e).Found C l e.val := by
  obtain ⟨g, ⟨u, -, par⟩, co⟩ := hl ▸ euclidHint_ok e
  have p : 0 < 2 ^ l := by positivity
  have hn := C.n_prime.pos
  have v : (euclidHint l e).v * 2 ^ l ≤ C.n := by
    obtain ⟨-, -, v0, k⟩ := shortPair_spec (ZMod.val_lt e) (show 2 ^ l - 1 < C.n by omega)
    rw [← Nat.cast_add_one, Nat.sub_add_cancel p, ← Int.toNat_of_nonneg v0.le] at k
    exact_mod_cast k
  have := Nat.mul_le_mul_right (euclidHint l e).v u.le
  exact ⟨by rwa [ZMod.natCast_zmod_val], by omega, by rw [mul_comm (2 ^ l)] at this; omega, par, fun _ => by rw [pow_succ]; omega,
    (Nat.mul_le_mul_left _ u.le).trans h, co⟩

/-- STATUS: P-384 and P-521: the proposals of Euclid's algorithm are as `Hint.Found` says, for every challenge, so the premise of the
theorems of this file is met apart from the method. -/
theorem found_witness : (∀ e : P384.S, (euclidHint 192 e).Found P384 192 e.val) ∧ ∀ e : P521.S, (euclidHint 261 e).Found P521 261 e.val :=
  ⟨euclidHint_found (by decide) (by decide +kernel), euclidHint_found (by decide) (by decide +kernel)⟩

/-- With key, nonce and challenge from three uniform hash values, the model of `schnorrCheck` with the sum `g` and the proposals
`hint` needs the complete sum for an honest signature with probability at most `ε`. -/
def RareWith {C : Curve} (g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C) (hint : C.S → Hint) (ε : ℝ) : Prop :=
  pr (fun x : Wide C × Wide C × Wide C =>
    let c : C.S := x.1.val
    let a := reduceNz x.2.1
    let r := reduceNz x.2.2
    ∃ slow, schnorrCheck slow (Api.halfBits C.toParams) g (fun s e => plainSetup (hint e) s e) (some (a • C.G))
      (num (r + c * a)) (num c) (C.encodeC (r • C.G)) ≠ .ok) ≤ ε

theorem RareWith.mono {C : Curve} {g hint} {ε δ : ℝ} (h : RareWith (C := C) g hint ε) (k : ε ≤ δ) : RareWith g hint δ := le_trans h k

theorem two384_tables : ∃ g h, Constants (C := P384) 192 256 0 g h := constants_exist _ _ _ (by decide +kernel) (by decide +kernel)

theorem two521_tables : ∃ g h, Constants (C := P521) 260 128 0 g h := constants_exist _ _ _ (by decide +kernel) (by decide +kernel)

theorem share_le {C : Curve} {j : ℕ} (h : 2 ^ 34 * 2 ^ j ≤ C.n) : (2 : ℝ) ^ 34 / C.n + 9 * (1 / 2 ^ j) ≤ 10 / 2 ^ j := by
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_prime.pos
  have : (2 : ℝ) ^ 34 / C.n ≤ 1 / 2 ^ j := by
    rw [div_le_div_iff₀ hn (by positivity), one_mul]; exact_mod_cast h
  rw [show (10 : ℝ) / 2 ^ j = 1 / 2 ^ j + 9 * (1 / 2 ^ j) by ring]
  linarith

/-- STATUS: P-384, the formulas of `makePortable` with right constant tables: with proposals as `Hint.Found` says and key, nonce and challenge from uniform hash values, the model of
`schnorrCheck` needs the complete sum with probability at most `10 · 2^-330`. -/
theorem p384Portable_found {g₄ h₄} (hc : Constants (C := P384) 192 128 128 g₄ h₄) (hint : P384.S → Hint) (h : ∀ e : P384.S, (hint e).Found P384 192 e.val) :
    RareWith (tableSummer (makePortable_ok (C := P384) (mul_inv_cancel₀ P384.two_ne_zero_F)) hc false true 120 384
      (recode [6, 6, 9, 9])).sum4 hint (10 / 2 ^ 330) :=
  RareWith.mono (((p384Portable_rare two384_tables.choose_spec.choose_spec hc).2 48 le_rfl).2.1.scheme (by positivity) hint (found_share384 hint h)) (share_le (by decide +kernel))

/-- STATUS: P-521, the formulas of `makePortable` with right constant tables: the same with `10 · 2^-460`. -/
theorem p521Portable_found {g₄ h₄} (hc : Constants (C := P521) 260 128 128 g₄ h₄) (hint : P521.S → Hint) (h : ∀ e : P521.S, (hint e).Found P521 261 e.val) :
    RareWith (tableSummer (makePortable_ok (C := P521) (mul_inv_cancel₀ P521.two_ne_zero_F)) hc false true 176 521
      (recode [6, 6, 9, 9])).sum4 hint (10 / 2 ^ 460) :=
  RareWith.mono (((p521Portable_rare two521_tables.choose_spec.choose_spec hc).2 64 le_rfl).2.1.scheme (by positivity) hint (found_share521 hint h)) (share_le (by decide +kernel))

end NistP.Vartime
