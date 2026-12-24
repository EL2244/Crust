import NistP.Field.ChainDefs
import NistP.Spec.P521
import NistP.Spec.P384
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Addition chains: soundness, the exponents, inversion and square roots

The chains for the field primes are of known kinds: 13 multiplications for inversion modulo `2^521 - 1` are in
Scott, *On inversion modulo pseudo-Mersenne primes* (ePrint 2018/1038), see also Granger and Scott
(ePrint 2014/852); N. Clift lists 12
(additionchains.com/LargeChains.html). For P-384 the chains follow B. Smith's
(briansmith.org/ecc-inversion-addition-chains-01); Nettle also takes a root in 381 squarings and 13 multiplications.
For the group orders the lengths here are 426 and 576; Smith has 433 and Clift 431 (October 2026) for P-384,
and M. McLoughlin's `addchain` gives 434 and, in Botan, 583. The numbers of squarings and
products are read off the chains' data.
-/
namespace NistP.Limbs

section Monoid
variable {M : Type*} [Monoid M]

theorem sqrN_eq (x : M) (k : ℕ) : sqrN x k = x ^ 2 ^ k := by
  induction k generalizing x with
  | zero => simp [sqrN]
  | succ k ih => rw [sqrN, ih, ← pow_two, ← pow_mul, pow_succ']

namespace Chain

theorem getD_map_pow (x : M) (es : List ℕ) (i : ℕ) :
    (es.map (x ^ ·)).getD i x = x ^ es.getD i 1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases es[i]? <;> simp

theorem step_eq (x : M) (es : List ℕ) (s : ChainStep) :
    step x (es.map (x ^ ·)) s = x ^ stepExp es s := by
  unfold step stepExp
  cases s.mul <;> simp only [getD_map_pow, sqrN_eq, ← pow_mul, pow_add]

theorem run_eq (x : M) (es : List ℕ) (c : Chain) :
    run x (es.map (x ^ ·)) c = (runExp es c).map (x ^ ·) := by
  induction c generalizing es with
  | nil => rfl
  | cons s c ih => rw [run, runExp, ← ih, step_eq]; simp

/-- STATUS: an addition chain, run in any monoid, raises its input to the exponent that the checker
`Chain.exp` computes from the chain's data. -/
theorem eval_eq (c : Chain) (x : M) : c.eval x = x ^ c.exp := by
  have := run_eq x [1] c
  simp only [List.map_cons, pow_one, List.map_nil] at this
  rw [eval, exp, this, List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_map]
  cases (runExp [1] c).getLast? <;> simp

end Chain
end Monoid

/-- What is checked of a chain: its exponent, its squarings and multiplications, and that it reads only
registers that exist. -/
def Chain.Is (c : Chain) (e s m : ℕ) : Prop :=
  c.exp = e ∧ c.squarings = s ∧ c.products = m ∧ c.wellFormed 1 = true

instance (c : Chain) (e s m : ℕ) : Decidable (c.Is e s m) := by unfold Chain.Is; infer_instance

/-- STATUS: P-521: chains for `p - 2` (520 squarings, 13 multiplications; 524 and 13 by the route through
powers of two), `(p - 3)/4` (518, 12; two chains), `(p + 1)/4` (519, 0) and `n - 2` (516, 60). -/
theorem chains521 :
    chain521Inv.Is (params521.p - 2) 520 13 ∧ chain521InvPow2.Is (params521.p - 2) 524 13 ∧
    chain521Quarter.Is ((params521.p - 3) / 4) 518 12 ∧
    chain521QuarterB.Is ((params521.p - 3) / 4) 518 12 ∧
    chain521Sqrt.Is ((params521.p + 1) / 4) 519 0 ∧
    chain521Ord.Is (params521.n - 2) 516 60 := by decide +kernel

/-- STATUS: P-384: chains for `p - 2` (383 squarings, 14 multiplications), `p - 3` (383, 13),
`(p - 3)/4` (381, 13), `(p + 1)/4` (381, 13) and `n - 2` (379, 47). -/
theorem chains384 :
    chain384Inv.Is (params384.p - 2) 383 14 ∧ chain384InvSq.Is (params384.p - 3) 383 13 ∧
    chain384Quarter.Is ((params384.p - 3) / 4) 381 13 ∧
    chain384Sqrt.Is ((params384.p + 1) / 4) 381 13 ∧
    chain384Ord.Is (params384.n - 2) 379 47 := by decide +kernel

/-- STATUS: two chains have the exponent `(p + 1)/4`: 519 squarings for P-521, 381
squarings and 13 multiplications for P-384. -/
theorem chains_code :
    chain521SqrtCode.Is ((params521.p + 1) / 4) 519 0 ∧
    chain384Sqrt.Is ((params384.p + 1) / 4) 381 13 := by decide +kernel

/-- The checker refuses a chain with one squaring too few. -/
example : ¬ Chain.Is (chain521Quarter ++ [sm 12 1 0]) (params521.p - 2) 519 13 := by decide +kernel

section Prime
variable {p : ℕ} [Fact p.Prime]

/-- STATUS: inversion by Fermat's little theorem: `x^(p-2) = 1/x` modulo an odd prime, with 0 going
to 0. -/
theorem pow_sub_two_eq_inv (hp : 2 < p) (x : ZMod p) : x ^ (p - 2) = x⁻¹ := by
  by_cases hx : x = 0
  · subst hx; rw [zero_pow (by omega), inv_zero]
  · apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hx]

/-- `x^(p-3) = 1/x²`, with 0 going to 0. -/
theorem pow_sub_three_eq (hp : 3 < p) (x : ZMod p) : x ^ (p - 3) = (x ^ 2)⁻¹ := by
  by_cases hx : x = 0
  · subst hx; rw [zero_pow (by omega)]; simp
  · apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, show p - 3 + 2 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hx]

theorem pow_half_of_isSquare {x : ZMod p} (hx : x ≠ 0) (h4 : p % 4 = 3) (h : IsSquare x) :
    x ^ ((p - 1) / 2) = 1 := by
  obtain ⟨y, rfl⟩ := h
  have hy : y ≠ 0 := fun h0 => hx (by simp [h0])
  rw [← pow_two, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega,
    ZMod.pow_card_sub_one_eq_one hy]

theorem pow_half_eq_or {x : ZMod p} (hx : x ≠ 0) (h4 : p % 4 = 3) :
    x ^ ((p - 1) / 2) = 1 ∨ x ^ ((p - 1) / 2) = -1 := by
  apply sq_eq_one_iff.1
  rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hx]

theorem sqrt_sq (h4 : p % 4 = 3) (x : ZMod p) :
    (x ^ ((p + 1) / 4)) ^ 2 = x ^ ((p - 1) / 2) * x := by
  rw [← pow_mul, ← pow_succ]; congr 1; omega

/-- STATUS: square roots modulo a prime `p ≡ 3 (mod 4)`: `y = x^((p+1)/4)` has `y² = x` exactly if
`x` is a square, and `y² = -x` otherwise. -/
theorem sqrt_candidate (h4 : p % 4 = 3) (x : ZMod p) :
    ((x ^ ((p + 1) / 4)) ^ 2 = x ↔ IsSquare x) ∧
    (¬ IsSquare x → (x ^ ((p + 1) / 4)) ^ 2 = -x) := by
  have a : (x ^ ((p + 1) / 4)) ^ 2 = x → IsSquare x := fun h => ⟨_, by rw [← pow_two, h]⟩
  by_cases hx : x = 0
  · subst hx; simp [sqrt_sq h4]
  refine ⟨⟨a, fun h => by rw [sqrt_sq h4, pow_half_of_isSquare hx h4 h, one_mul]⟩, fun h => ?_⟩
  rcases pow_half_eq_or hx h4 with e | e
  · exact absurd (a (by rw [sqrt_sq h4, e, one_mul])) h
  · rw [sqrt_sq h4, e, neg_one_mul]

/-- STATUS: one power gives a square root and an inverse: for `p ≡ 3 (mod 4)`, `f` and `t` nonzero,
`r = (f t²)^((p-3)/4)` and `y = f r t`: if `f` is a square then `y² = f` and `r y = 1/t`;
otherwise `y² = -f` and `r y = -1/t`. -/
theorem root_and_inverse (h4 : p % 4 = 3) {f t : ZMod p} (hf : f ≠ 0) (ht : t ≠ 0) :
    let r := (f * t ^ 2) ^ ((p - 3) / 4)
    let y := f * r * t
    (IsSquare f → y ^ 2 = f ∧ r * y = t⁻¹) ∧ (¬ IsSquare f → y ^ 2 = -f ∧ r * y = -t⁻¹) := by
  intro r y
  have hr : r ^ 2 * (f * t ^ 2) = f ^ ((p - 1) / 2) := by
    rw [← pow_mul, ← pow_succ, show (p - 3) / 4 * 2 + 1 = (p - 1) / 2 by omega, mul_pow,
      pow_half_of_isSquare (pow_ne_zero 2 ht) h4 ⟨t, pow_two t⟩, mul_one]
  have key : ∀ s : ZMod p, f ^ ((p - 1) / 2) = s → y ^ 2 = s * f ∧ r * y = s * t⁻¹ := by
    intro s hs
    rw [hs] at hr
    constructor
    · simp only [y]; linear_combination f * hr
    · simp only [y]; field_simp; linear_combination hr
  refine ⟨fun h => by simpa using key 1 (pow_half_of_isSquare hf h4 h), fun h => ?_⟩
  rcases pow_half_eq_or hf h4 with e | e
  · exact absurd ⟨y, by rw [← pow_two, (key 1 e).1, one_mul]⟩ h
  · simpa using key (-1) e

/-- STATUS: Euler's criterion by squarings alone: for `p ≡ 3 (mod 4)`, `x` is a square exactly if
`x^((p+1)/2) = x`; for P-521 the exponent is `2^520`. -/
theorem euler_criterion (h4 : p % 4 = 3) (x : ZMod p) :
    (x ^ ((p + 1) / 2) = x ↔ IsSquare x) ∧ (params521.p + 1) / 2 = 2 ^ 520 := by
  refine ⟨?_, by decide +kernel⟩
  rw [← (sqrt_candidate h4 x).1, ← pow_mul, show (p + 1) / 4 * 2 = (p + 1) / 2 by omega]

example : ((2 : ZMod 7) ^ ((7 + 1) / 4)) ^ 2 = 2 ∧ ((3 : ZMod 7) ^ ((7 + 1) / 4)) ^ 2 = -3 := by
  decide

end Prime

section Curve
variable (C : Curve)

theorem three_lt_p : 3 < C.p := by
  have h := C.p_lower
  have : 2 ^ 2 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by norm_num) (by have := C.bits_large; omega)
  omega

theorem two_lt_n : 2 < C.n := by
  have h := C.n_lower
  have : 2 ^ 2 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by norm_num) (by have := C.bits_large; omega)
  omega

/-- STATUS: on either curve, a chain whose checked exponent is `p - 2` inverts in the field, one with
`n - 2` inverts scalars (0 going to 0), and one with `(p + 1)/4` gives `y` with `y² = x` exactly for
squares `x`. -/
theorem chain_correct (c : Chain) :
    (c.exp = C.p - 2 → ∀ x : C.F, c.eval x = x⁻¹) ∧
    (c.exp = C.n - 2 → ∀ x : C.S, c.eval x = x⁻¹) ∧
    (c.exp = (C.p + 1) / 4 → ∀ x : C.F, (c.eval x ^ 2 = x ↔ IsSquare x)) := by
  refine ⟨fun h x => ?_, fun h x => ?_, fun h x => ?_⟩ <;> rw [Chain.eval_eq, h]
  · exact pow_sub_two_eq_inv (by have := three_lt_p C; omega) x
  · exact pow_sub_two_eq_inv (two_lt_n C) x
  · exact (sqrt_candidate C.p_mod_four x).1

end Curve

/-- STATUS: P-521: the chains invert in the field and modulo the group order (0 going to 0), and give a
square root exactly for squares. -/
theorem chains521_correct :
    (∀ x : P521.F, chain521Inv.eval x = x⁻¹) ∧ (∀ x : P521.S, chain521Ord.eval x = x⁻¹) ∧
    ∀ x : P521.F, chain521Sqrt.eval x ^ 2 = x ↔ IsSquare x :=
  ⟨(chain_correct P521 _).1 chains521.1.1, (chain_correct P521 _).2.1 chains521.2.2.2.2.2.1,
    (chain_correct P521 _).2.2 chains521.2.2.2.2.1.1⟩

/-- STATUS: P-384: the chains invert in the field and modulo the group order (0 going to 0), and give a
square root exactly for squares. -/
theorem chains384_correct :
    (∀ x : P384.F, chain384Inv.eval x = x⁻¹) ∧ (∀ x : P384.S, chain384Ord.eval x = x⁻¹) ∧
    ∀ x : P384.F, chain384Sqrt.eval x ^ 2 = x ↔ IsSquare x :=
  ⟨(chain_correct P384 _).1 chains384.1.1, (chain_correct P384 _).2.1 chains384.2.2.2.2.1,
    (chain_correct P384 _).2.2 chains384.2.2.2.1.1⟩

end NistP.Limbs
