import MoulinCores.Statement.Numbers

/-! # Serac: the arithmetic of key generation

Section 1 of proofs/serac-keys.md makes the key with no dealer. This file holds five facts on values that its Proposition 1 reads.
Trits from opened cubes modulo `P` give the stock key (`Trits`), a coefficient of `s₁` moves to the other rings with no wrap (`Move`), the masks of
the test are uniform (`Masks`), the masked test is the key test (`MaskedTest`), and the opened values show the key at a bounded ratio of
masses (`KeyRatio`). `Move` needs at most 25 holders, while `Profile.Ok` bounds no number of holders.

Not claimed: bits from squares modulo `P`, trits modulo `q`, spares, the trees of comparisons, tag keys, the program with its shares, and the
engine. The file `Joined` joins `KeyRatio` and the chains to the bound on forgery. -/
noncomputable section
namespace MoulinCores
open Common Finset Classical

/-- The cube root that all parties take. -/
def cubeRoot (y : Fp) : Fp := y ^ 80552121248427
/-- The trit of a drawn residue `a` whose cube `y` is open. -/
def tritOf (y a : Fp) : Fp := (a * (cubeRoot y)⁻¹ - a ^ 2 * (cubeRoot y)⁻¹ ^ 2) * 16231567131392⁻¹
/-- A trit, from its number. -/
def trit (e : Fin 3) : ℤ := e.val - 1
/-- Each coefficient of `s₁` and `s₂` is `3 a + a'` for two trits. -/
def fromTrits (e : (Fin (5 * 256) ⊕ Place) × Fin 2 → Fin 3) : Pair :=
  (fun i => 3 * trit (e (.inl i, 1)) + trit (e (.inl i, 0)), fun i => 3 * trit (e (.inr i, 1)) + trit (e (.inr i, 0)))
/-- **Trits.** `P` is prime, and 3 divides `P - 1` once. Given an opened cube other than 0, the trit is uniform. Uniform trits give the stock key. -/
def Trits : Prop := (Nat.Prime prime ∧ 3 ∣ prime - 1 ∧ ¬ 9 ∣ prime - 1) ∧
  (∀ y : Fp, y ≠ 0 → (∃ a, a ^ 3 = y) → (given (unif Fp) (· ^ 3 = y)).map (tritOf y) = (unif (Fin 3)).map fun e => (trit e : Fp)) ∧
  (unif _).map fromTrits = Stock.key

/-- The integer in `[-4, P - 4)` that is `e` modulo `P`. -/
def unwrapped (e : Fp) : ℤ := (e + 4).val - 4
/-- **The move.** With at most `C(25, 12)` pieces under `2^26`, the opened value less the pieces is the coefficient, over the integers and so in
each ring. -/
def Move : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (s : ℤ), n ≤ Nat.choose 25 12 → (∀ U, r U < 2 ^ 26) → |s| ≤ 4 →
  unwrapped (s + ∑ U, r U) - ∑ U, r U = s
/-- `b = [R ≤ D] - [R < (D - y) mod P] + [D < y]` for `D = Y + R`. -/
def testBit (Y y R : Fp) : ℤ :=
  (if R.val ≤ (Y + R).val then 1 else 0) - (if R.val < (Y + R - y).val then 1 else 0) + if (Y + R).val < y.val then 1 else 0
/-- **The masked test is the key test,** under all masks. -/
def MaskedTest : Prop := ∀ (s₁ : Vec 5 ℤ) (R₁ R₂ : Fp), size s₁ ≤ 4 →
  (testBit (cross s₁ s₁ 0) 9125 R₁ * testBit (sideSquares (cross s₁ s₁)) 10212485 R₂ = 1 ↔ KeyTest s₁)
/-- `P' = 329 · 2^40`. -/
abbrev shortRange : ℕ := 329 * 2 ^ 40
/-- **The masks.** Twelve numbers of nine bits are drawn, and it opens which of them are under 329. Given this, any two such numbers, each times
`2^40` plus 40 more bits, are uniform on `[0, P')` and independent. -/
def Masks : Prop := ∀ (shown : Fin 12 → Prop) (i j : Fin 12), i ≠ j → shown i → shown j →
  (do let n ← given (unif (Fin 12 → Fin 512)) fun n => ∀ l, shown l ↔ (n l).val < 329
      let b ← unif (Fin (2 ^ 40)); let b' ← unif (Fin (2 ^ 40))
      pure (2 ^ 40 * (n i).val + b.val, 2 ^ 40 * (n j).val + b'.val) : PMF (ℕ × ℕ)) =
    do pure ((← unif (Fin shortRange)).val, (← unif (Fin shortRange)).val)
/-- What opens in a run, less the pieces that the adversary knows: each coefficient of `s₁` plus a hidden piece, and both masked values. -/
def opened (s₁ : Vec 5 ℤ) : PMF (Vec 5 ℤ × Fp × Fp) := do
  let r ← boxInt 5 0 (2 ^ 26 - 1); let R₁ ← unif (Fin shortRange); let R₂ ← unif (Fin shortRange)
  pure (s₁ + r, cross s₁ s₁ 0 + R₁.val, sideSquares (cross s₁ s₁) + R₂.val)
/-- What the simulator draws, with no key. -/
def feigned : PMF (Vec 5 ℤ × Fp × Fp) := do pure (← boxInt 5 (-4) (2 ^ 26 + 7), ← unif Fp, ← unif Fp)
/-- **The ratio of masses** is under 1.0044 for each short key. -/
def KeyRatio : Prop := ∀ s₁ : Vec 5 ℤ, size s₁ ≤ 4 → RatioLe (.ofReal 1.0044) (opened s₁) feigned

end MoulinCores
