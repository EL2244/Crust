import MoulinTables.Statement.Numbers
import MoulinCores.Statement.KeyValues

/-! # Frazil: the arithmetic of key generation

Section 5 of proofs/frazil.md makes the key by the program of proofs/serac-keys.md, with both parts modulo the prime `P` of this
signer. This file holds five facts on values that the proof there reads: trits from opened cubes (`Trits`), the move to the other rings (`KeyMove`, for at
most 25 holders), the masks of the test (`Masks`), the masked test (`MaskedTest`) and the ratio of masses of the masked values (`KeyRatio`).

Not claimed: bits from squares, spares, the trees of comparisons, the program with its shares, and the engine. The file `Sampled` joins `KeyRatio` alone to
the bounds on forgery. No other claim reads the other four facts, so that `maskedKey` is what shows of the key holds by definition. -/
noncomputable section
namespace MoulinTables
open Common Finset Classical
open MoulinCores (sideSquares trit fromTrits)

/-- The cube root that all parties take. -/
def cubeRoot (y : Fp) : Fp := y ^ 112470112651307
/-- The trit of a drawn residue `a` whose cube `y` is open. -/
def tritOf (y a : Fp) : Fp := (a * (cubeRoot y)⁻¹ - a ^ 2 * (cubeRoot y)⁻¹ ^ 2) * 142677775827555⁻¹
/-- **Trits.** `P` is prime, and 3 divides `P - 1` once. Given an opened cube other than 0, the trit is uniform. Uniform trits give the stock key. -/
def Trits : Prop := (Nat.Prime prime ∧ 3 ∣ prime - 1 ∧ ¬ 9 ∣ prime - 1) ∧
  (∀ y : Fp, y ≠ 0 → (∃ a, a ^ 3 = y) → (given (unif Fp) (· ^ 3 = y)).map (tritOf y) = (unif (Fin 3)).map fun e => (trit e : Fp)) ∧
  (unif _).map fromTrits = Stock.key

/-- The integer in `[-4, P - 4)` that is `e` modulo `P`. -/
def unwrapped (e : Fp) : ℤ := (e + 4).val - 4
/-- **The move.** With at most `C(25, 12)` pieces under `2^26`, the opened value less the pieces is the coefficient, over the integers and so in each ring. -/
def KeyMove : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (s : ℤ), n ≤ Nat.choose 25 12 → (∀ U, r U < 2 ^ 26) → |s| ≤ 4 →
  unwrapped (s + ∑ U, r U) - ∑ U, r U = s
/-- `b = [R ≤ D] - [R < (D - y) mod P] + [D < y]` for `D = Y + R`. -/
def testBit (Y y R : Fp) : ℤ :=
  (if R.val ≤ (Y + R).val then 1 else 0) - (if R.val < (Y + R - y).val then 1 else 0) + if (Y + R).val < y.val then 1 else 0
/-- **The masked test is the key test,** under all masks. -/
def MaskedTest : Prop := ∀ (s : Pair) (R₁ R₂ : Fp), size s.1 ≤ 4 → size s.2 ≤ 4 →
  (testBit (gram s 0) 138100 R₁ * testBit (sideSquares (gram s)) 1912958658 R₂ = 1 ↔ KeyTest s)
/-- `P' = 460 · 2^40`. -/
abbrev shortRange : ℕ := 460 * 2 ^ 40
/-- **The masks.** Six numbers of nine bits are drawn, and it opens which of them are under 460. Given this, any two such numbers, each times `2^40` plus
40 more bits, are uniform on `[0, P')` and independent. -/
def Masks : Prop := ∀ (shown : Fin 6 → Prop) (i j : Fin 6), i ≠ j → shown i → shown j →
  (do let n ← given (unif (Fin 6 → Fin 512)) fun n => ∀ l, shown l ↔ (n l).val < 460
      let b ← unif (Fin (2 ^ 40)); let b' ← unif (Fin (2 ^ 40))
      pure (2 ^ 40 * (n i).val + b.val, 2 ^ 40 * (n j).val + b'.val) : PMF (ℕ × ℕ)) =
    do pure ((← unif (Fin shortRange)).val, (← unif (Fin shortRange)).val)
/-- The masked values: each coefficient of the key plus a hidden piece, and both numbers of the test. -/
abbrev KeyShown := Pair × Fp × Fp
/-- What opens of them in a run, less the pieces that the adversary knows. -/
def maskedKey (s : Pair) : PMF KeyShown := do
  let r₁ ← boxInt 5 0 (2 ^ 26 - 1); let r₂ ← boxInt 6 0 (2 ^ 26 - 1); let R₁ ← unif (Fin shortRange); let R₂ ← unif (Fin shortRange)
  pure ((s.1 + r₁, s.2 + r₂), gram s 0 + R₁.val, sideSquares (gram s) + R₂.val)
/-- What the simulator draws, with no key. -/
def feigned : PMF KeyShown := do pure ((← boxInt 5 (-4) (2 ^ 26 + 7), ← boxInt 6 (-4) (2 ^ 26 + 7)), ← unif Fp, ← unif Fp)
/-- **The ratio of masses** is at most 1.0018 for each short key. -/
def KeyRatio : Prop := ∀ s : Pair, size s.1 ≤ 4 → size s.2 ≤ 4 → RatioLe (.ofReal 1.0018) (maskedKey s) feigned

end MoulinTables
