import Mathlib

/-!
# The paired lock: which lane leads on a shut attempt?

The lock adds, for each lane with secret D and hashed matrix B, the term m · (B D) mod 1 to the
parties' unlock strings. The multiplier m is a rational number. If m = u / p for an integer u
prime to p, the proof of Lemma 6(b) in proofs/graupel.md turns the term into an LWE sample mod p, which hides the strings.
If m is an integer, the term vanishes. Any other m is covered by no reduction, so such a term must
be added to a sum that an earlier lane already hides. This file holds the arithmetic on
multipliers alone: no game, no reduction and no bound.

Let δ be the true statistic less the value that the coordinator returned, mod p ^ e, and let rej
be 1 if the verdict at the returned value is a rejection, else 0. Digits count from the lowest, so
the lane that multiplies p ^ k δ / p ^ e is a lane of digit e - 1 - k. The paired lock has two lanes
for each digit and two for the verdict, and the second lane of a pair takes the tested value with
the opposite sign. A lane forms its term on two routes: the encrypted rows multiply D by the signed
value plus an offset κ / p, and the parties subtract κ D / p by their shares of D.

*Faults.* A fault is fixed before signing starts, as the data of the lanes. It may scale either
route by an integer, 0 included, add a multiple of 1 / p, or take one lane of a pair out of the
argument (its secret leaks, is empty, or its matrix is 0). Outside lie two different faults in one
pair, a common fault that both scales the routes unequally and shifts, that scales both routes by 0 mod p with no shift, or that takes both lanes out, a false δ
or rej that both lanes read, and faults that change between attempts. A true pass
tests only that the two routes agree mod p, so leaked or empty secrets and equal factors on both
routes still release and are not seen.
-/

namespace Graupel.PairedLock

/-- One lane: its public sign and offset, the factors that a fault puts on the two routes (1 and 1
on a sound machine), the numerator that a fault adds (0 on a sound machine), and whether the proof
may use the lane (its secret is hidden, its matrix is uniform and its term has the form below). -/
structure Lane where
  sign : ℤ
  offset : ℤ
  rows : ℤ
  shares : ℤ
  shift : ℤ
  usable : Prop

/-- The multiplier of a lane for digit j of δ, counted from the lowest. -/
def digitMult (p j : ℕ) (L : Lane) (δ : ℤ) : ℚ :=
  L.rows * (L.sign * δ / (p : ℚ) ^ (j + 1) + L.offset / p) - L.shares * (L.offset / p) + L.shift / p

/-- The multiplier of a lane for the verdict. -/
def verdictMult (p : ℕ) (L : Lane) (rej : ℤ) : ℚ :=
  L.rows * ((L.sign * rej + L.offset) / p) - L.shares * (L.offset / p) + L.shift / p

/-- The multiplier is a multiple of 1 / p. -/
def OnGrid (p : ℕ) (m : ℚ) : Prop := ∃ u : ℤ, m = u / p

/-- The multiplier is a unit over p. -/
def Leads (p : ℕ) (m : ℚ) : Prop := ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧ m = u / p

/-- The multiplier is an integer, so the term is 0 mod 1. -/
def Vanishes (m : ℚ) : Prop := ∃ z : ℤ, m = z

/-- A lane with no fault. -/
def Lane.Sound (L : Lane) : Prop :=
  L.usable ∧ (L.sign = 1 ∨ L.sign = -1) ∧ L.rows = 1 ∧ L.shares = 1 ∧ L.shift = 0

/-- The faults that a pair bears. One lane is sound and the other is arbitrary. Or both lanes are
usable, have the signs 1 and -1 and offsets whose sum is prime to p, and carry one common fault:
a scaling of the two routes by factors that are not both 0 mod p, or a shift prime to p beside
equal factors. -/
def Bears (p : ℕ) (P : Bool → Lane) : Prop :=
  (∃ s, (P s).Sound) ∨
  ((P false).usable ∧ (P true).usable ∧ (P false).sign = 1 ∧ (P true).sign = -1 ∧
    ¬ (p : ℤ) ∣ (P false).offset + (P true).offset ∧
    (P false).rows = (P true).rows ∧ (P false).shares = (P true).shares ∧
    (P false).shift = (P true).shift ∧
    (((P false).shift = 0 ∧ ¬ ((p : ℤ) ∣ (P false).rows ∧ (p : ℤ) ∣ (P false).shares)) ∨
      ((P false).rows = (P false).shares ∧ ¬ (p : ℤ) ∣ 2 * (P false).shift)))

/-- Under faults that each pair bears:
(1) a false returned value leaves a usable digit lane whose multiplier is a unit over p;
(2) so does a rejection, with a verdict lane;
(3) each digit lane lies on the grid, or a usable lane of a lower digit leads, so hybrids that run
from the lowest digit up meet a term off the grid only on a sum that is already hidden.
Verdict lanes always lie on the grid, by the form of their multiplier. -/
def ShutClaim : Prop :=
  ∀ (p e : ℕ), p.Prime → ∀ (digit : ℕ → Bool → Lane) (verdict : Bool → Lane),
    (∀ j < e, Bears p (digit j)) → Bears p verdict → ∀ δ : ℤ,
    (¬ (p : ℤ) ^ e ∣ δ → ∃ j < e, ∃ s, (digit j s).usable ∧ Leads p (digitMult p j (digit j s) δ)) ∧
    (∃ s, (verdict s).usable ∧ Leads p (verdictMult p (verdict s) 1)) ∧
    (∀ j < e, ∀ s, OnGrid p (digitMult p j (digit j s) δ) ∨
      ∃ i < j, ∃ s', (digit i s').usable ∧ Leads p (digitMult p i (digit i s') δ))

/-- On a true pass (δ = 0 mod p ^ e and no rejection) a lane's term vanishes if its two routes agree
mod p, and its multiplier is a unit over p if they do not. So each release tests rows against
shares. -/
def ReleaseClaim : Prop :=
  ∀ (p e : ℕ), p.Prime → ∀ (L : Lane), ∀ j < e, ∀ δ : ℤ, (p : ℤ) ^ e ∣ δ →
    ((p : ℤ) ∣ (L.rows - L.shares) * L.offset + L.shift →
      Vanishes (digitMult p j L δ) ∧ Vanishes (verdictMult p L 0)) ∧
    (¬ (p : ℤ) ∣ (L.rows - L.shares) * L.offset + L.shift →
      Leads p (digitMult p j L δ) ∧ Leads p (verdictMult p L 0))

/-- With empty rows or a zero product, a lane whose share term is a unit over p leads at every δ
and verdict, so nothing is released as long as its secret is hidden. -/
def EmptyRowsClaim : Prop :=
  ∀ (p : ℕ) (L : Lane), L.rows = 0 → ¬ (p : ℤ) ∣ L.shift - L.shares * L.offset →
    (∀ j (δ : ℤ), Leads p (digitMult p j L δ)) ∧ ∀ rej : ℤ, Leads p (verdictMult p L rej)

/-- Where the lower digits agree, the multiplier of a given lane is fixed mod 1 by the true
value l and by digit j of the returned value, which names the matrix. So a reduction can place its samples before the
coordinator answers. -/
def DigitClaim : Prop :=
  ∀ (p j : ℕ), p.Prime → ∀ (L : Lane) (l a b : ℤ), (p : ℤ) ^ j ∣ l - a → (p : ℤ) ^ j ∣ l - b →
    a / (p : ℤ) ^ j % p = b / (p : ℤ) ^ j % p →
    Vanishes (digitMult p j L (l - a) - digitMult p j L (l - b))

/-- Why lanes come in pairs: with one lane for a digit, any mismatch of the two routes that leaves
the rows alive (a dropped share or offset, doubled rows) lets a false value clear that lane. -/
def SingleLaneFails : Prop :=
  ∀ (p e j : ℕ), p.Prime → j < e → ∀ (L : Lane), L.sign = 1 → ¬ (p : ℤ) ∣ L.rows →
    ¬ (p : ℤ) ∣ (L.rows - L.shares) * L.offset + L.shift →
    ∃ δ : ℤ, ¬ (p : ℤ) ^ e ∣ δ ∧ (p : ℤ) ^ j ∣ δ ∧ Vanishes (digitMult p j L δ)

end Graupel.PairedLock
