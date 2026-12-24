import LowerBounds.Reject.Check.Statement
/-! # Boxes of any widths: the counts at ML-DSA-65

`T` parties draw their nonce pieces uniformly from boxes, as FIPS 204 does, and each may choose its own width. A test
passes only responses whose sum meets the verifier's bound on `z`, and its security proof is key-free. These are the
numbers of attempts that one verified pass then takes at least. Each party has one width on all coefficients, and the sum
is read over the integers, so the widths must not let it wrap modulo `q`.

| `T` | 2 | 3 | 5 | 9 | 17 |
|-|-|-|-|-|-|
| exact simulation, key parts of size 4 | 6.7 | 67 | 26,500 | `4.7 · 10^10` | `10^26` |
| exact simulation, key parts of size 1 | 1.6 | 2.9 | 14.5 | 820 | `2 · 10^7` |
| error `2^-63` in `L¹` distance for each verified pass, stock key parts | 3.8 | 20 | 1,600 | `6.5 · 10^7` | `1.6 · 10^19` |

In the first two rows local tests at the best equal widths come within 3% of the counts (computed in `code/calc/bounds/reject.py`). In the
last row the error lets a proof ignore rare key parts, so that it hides a shift of 141 in place of 196. It counts against
passes that include the verifier's check, and a proof that counts it against shown responses may lie outside. All parts
have the same size, exactly 4 or 1, so at size 4 their sum is wider than a stock key.

**The class** is that of `LowerBounds.Reject.Statement`. The parties' states are independent, each response is seen alone, and
each nonce meets one challenge, which is independent of the states. The data hold neither the commitment `w` nor the
public vector `t`. Only tests on `z` are in the class. Checks that follow such a test can only raise the counts, and tests that
read the second block or the hint lie outside. -/
noncomputable section
namespace LowerBounds.Reject.Counts
open Common
open scoped ENNReal

/-- With key parts of size `η` and boxes of any half-widths, an exactly key-free test whose passes verify passes at most
once in `N` attempts. -/
def ExactCount (T η : ℕ) (N : ℝ) : Prop :=
  ∀ c (κ : Fin T → PMF (Vec 5 ℤ)) (a : Fin T → ℕ) (acc : (Fin T → Vec 5 ℤ × Vec 5 ℤ) → ℝ≥0∞),
    IsChallenge c → (∀ j, HasSize (κ j) η) → (∀ j, 1 ≤ a j) → (∀ x, acc x ≤ 1) →
    KeyFree (fun j => boxParty c (κ j) (a j)) acc → Lands (fun j => boxParty c (κ j) (a j)) acc Verifies →
    passRate (fun j => boxParty c (κ j) (a j)) acc ≤ ENNReal.ofReal (1 / N)

/-- With key parts drawn like the stock `s₁`, boxes of any half-widths and any distribution of challenges, let every pass
verify, and let the proof be key-free under free inputs with error `2^-63` in `L¹` distance (a statistical distance of
`2^-64`) for each verified pass. Then the test passes at most once in `N` attempts. -/
def ErrorCount (T : ℕ) (N : ℝ) : Prop :=
  ∀ (D : Type) (g : Game D (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) T) (a : Fin T → ℕ)
    (E : D → Fin T → ErrorMeasure (Vec 5 ℤ) (Vec 5 ℤ)), (∀ j, 1 ≤ a j) →
    (∀ d, ∃ c, IsChallenge c ∧ ∀ j, g.party d j = boxParty c (boxInt 5 (-4) 8) (a j)) →
    (∀ d, Lands (g.party d) (g.acc d) Verifies) → (∀ d j, (E d j).err = l1Error (g.party d j).key) →
    g.KeyFreeWithin E (1 / 2 ^ 63) → g.pass ≤ ENNReal.ofReal (1 / N)

/-- **Exact simulation, key parts as long as a stock key.** -/
def SizeFour : Prop :=
  ExactCount 2 4 6.7 ∧ ExactCount 3 4 67 ∧ ExactCount 5 4 26500 ∧ ExactCount 9 4 4.7e10 ∧ ExactCount 17 4 1e26

/-- **Exact simulation, key parts of size 1.** -/
def SizeOne : Prop :=
  ExactCount 2 1 1.6 ∧ ExactCount 3 1 2.9 ∧ ExactCount 5 1 14.5 ∧ ExactCount 9 1 820 ∧ ExactCount 17 1 2e7

/-- **The tail of the shift.** For every challenge, each coefficient of `c s₁` reaches 141, and -141, for stock keys of mass
at least `2.07 · 10^-17`, about `2^-55.4`. -/
def StockReaches : Prop := ∀ c, IsChallenge c → Check.Reaches c (boxInt 5 (-4) 8) 141 (ENNReal.ofReal 2.07e-17)

/-- **An error and the verifier's check, stock key parts.** -/
def WithError : Prop :=
  ErrorCount 2 3.8 ∧ ErrorCount 3 20 ∧ ErrorCount 5 1600 ∧ ErrorCount 9 6.5e7 ∧ ErrorCount 17 1.6e19

end LowerBounds.Reject.Counts
