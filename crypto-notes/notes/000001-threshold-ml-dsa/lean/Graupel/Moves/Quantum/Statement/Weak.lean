import Adaptive.Tables.Statement.Named
import Graupel.Moves.Quantum.Statement.Claim
/-! # Across resharing, with calls in superposition: the step on capsules by weak tests

The game, the counts and all steps but one are those of Statement/Claim. The step on capsules takes the weak tests of
Adaptive/Tables, as Theorem 3 of proofs/adaptive-quantum-graupel.md does. A weak test lets a part of the amplitude on a
hidden secret pass. A walk leads from no test to the full test in J steps of length s, and the claims hold for each s and J.
The proof walks from the stores with real secrets to the full test, and back to the stores that read private tables under
hidden secrets. So it takes two walks, where part 1 of Theorem K1 in proofs/adaptive-quantum-kem.md takes one, and its factor is near that of part 2 there.

The numbers a and a' bound sums over all slots of IND-CCA advantages. Each sum belongs to one family of quantum reductions,
which WeakSolvers names. There are 3 J + 6 families on each way, and their number is no factor of the bound. One walk costs
the factor c = J sigma(s) + sqrt d / e ^ (J s) on the root of a, where d is the depth. With e ^ s = 4 it is 21.6 at depth 2
^ 64 (J = 16) and 13.9 at depth 2 ^ 40 (J = 10). The bound pays about (2 c + 1.42) ^ 2 a, which is 2 ^ 11.0 and 2 ^ 9.7 for
each slot. Theorem 3 of proofs/adaptive-quantum-graupel.md pays 2 ^ 8.9 and 2 ^ 7.6, and Statement/Claim pays 2 ^ 68 and 2 ^ 44. The number a' matters
only near 1 and above. The number of slots always serves for it, which costs about half a bit at the price below and 8 to 12
bits if a is 0 (computed). Finds by classical calls pay the same factor as a. With a real KEM this term still leads. If each
advantage is 4 d q / 2 ^ 256, the price of a search for the coins, the three settings of Witness/WeakSizeSpec give 2 ^
(-99), 2 ^ (-75) and 2 ^ (-77) at q = d = 2 ^ 64, and the bound says nothing from q = 2 ^ 163, 2 ^ 139 and 2 ^ 141 on (the
last three figures are computed). This price is taken at the adversary's calls, while a bounds solvers whose own work as
written is far larger (about 2 ^ 218 tests at 2 ^ 64 moves). A classical search of this length would give 2 ^ (-11) in the
first setting and nothing in the others, and from 2 ^ 38 slots on an advantage of 2 ^ (-48) for each slot voids the bound at
depth 2 ^ 64. So these figures concern a form of the solvers that indexes its records, which no claim writes. The estimated
reserve of ML-KEM over ML-DSA-65 in proofs/adaptive-quantum-kem.md (section 7, at the factor of part 2 of Theorem K1) bears 2 ^ 43.4 slots at circuit depth 2 ^
40 (d = 2 ^ 30) and 2 ^ 20.6 at circuit depth 2 ^ 64 (d = 2 ^ 54),
which the last two settings pass at circuit depth 2 ^ 64.

The term for two slots with one secret stands beside a, so it takes the same factor. It is about 2 ^ 11 times the square of
the slots over 2 ^ 256, which is 2 ^ (-123) at 2 ^ 61 slots (computed). Theorem 3 has this square with no such
factor. Classical calls do not take the depth, but their term under the root stays. It voids the bound from 2 ^ 220 such
calls at the cap u = 2 ^ 32 and from 2 ^ 226 on the chain, and at 2 ^ 128 such calls and depth 2 ^ 40 the three settings
give 2 ^ (-117.6), 2 ^ (-91.8) and 2 ^ (-97.3) with no advantage (computed). A search among challenges (an estimate) voids a bound on forgery once depth times quantum calls near 2^225 for one key (2^113 calls at full depth). The premise on the counts is 8 d q + h + 2 ^ 10
(sum of the caps) < 2 ^ 256, which is weaker than that of Statement/Claim. With all advantages at 0 the two bounds differ by
under 0.1 bit in the three settings (computed), since other terms lead there. The four steps on keys are still taken there
and back, and their price still grows in proportion to the number of keys that one input may meet, as the header of
Statement/Claim says.

The limits are those of Statement/Claim. The reductions draw all slots at the start and hold their tables as private random
oracles, whose price is in no term. A weak test is one exact operation with no price. Not covered: corruptions or messages
in superposition, a PRF that is no random oracle, hashes inside the KEM as oracles, a dealer on seeds, and strong forms. -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Weak
open Classical Finset Function Common Common.Threshold Real
open Adaptive.Tables (Box)
open Adaptive.Tables.Box (symbols reach)
open Graupel.Adaptive.After (Drift)
open Graupel.Tamper.Release (Answered Opens Clear)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) {S : Source}

/-- The adversary B with the players over the stores on the box, on the way there or back. -/
def probe (σ : Seeded kem) (n : L.Place → ℕ) (back : Bool) (B : QuantumAdversary F S) :=
  player σ n back F S (players F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) ())
    (fun z => call (Box.Call.other (Sum.inr z))) (fun _ _ => ()) B
/-- The classical calls that hold a string: the adversary's h, and at most four for each pair key of a run. -/
def strings (n : L.Place → ℕ) (h : ℕ) : ℕ := h + 2 ^ 10 * ∑ r, n r
/-- On each way, a bounds the sum over all slots of the signed IND-CCA advantages in each family that tests: one family for each
of the J + 1 passes of the walk, and one for classical finds with no test. a' bounds the sum of the sizes of the advantages in each
family that reads one call: two families for each of these J + 2 passes. -/
def Priced (σ : Seeded kem) (n : L.Place → ℕ) (B : QuantumAdversary F S) (q h : ℕ) (s : ℝ) (J : ℕ) (a a' : ℝ) : Prop := ∀ back,
  let A := probe F σ n back B; let G : Env (Beside L kem) Beside.Ans := .random (laws Spot.law Oracles.dist)
  Box.Walks symbols G A s J a ∧ Box.AtCalls symbols G A a ∧
    (Box.Passes s J fun y => Box.Reads symbols G A q (strings n h) (tanh y) a') ∧ Box.Reads symbols G A q (strings n h) 1 a'
/-- The term for two slots with one secret, and the weight with which one call meets a uniform key. It is near 2 / 2 ^ 256. -/
def equal (n : L.Place → ℕ) : ℝ := slots n * (slots n - 1) / 2 ^ 256
def rate (n : L.Place → ℕ) (a' : ℝ) (q d h : ℕ) : ℝ := (2 * (1 + a') + equal n) / (2 ^ 256 - (8 * d * q + strings n h))
/-- The two terms of the steps on keys and capsules: beside the root, and under it. Each way takes one walk. -/
def beside (n : L.Place → ℕ) (u : ℕ) (s : ℝ) (J : ℕ) (a a' : ℝ) (q d h : ℕ) : ℝ :=
  ∑ i, 4 * √(d * q * meets L u i / 2 ^ 256) + 2 * reach s J d (a + equal n) (q * rate n a' q d h)
def under (n : L.Place → ℕ) (u : ℕ) (a a' δ γ : ℝ) (q d h M : ℕ) : ℝ :=
  let N : ℝ := 256 * ∑ r, n r; let c : ℝ := h + 2 ^ 24 * (M + 1); let r := rate n a' q d h
  3 * c * (∑ i, meets L u i) / 2 ^ 256 + 2 * (a + equal n + (√(strings n h * r) + 2 * √(d * q * r)) ^ 2) +
    3 * (slots n * δ + N ^ 2 * γ) + slots n * N * γ
variable (D : Drift S) (table : Bool → Adaptive.After.Caller S → ℝ)
/-- The bound for the count that rel chooses, with the terms x and e. -/
def limit (B : QuantumAdversary F S) (rel : Bool) (ε x e : ℝ) (q d h M : ℕ) : ℝ :=
  let A := central F B.shadow
  bound (d * q + Adaptive.calls (q + h) M) ε (advCollision F B.shadow) x e
    (table rel A + Adaptive.After.advGenerator rel D A + Adaptive.After.advLock rel D A)
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * Adaptive.After.advForgery rel D A)
/-- The five counts, for each walk and all bounds a and a' on the advantages. -/
def Bounds (Correct : Evaluator → ℝ → Prop) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (σ : Seeded kem) (F : Prims E L kem.CT) (B : QuantumAdversary F S) ε δ γ q d h M n u s J a a',
  Sized L → 0 ≤ ε → Correct E ε → kem.Fails δ → kem.Spread γ → Capped F B q d h M n u → 8 * d * q + strings n h < 2 ^ 256 → M ≤ 2 ^ 200 →
  0 < s → Priced F σ n B q h s J a a' → let A := B.shadow
  let l (rel : Bool) (ε : ℝ) := limit F D table B rel ε (beside n u s J a a' q d h) (under n u a a' δ γ q d h M) q d h M
  forge F S .opened A ≤ l false ε ∧ forge F S .answered A ≤ l true ε ∧ forgeBy F S Answered A ≤ l true ε ∧
    forgeBy F S Opens A ≤ l true ε ∧ forgeBy F S Clear A ≤ l true (2 * ε)
def Altered : Prop := Bounds Adaptive.After.dealt Adaptive.After.Dealt.table Tamper.Correct
def AfterIdeal : Prop := Bounds Adaptive.After.drawn Adaptive.After.Ideal.table IdealKeygen.Correct
end Graupel.Reshare.Moves.Steady.Weak
