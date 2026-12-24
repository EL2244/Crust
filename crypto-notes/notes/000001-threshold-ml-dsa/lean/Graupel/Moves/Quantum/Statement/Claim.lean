import Graupel.Moves.Quantum.Statement.Capsules
import Graupel.Moves.Quantum.Statement.Layers
/-! # Graupel under adaptive corruption across resharing: unforgeability against calls in superposition

The claims take up Theorem 3 of proofs/adaptive-quantum-graupel.md for a dealt key and for the ideal key generation. The
adversary calls the random oracles in superposition, the PRF on its key and input among them, also under keys that a
corruption has shown. Its messages and its corruptions are classical. Its shadow is the classical program that plays it by
Born's rule, so the game of Moves/Statement/Game applies to the shadow. The game, the caps, the premises on the evaluator
and on the rates of the KEM, the five counts and their limits are those of Moves/Statement/Claim. Five premises are new: key
pairs of the KEM come from a uniform seed, u caps the requests at machines with one party number, moves are counted on all
branches of the adversary's tree, there are at most 2 ^ 200 moves, and depth times calls stays under about 2 ^ 253.

The bound is that of Adaptive/Quantum with two more terms, one beside the outer root and one under it. They pay for four
steps on keys and one on capsules. Each step is taken there and back, so each root counts twice, and IND-CCA is paid by two
families of quantum reductions, one reduction of each family for each slot. These advantages stand under a root and take the
depth as a factor. An input of the PRF may meet one key of each committee of the line, or 128 for the input of a coin key,
and up to 4 u keys of runs. So the price of the steps on keys grows in proportion to these numbers, also for committees that are never used. The
proof in proofs/adaptive-quantum-graupel.md avoids the first two numbers by hiding the strings of runs, and it takes each step once.

The step on capsules is far weaker than that of the proof there, and with a real KEM it leads the bound. Statement/Weak
has a sharper form of this step. The limit is at least 16 d times the smaller of the two sums of advantages, where d is the
depth (Witness/Spec proves this). This is 2 ^ 44 for each slot at depth 2 ^ 40 and 2 ^ 68 at depth 2 ^ 64, where Theorem 3
has 2 ^ 7.6 and 2 ^ 8.9. With the slots of the three settings of Witness/SizeSpec it is 2 ^ 84, 2 ^ 108 and 2 ^ 106 at depth
2 ^ 64. If each advantage is 4 d q / 2 ^ 256, the price of a search for the coins, the bound at q = d = 2 ^ 64 is 2 ^ (-42),
2 ^ (-18) and 2 ^ (-20), and in the last two settings it says nothing at q = 2 ^ 96. Two more terms take the depth, and Theorem 3 has neither: d times the
square of the slots over 2 ^ 252, and d h / 2 ^ 249 for h classical calls. On a
line of 2 ^ 22 committees of 128, an adversary that may spend 2 ^ 30 or 2 ^ 32 requests on any one of them gets 2 ^ (-70) or
2 ^ (-66) at depth 2 ^ 64. With no request, q = d = 2 ^ 64 and 2 ^ 128 classical calls give 2 ^ (-57), and the bound says
nothing from 2 ^ 185 such calls on. Under the root the bound also pays three times the classical calls times these numbers
of keys over 2 ^ 256, which is 2 ^ (-91.8) at 2 ^ 128 such calls and caps of 2 ^ 32, and three times the terms on failure
and equal capsules. The figures are computed.

The terms on the hash, the table, the generator, the lock and key-only forgery are advantages of programs that run the
shadow, which is no feasible program, and Solvers names a quantum program for each. The reductions to IND-CCA are quantum
programs on the adversary's registers. They draw all slots at the start and hold their tables as private random oracles,
whose price is in no term. The hash and the evaluator are fixed functions. For a classical adversary the classical claim is
sharper. Not covered, beside the limits of the classical claim: corruptions or messages in superposition, a PRF that is no
random oracle, hashes inside the KEM as oracles, a dealer on seeds, and strong forms. -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady
open Classical Finset Function Common Common.Threshold Real
open Graupel.Adaptive.After (Drift)
open Graupel.Tamper.Release (Answered Opens Clear)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) {S : Source}

/-- The adversary against the game in which one ideal signer answers for all honest parties of all committees. -/
def central (A : Adversary F S) : Adaptive.After.Caller S :=
  (Sums.Steady.toSign L E S).run ((Wide.Steady.imitate L S F.base).run ((front F S).run A))
/-- Marks the requests to reshare at machines with the party number i. -/
abbrev isAsked (i : Party) : Call F S → Bool := onBelow (onBelow fun | .step s _ (.inl (.reshare ..)) => s.2 = i | _ => false)
/-- B makes q calls in superposition in d layers, h classical oracle calls and M other moves. At most n r of these are requests
that name committee r, and at most u are requests at machines with one party number. The moves are counted on all branches
of B's tree, also on those that have no chance, which B can cut off at no loss. -/
def Capped (B : QuantumAdversary F S) (q d h M : ℕ) (n : L.Place → ℕ) (u : ℕ) : Prop := B.Caps (isOracle F) 1 q d h ∧
  ∀ x, let p := (B.tree x).skel
    Law.Calls (!isOracle F ·) p M ∧ (∀ r, Law.Calls (isRequest F r) p (n r)) ∧ ∀ i, Law.Calls (isAsked F i) p u
/-- The number of slots, and a bound on the chance that the way there or back finds a hidden secret. The classical calls
that hold a string are the adversary's h and at most four for each pair key of a run. -/
def slots (n : L.Place → ℕ) : ℝ := ∑ s : Seat L with s.2.val < L.n s.1, n s.1
def finds (σ : Seeded kem) (n : L.Place → ℕ) (back : Bool) (B : QuantumAdversary F S) (q d h : ℕ) : ℝ :=
  let η : ℝ := 8 * (q + (h + 2 ^ 10 * ∑ r, n r : ℕ)) / 2 ^ 256
  (advSlots σ n back F S B + slots n * (slots n - 1) / 2 ^ 256 + η) / (1 - η * (d + 1))
/-- The number of keys that one input of the PRF may meet, at the four steps on keys: hk and dealt keys, coin keys, pair keys
of runs, and stored keys. -/
def meets (L : Line) (u : ℕ) : Fin 4 → ℝ := ![128 * (L.last + 1) + 1, L.last + 1, 4 * u, 2 * u]
/-- The two terms of the steps on keys and capsules: beside the root, and under it. Each step is taken there and back. -/
def beside (σ : Seeded kem) (n : L.Place → ℕ) (u : ℕ) (B : QuantumAdversary F S) (q d h : ℕ) : ℝ :=
  ∑ i, 4 * √(d * q * meets L u i / 2 ^ 256) + ∑ b, 2 * √(d * finds F σ n b B q d h)
def under (σ : Seeded kem) (n : L.Place → ℕ) (u : ℕ) (B : QuantumAdversary F S) (δ γ : ℝ) (q d h M : ℕ) : ℝ :=
  let N : ℝ := 256 * ∑ r, n r; let c : ℝ := h + 2 ^ 24 * (M + 1)
  3 * c * (∑ i, meets L u i) / 2 ^ 256 + ∑ b, finds F σ n b B q d h + 3 * (slots n * δ + N ^ 2 * γ) + slots n * N * γ
/-- The bound of Adaptive.Steady with these two terms. -/
def bound (D ε outer x e machinery core : ℝ) : ℝ :=
  let Z := (√(machinery + rejection core) + √(D / 2 ^ 252)) ^ 2
  outer + (√(ε + 2 ^ (-193 : ℝ) + e + (1.048 * Z) ^ (4095 / 4096 : ℝ)) + √(D / 2 ^ 251) + D / 2 ^ 250 + x) ^ 2
variable (D : Drift S) (table : Bool → Adaptive.After.Caller S → ℝ)
/-- The bound for the count that rel chooses. -/
def limit (σ : Seeded kem) (B : QuantumAdversary F S) (rel : Bool) (ε δ γ : ℝ) (q d h M : ℕ) (n : L.Place → ℕ) (u : ℕ) : ℝ :=
  let A := central F B.shadow
  bound (d * q + Adaptive.calls (q + h) M) ε (advCollision F B.shadow) (beside F σ n u B q d h) (under F σ n u B δ γ q d h M)
    (table rel A + Adaptive.After.advGenerator rel D A + Adaptive.After.advLock rel D A)
    ((if rel then 2 ^ (1.21 : ℝ) else 1) * Adaptive.After.advForgery rel D A)
/-- The five counts. -/
def Bounds (Correct : Evaluator → ℝ → Prop) : Prop :=
  ∀ (E : Evaluator) (L : Line) (kem : Kem) (σ : Seeded kem) (F : Prims E L kem.CT) (B : QuantumAdversary F S) ε δ γ q d h M n u,
  Sized L → 0 ≤ ε → Correct E ε → kem.Fails δ → kem.Spread γ → Capped F B q d h M n u →
  8 * (q + (h + 2 ^ 10 * ∑ r, n r)) * (d + 1) < 2 ^ 256 → M ≤ 2 ^ 200 → let A := B.shadow; let l := limit F D table σ B
  forge F S .opened A ≤ l false ε δ γ q d h M n u ∧ forge F S .answered A ≤ l true ε δ γ q d h M n u ∧
  forgeBy F S Answered A ≤ l true ε δ γ q d h M n u ∧ forgeBy F S Opens A ≤ l true ε δ γ q d h M n u ∧
  forgeBy F S Clear A ≤ l true (2 * ε) δ γ q d h M n u
def Altered : Prop := Bounds Adaptive.After.dealt Adaptive.After.Dealt.table Tamper.Correct
def AfterIdeal : Prop := Bounds Adaptive.After.drawn Adaptive.After.Ideal.table IdealKeygen.Correct
end Graupel.Reshare.Moves.Steady
