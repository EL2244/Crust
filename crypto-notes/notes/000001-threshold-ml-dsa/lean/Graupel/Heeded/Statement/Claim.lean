import Common.Threshold.Refused.Statement
import Graupel.Statement.StrongCorollaries
/-! # Graupel with one committee: the bounds on forgery when a refused command to reshare counts for nothing

In the game with one committee (Statement/Game) the parties refuse each command to reshare and keep their state. The
common game still logs such a command as consent. So the key counts as lost once the members told to move it toward a
committee that the model does not bear reach T together with the corrupt members: one command beside T - 1 corrupt
members, or T commands with none. No forgery counts after that. Here each goal is read on the log without these commands
(the stricter win of Common/Threshold/Refused). The refusal is the reply refused, which each such command gets, and the
forecast is the constant true.

The bounds below and in Release hold with the same terms and at the same counts, read at the adversary behind the sieve.
The sieve runs the adversary once. It answers commands to reshare, and moves that the game refuses, by itself, and passes
the other moves on. It keeps the whole log, and for each message it counts blocks and attempts and looks up corrupt
parties and used run numbers. This memory and work are not counted. As written it reads the whole log at each message,
about 2 ^ 127 reads at 2 ^ 64 messages.
Its test of the cap on attempts, which the solvers decide too, costs more as written: about 2 ^ 140 steps by
sorting and 2 ^ 194 by pairs (Adaptive/Quantum/Statement/StrongClaim). Counters with indexed sets make the work constant
for each move. The sieve keeps the counts of calls and messages, also as a
quantum program (Common.Threshold.Refused.counts), so the claims on the solvers' costs and quantum programs (Costs,
Solvers, StandardSolvers) apply at behind A and quantumBehind B, with the work that they leave uncounted.

The dealer on direct draws, the oracle model, static corruption, the caps, the premise on the evaluator, the floor of
each bound and the list of what the game leaves out are those of Graupel/Statement. This folder restates plain forgery at
four counts (first online round, last message, true release, and release in the clear), the one-more and strong forms at
the last message and at a release, the forms by lists and by points, the six bounds in the clear on the one-more, strong
and point forms, and the forms with standard problems for plain forgery and for the one-more and strong forms at the last
message. It does not restate the strong, one-more, list and point forms at a release with standard problems, lists in the
clear, or any form with a dealer on seeds. The games with resharing, tampered or generated keys, adaptive corruption,
disputes, turns or resets, and the games on the crate's calls, are other games, which this folder does not cover. The
folders Adaptive/Refused and Turns/Request/Refused treat two of them. -/
noncomputable section
namespace Graupel.Heeded
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}

/-! ## The stricter chances and the sieve -/
/-- The reply refused, forecast for each command to reshare. -/
def refusal : Refusal (scheme F T N) := { no := Output.refused }
/-- The adversary A behind the sieve. -/
def behind (A : Threshold.Adversary (scheme F T N) α) : Threshold.Adversary (scheme F T N) α :=
  ((model F T N).sieve (refusal F T N) C).run A
/-- The quantum program that runs B behind the sieve, on the registers of B. -/
def quantumBehind (B : Quantum.Attacker (Given E) (Move (scheme F T N)) Move.Reply α) :
    Quantum.Attacker (Given E) (Move (scheme F T N)) Move.Reply α := B.inside ((model F T N).sieve (refusal F T N) C)
/-- The chance that A reaches a goal of Graupel's game, read on the log without refused commands to reshare. -/
def success (win : Goal (scheme F T N) α) (A : Threshold.Adversary (scheme F T N) α) : ℝ :=
  (model F T N).adv (.random Oracle.dist) C (win.heeded Output.refused) A
/-- A forgery on a message that does not count as signed at the given moment. -/
def forge (moment : Moment) := success F T N C (goal F T N moment)
/-- One signature more than there are answered attempts. -/
def forgeMore := success F T N C ((model F T N).oneMore (answered F T N))
/-- A signature whose commitment hash no answered attempt picked, or two signatures with one hash. -/
def forgeStrong := success F T N C fun y g => do pure ((← unmarked F T N y.1 g) ∨ (← twice F T N y g))

/-! ## The condition, and what the stricter win says -/
/-- The scheme of this game refuses each command to reshare and meets the condition of the common claim, so each stricter
chance is the chance behind the sieve. At the end of each play the stricter win has no loss by commands: a holding is
protected exactly if it is the dealt key with its committee and fewer than T members are corrupt, and its line is that
holding alone. The bounds ask for fewer than T corrupt machines in all, so under them the dealt key is always protected.
The stricter chance of a forgery is at least the chance in Graupel's game, and Stricter in Release has the other goals. -/
def NoLoss : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party),
  (scheme F T N).NeverReshares Output.refused ∧ (model F T N).Foretold (refusal F T N) C ∧
  (∀ α (win : Goal (scheme F T N) α) A,
    success F T N C win A = (model F T N).adv (.random Oracle.dist) C win (behind F T N C A)) ∧
  (∀ α (A : Threshold.Adversary (scheme F T N) α), Leaves (fun r => let w := r.2.log.heeded Output.refused
    ∀ strict h, ((model F T N).Protects w strict h ↔ h = ⟨w.pub.pk, committee T N⟩ ∧ #{j ∈ C | j.val < N} < T) ∧
      ∀ h', (model F T N).Line w strict h h' ↔ h' = h) ((model F T N).play C A)) ∧
  ∀ moment A, Graupel.forge F T N moment C A ≤ forge F T N C moment A

/-! ## Forgery at the first online round and at the last message -/
/-- The bound of Graupel.Unforgeable. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N)
  (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M → let A' := behind F T N C A
  forge F T N C .opened A ≤ bound (calls qH M) ε (advPrf F T N C A' .opened + advCollision F T N C A')
    (advOpening F T N C A' + advCircular F T N C A' + advGenerator F T N C A' + advLock F T N C A') (advForgery F T N C A')
/-- The bound of Graupel.QuantumUnforgeable. -/
def QuantumUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumAdversary F T N) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A' : Adversary F T N := (quantumBehind F T N C B).shadow
  forge F T N C .opened B.shadow ≤ quantumBound (d * q + calls (q + h) M) ε (advPrf F T N C A' .opened + advCollision F T N C A')
    (advOpening F T N C A' + advCircular F T N C A' + advGenerator F T N C A' + advLock F T N C A') (advForgery F T N C A')
/-- The bound of Graupel.UnforgeableAtLastMessage. -/
def UnforgeableAtLastMessage : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : Adversary F T N) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M →
  let A' := behind F T N C A
  forge F T N C .answered A ≤ bound (calls qH M) ε (advPrf F T N C A' .answered + advCollision F T N C A')
    (LastMessage.machinery F T N C A') (2 ^ (1.21 : ℝ) * LastMessage.advForgery F T N C A')
/-- The bound of Graupel.QuantumUnforgeableAtLastMessage. -/
def QuantumUnforgeableAtLastMessage : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumAdversary F T N) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A' : Adversary F T N := (quantumBehind F T N C B).shadow
  forge F T N C .answered B.shadow ≤ quantumBound (d * q + calls (q + h) M) ε
    (advPrf F T N C A' .answered + advCollision F T N C A')
    (LastMessage.machinery F T N C A') (2 ^ (1.21 : ℝ) * LastMessage.advForgery F T N C A')

/-! ## The same with standard problems in place of two terms -/
/-- The bound of Graupel.UnforgeableWith, at both moments. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (moment : Moment) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Adversary F T N)
    (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N A qH M → let A' := behind F T N C A
  forge F T N C moment A ≤ bound (calls qH M) ε (advPrf F T N C A' moment + advCollision F T N C A')
    (staying F T N C A' moment + x ((telling F T N C moment).run A' ())) (factor moment * y ((forging F T N C moment).run A'))
/-- The bound of Graupel.QuantumUnforgeableWith, at both moments. -/
def QuantumUnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (moment : Moment) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (B : QuantumAdversary F T N)
    (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A' : Adversary F T N := (quantumBehind F T N C B).shadow
  forge F T N C moment B.shadow ≤ quantumBound (d * q + calls (q + h) M) ε (advPrf F T N C A' moment + advCollision F T N C A')
    (staying F T N C A' moment + x ((telling F T N C moment).run A' ())) (factor moment * y ((forging F T N C moment).run A'))
/-- The six claims of Graupel/Statement/Corollaries: MLWE and SelfTargetMSIS, or the stock signer, in place of key-only
forgery, and LWE modulo 769 in place of the generator. -/
def FromStandard : Prop := UnforgeableWith (advantage generator) advLattices ∧
  (∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith (advantage generator) (advStock passes pre S)) ∧
  UnforgeableWith advLwe (World.rom.nma65 true) ∧ UnforgeableWith advLwe advLattices ∧
  QuantumUnforgeableWith (advantage generator) advLattices ∧ QuantumUnforgeableWith advLwe advLattices

/-! ## The one-more and strong forms at the last message -/
/-- The bound of Graupel.OneMoreUnforgeable. -/
def OneMoreUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : ManyAdversary F T N) (qH M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
  let A₀ := behind F T N C A; let A' := OneMore.packed F T N n A₀
  forgeMore F T N C A ≤ OneMore.advMsis F T N C n A₀ + bound (calls (qH + 7 * n + 2 ^ 66) M) ε
    (OneMore.advPrf F T N C A' + advCollision F T N C A') (OneMore.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * OneMore.advForgery F T N C A')
/-- The bound of Graupel.QuantumOneMoreUnforgeable. -/
def QuantumOneMoreUnforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumManyAdversary F T N) (q d h M n : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  let A₀ : ManyAdversary F T N := (quantumBehind F T N C B).shadow; let A' := OneMore.packed F T N n A₀
  forgeMore F T N C B.shadow ≤ OneMore.advMsis F T N C n A₀ + quantumBound (d * q + calls (q + (h + 7 * n + 2 ^ 66)) M) ε
    (OneMore.advPrf F T N C A' + advCollision F T N C A') (OneMore.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * OneMore.advForgery F T N C A')
/-- The bound of Graupel.StronglyUnforgeableAtLastMessage. -/
def StronglyUnforgeableAtLastMessage : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : StrongAdversary F T N) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  let A₀ := behind F T N C A; let A' := Marked.first F T N A₀; let n := calls (qH + 2 ^ 66) M
  forgeStrong F T N C A ≤ OneMore.advMsis F T N C 2 (Marked.both F T N A₀) + n ^ 2 / 2 ^ 387 + bound n ε
    (Marked.advPrf F T N C A' + advCollision F T N C A') (Marked.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Marked.advForgery F T N C A')
/-- The bound of Graupel.QuantumStronglyUnforgeableAtLastMessage. -/
def QuantumStronglyUnforgeableAtLastMessage : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (B : QuantumStrongAdversary F T N) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A₀ : StrongAdversary F T N := (quantumBehind F T N C B).shadow; let A' := Marked.first F T N A₀
  let n := calls (q + (h + 2 ^ 66)) M; let D := d * q + n
  forgeStrong F T N C B.shadow ≤ OneMore.advMsis F T N C 2 (Marked.both F T N A₀) + D * n / 2 ^ 379 + quantumBound D ε
    (Marked.advPrf F T N C A' + advCollision F T N C A') (Marked.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Marked.advForgery F T N C A')
/-- The classical bound of Graupel.OneMore.UnforgeableWith. -/
def OneMoreWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : ManyAdversary F T N) (qH M n : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M ∧ Leaves (·.2.2.length ≤ n) (A x)) →
  let A₀ := behind F T N C A; let A' := OneMore.packed F T N n A₀
  forgeMore F T N C A ≤ OneMore.advMsis F T N C n A₀ + bound (calls (qH + 7 * n + 2 ^ 66) M) ε
    (OneMore.advPrf F T N C A' + advCollision F T N C A')
    (OneMore.advOpening F T N C A' + OneMore.advCircular F T N C A' + x ((OneMore.Solver.generator F T N C n).run A₀ ()) +
      OneMore.advLock F T N C A') (2 ^ (1.21 : ℝ) * y ((OneMore.Solver.forger F T N C n).run A₀))
/-- The quantum bound of Graupel.OneMore.QuantumUnforgeableWith. -/
def QuantumOneMoreWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (B : QuantumManyAdversary F T N) (q d h M n : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → B.Caps Move.isOracle 1 q d h →
  (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  let A₀ : ManyAdversary F T N := (quantumBehind F T N C B).shadow; let A' := OneMore.packed F T N n A₀
  forgeMore F T N C B.shadow ≤ OneMore.advMsis F T N C n A₀ + quantumBound (d * q + calls (q + (h + 7 * n + 2 ^ 66)) M) ε
    (OneMore.advPrf F T N C A' + advCollision F T N C A')
    (OneMore.advOpening F T N C A' + OneMore.advCircular F T N C A' + x ((OneMore.Solver.generator F T N C n).run A₀ ()) +
      OneMore.advLock F T N C A') (2 ^ (1.21 : ℝ) * y ((OneMore.Solver.forger F T N C n).run A₀))
/-- The choices of Graupel.OneMore.FromStandard. -/
def OneMoreFromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, OneMoreWith x y ∧ QuantumOneMoreWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → OneMoreWith x (advStock passes pre S)
/-- The classical bound of Graupel.Marked.UnforgeableWith. -/
def StrongWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : StrongAdversary F T N) (qH M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε →
  (∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M) →
  let A₀ := behind F T N C A; let A' := Marked.first F T N A₀; let n := calls (qH + 2 ^ 66) M
  forgeStrong F T N C A ≤ OneMore.advMsis F T N C 2 (Marked.both F T N A₀) + n ^ 2 / 2 ^ 387 + bound n ε
    (Marked.advPrf F T N C A' + advCollision F T N C A')
    (Marked.advOpening F T N C A' + Marked.advCircular F T N C A' + x ((Marked.Solver.generator F T N C).run A₀ ()) +
      Marked.advLock F T N C A') (2 ^ (1.21 : ℝ) * y ((Marked.Solver.forger F T N C).run A₀))
/-- The quantum bound of Graupel.Marked.QuantumUnforgeableWith. -/
def QuantumStrongWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (B : QuantumStrongAdversary F T N) (q d h M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → B.Caps Move.isOracle 1 q d h →
  (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A₀ : StrongAdversary F T N := (quantumBehind F T N C B).shadow; let A' := Marked.first F T N A₀
  let n := calls (q + (h + 2 ^ 66)) M; let D := d * q + n
  forgeStrong F T N C B.shadow ≤ OneMore.advMsis F T N C 2 (Marked.both F T N A₀) + D * n / 2 ^ 379 + quantumBound D ε
    (Marked.advPrf F T N C A' + advCollision F T N C A')
    (Marked.advOpening F T N C A' + Marked.advCircular F T N C A' + x ((Marked.Solver.generator F T N C).run A₀ ()) +
      Marked.advLock F T N C A') (2 ^ (1.21 : ℝ) * y ((Marked.Solver.forger F T N C).run A₀))
/-- The choices of Graupel.Marked.FromStandard. -/
def StrongFromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, StrongWith x y ∧ QuantumStrongWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → StrongWith x (advStock passes pre S)
end Graupel.Heeded
