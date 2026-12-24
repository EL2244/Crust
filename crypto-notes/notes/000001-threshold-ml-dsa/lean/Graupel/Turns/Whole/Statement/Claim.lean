import Graupel.Statement.LastMessage.Spare
import Graupel.Statement.Quantum
import Graupel.Turns.Whole.Statement.Layers.Masks
import Graupel.Turns.Whole.Statement.Layers.Thin
import Graupel.Turns.Whole.Statement.Solvers
/-! # Graupel with tokens and by turns: the claims

The claims are for forms 1 and 3 in the random oracle model, with a dealt key and static corruption of at most f parties,
1 ≤ f < T ≤ N ≤ 128. Any f + 1 records give the key, whatever T is. The premise on the evaluator, the caps and the form of
the bound are those of Graupel/Statement/Claim, and the factor 2 ^ 1.21 on key-only forgery is that of the count at
Graupel's last message. Opening/Claim counts earlier for keys with no approvers, with no such factor. An evaluator that
passes no block meets the premise, so no rate of signing follows from these claims.

The tokens add 2 ^ (-131.9) inside the power. It bounds 2 ^ 60 (2 ^ (-192) + 2 ^ (-250) + 2 ^ (-254)) + 2 ^ (-9000): a guess at
a token, a wrong reading of a string or a hit on a string for each attempt under the cap of the model, and two strings with
equal masks. So the bound is never under ε + 2 ^ (-131.8). The solvers of the lock read up to 14,220 places, on 56 of the 64 lines of a matrix, where a
member reads 41 lines.

No member holds an unlock string, so the bound has no term for the search for one. The reductions
try one string at most for each attempt, since an honest member tests one reply for each batch and attempt. This uses the memory of batch identifiers that Protocol names.
At 2 ^ 128 oracle calls, up to 2 ^ 128 messages, ε = 2 ^ (-130.91) and all advantages at zero, the bound lies between
2 ^ (-130.3) and 2 ^ (-130.26), and under 2 ^ (-127.7) with approvers (computed, with no claim). These are floors, for a dealer with direct draws (see KeySeed).
The terms on the PRF hold a search for a key of 256 bits, which no count of oracle calls
bounds. Terms of 2 ^ (-128) give 2 ^ (-127.7) with no approvers and 2 ^ (-125.9) with them, and a quantum search gives near
2 ^ (-96) at D = 2 ^ 160 (a guess at the generic attack). With approvers and T = f + 1, one key of a pair is enough to
forge. The count n also reads the number M of messages, refused ones included, and this moves the floor from about
2 ^ 160 messages on (computed). The inputs of the PRF here name the size of a token and the guard on z (see OneSize in Costs, and Streams, for a PRF without
them). With approvers the PRF enters three times, and the term on openers is (qH + 2 ^ 13 M) / 2 ^ 383. The bounds of this file end in the design's own
generator. Approvals is read in the real game.

Costs counts the calls of the reductions and lists the work that no claim counts. Corollaries puts standard problems in
the place of the generator and of key-only forgery.

Not covered: form 0 (see Graupel/Turns/Crew), the count at a pass (see Pass/Claim), quantum calls against approvals,
seeded dealers (see Graupel/KeySeed), tampered dealers, devices whose approval keys leak, the strong and one-more forms, key generation and resharing. -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Finset Function Common Common.Threshold
open Graupel.Proof Graupel.Proof.Two.Whole.Wide Graupel.Reductions
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {α : Type}

/-! ## The reductions -/
section
variable (A : Adversary F Z (Forgery types))
/-- The adversary against the game on single attempts. Its output is dropped if the locks were sent on its message. -/
def watched := (Tokens.watch (rosters E Z C) caps).run ((toWide F Z C).run A)
/-- The same against the signer with tokens. -/
def central := Two.Up.Tokens.Held.caller (rosters E Z C) caps 0 ((Tokens.toHanded (rosters E Z C) (links F Z C) caps _).run
  ((Tokens.control (rosters E Z C) (links F Z C) caps _).run (watched F Z C A)))
/-- The same against Graupel's ideal signer. The flag stands for a reply that passes on an attempt that is shut and for a wrong reading of
the string. raised is the output after it: a win for the solvers of the lattice problems, and no output for the forger. -/
def carried (raised : Sign.Output) :=
  (Sign.Tokens.toTokens engine raised).run ((Sign.Tokens.ownMasks engine).run (central F Z C A))
/-- The same, once the table is uniform. -/
def tableless (raised : Sign.Output) := (toCore engine.toEngine).run (carried F Z C A raised)
/-- The same, once the blocks are fresh. -/
def freshBlocks (raised : Sign.Output) := toInner.run (tableless F Z C A raised)
/-- The advantage against ring-LWE under the opening key. -/
def advOpening : ℝ := advantage openingLwe (Sign.Tokens.toOpening.run (carried F Z C A Sign.Tokens.flag) ())
/-- The advantage against circular security. -/
def advCircular : ℝ := advantage circular (Sign.Tokens.toCircular.run (carried F Z C A Sign.Tokens.flag) ())
/-- The advantage against the generator. -/
def advGenerator : ℝ :=
  advantage generator ((Sign.Tokens.toBlocks caps engine).run (tableless F Z C A Sign.Tokens.flag) ())
/-- The sum of the five advantages against the lock's module-LWE, one for each lock secret. -/
def advLock : ℝ := ∑ m, advantage lockLwe ((Lock.reduction (Sign.setup caps engine) m).run
  ((Sign.Tokens.toLock caps engine).run (freshBlocks F Z C A Sign.Tokens.flag)) ())
/-- The terms on the lattice problems of the evaluation and the lock, and the price of guesses at tokens. -/
def machinery : ℝ := advOpening F Z C A + advCircular F Z C A + advGenerator F Z C A + advLock F Z C A + 2 ^ (-131.9 : ℝ)
/-- Key-only forgery against the stock verifier of ML-DSA-65, as in the count at Graupel's last message. -/
def advForgery : ℝ := World.rom.nma65 true ((LastMessage.toForger caps engine).run (freshBlocks F Z C A none))
/-- The terms on the PRF under the pairs' keys and on the hash. -/
def outer : ℝ := advPairPrf F Z C (clean F Z) A + advCollision F Z C A
end

/-! ## The claims -/
/-- A makes at most qH oracle calls and sends at most M messages. -/
def Bounded (A : Adversary F Z α) (qH M : ℕ) : Prop :=
  ∀ x, Law.Calls Move.isOracle (A x) qH ∧ Law.Calls (!Move.isOracle ·) (A x) M
/-- The count n that the bound's terms on oracle calls read. It is a figure of the proof. -/
def calls (qH M : ℕ) : ℝ := 2 * qH + 2 ^ 22 * M + 2 ^ 66
/-- The bound for the count n. It is Graupel's bound with two terms in the place of n / 2 ^ 255. The square pays for
collisions on 512 bits, and the next term for calls that meet one of about 2 ^ 64 values of 384 bits. -/
def tokensBound (n ε outer machinery core : ℝ) : ℝ :=
  outer + ε + (1.048 * (machinery + n ^ 2 / 2 ^ 512 + n / 2 ^ 317 + rejection core)) ^ (4095 / 4096 : ℝ)
/-- The bound for a quantum adversary, where D is the product of depth and calls in superposition, plus the count of the
classical bound. It is Graupel's bound with D / 2 ^ 315 in the place of D / 2 ^ 252. -/
def quantumTokensBound (D ε outer machinery core : ℝ) : ℝ :=
  let Z := (√(machinery + rejection core) + √(D / 2 ^ 315)) ^ 2
  outer + (√(ε + 2 ^ (-193 : ℝ) + (1.048 * Z) ^ (4095 / 4096 : ℝ)) + √(D / 2 ^ 316) + D / 2 ^ 250) ^ 2
/-- The sizes that the scheme allows. -/
def Sizes.Fit (Z : Sizes) : Prop := 1 ≤ Z.f ∧ Z.f + 1 ≤ Z.T ∧ Z.T ≤ Z.N ∧ Z.N ≤ 128
/-- At both counts, a forger wins only if a member went on without the approval of an honest approver, or within
the bound. -/
def UnlessBarred : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (moment : Moment) (ε : ℝ)
  (A : Adversary F Z (Forgery types)) (qH M : ℕ), Z.Fit → #C ≤ Z.f → 0 ≤ ε → E.Correct ε → Bounded F Z A qH M →
  chance F Z (goal F Z moment) C A ≤ chance F Z (barred F Z) C A +
    tokensBound (calls qH M) ε (outer F Z C A) (machinery F Z C A) (2 ^ (1.21 : ℝ) * advForgery F Z C A)
/-- The same in the quantum random oracle model, for q calls in superposition in d layers, h classical oracle calls and M
messages. The terms are those of the adversary's classical shadow. No claim bounds the first term for a quantum
adversary, so this is a bound on forgery only if no approver is allowed (MembersAlone). -/
def QuantumUnlessBarred : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (moment : Moment) (ε : ℝ)
  (B : Quantum.Attacker (Given E) (Move (scheme F Z)) Move.Reply (Forgery types)) (q d h M : ℕ), Z.Fit → #C ≤ Z.f → 0 ≤ ε →
  E.Correct ε → B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
  let A : Adversary F Z (Forgery types) := B.shadow
  chance F Z (goal F Z moment) C A ≤ chance F Z (barred F Z) C A + quantumTokensBound (d * q + calls (q + h) M) ε
    (outer F Z C A) (machinery F Z C A) (2 ^ (1.21 : ℝ) * advForgery F Z C A)
/-- If no approver is allowed, no member is barred. -/
def NoApprovers : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (α : Type)
  (A : Adversary F Z α), Z.approvers = false → chance F Z (barred F Z) C A = 0
/-- So with no approvers both bounds hold with no further term. -/
def MembersAlone : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (moment : Moment) (ε : ℝ),
  Z.Fit → #C ≤ Z.f → 0 ≤ ε → E.Correct ε → Z.approvers = false →
  (∀ (A : Adversary F Z (Forgery types)) qH M, Bounded F Z A qH M → chance F Z (goal F Z moment) C A ≤
    tokensBound (calls qH M) ε (outer F Z C A) (machinery F Z C A) (2 ^ (1.21 : ℝ) * advForgery F Z C A)) ∧
  ∀ (B : Quantum.Attacker (Given E) (Move (scheme F Z)) Move.Reply (Forgery types)) q d h M,
    B.Caps Move.isOracle 1 q d h → (∀ x, Law.Calls (!Move.isOracle ·) (B.shadow x) M) →
    let A : Adversary F Z (Forgery types) := B.shadow
    chance F Z (goal F Z moment) C A ≤ quantumTokensBound (d * q + calls (q + h) M) ε
      (outer F Z C A) (machinery F Z C A) (2 ^ (1.21 : ℝ) * advForgery F Z C A)
/-- The price of a search for the keys of a mask or for an opener. -/
def search (qH M : ℕ) : ℝ := qH / 2 ^ 256 + (qH + 2 ^ 13 * M) / 2 ^ 383
/-- Approvals: an honest member goes on past its openers, while the approval of an honest approver is missing, only if
a PRF is broken or a search succeeds. -/
def Approvals : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (α : Type)
  (A : Adversary F Z α) (qH M : ℕ), Bounded F Z A qH M → chance F Z (barred F Z) C A ≤
    advPairPrf F Z C (barred F Z) A + advApprovalPrf F Z C (barred F Z) A + search qH M
/-- Unforgeability at both counts. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (C : Finset Party) (moment : Moment) (ε : ℝ)
  (A : Adversary F Z (Forgery types)) (qH M : ℕ), Z.Fit → #C ≤ Z.f → 0 ≤ ε → E.Correct ε → Bounded F Z A qH M →
  chance F Z (goal F Z moment) C A ≤ tokensBound (calls qH M) ε
    (outer F Z C A + advPairPrf F Z C (barred F Z) A + advApprovalPrf F Z C (barred F Z) A + search qH M)
    (machinery F Z C A) (2 ^ (1.21 : ℝ) * advForgery F Z C A)
end Graupel.Turns.Whole
