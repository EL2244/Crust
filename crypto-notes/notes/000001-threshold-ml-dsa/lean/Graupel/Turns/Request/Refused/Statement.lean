import Common.Threshold.Refused.Statement
import Graupel.Turns.Request.Statement.Release
import Graupel.Witness.RunSpec
/-! # Graupel on request, when a refused command to reshare counts for nothing

In the game on request, with one committee and a dealer, the parties refuse each command to reshare and keep their state
and store. The common game logs such a command as consent, so one of them toward a committee that the model does not bear,
beside T - 1 corrupt members, makes the key count as lost. Here the goals are read on the log without these commands (the
stricter win of Common/Threshold/Refused). The refusal is the reply refused, and the forecast is the constant true. The
bounds hold with the same terms and counts, read at the relay of the adversary behind the sieve. The sieve runs the
adversary once, answers commands to reshare and moves that the game refuses by itself, and passes the other moves on. For
each move it counts blocks and attempts. It keeps the whole log, and this memory and work are not counted. As written it reads the log at each
move, about 2 ^ 127 reads at 2 ^ 64 moves.
Its test of the cap on attempts, which the solvers decide too, costs more as written: about 2 ^ 140 steps by
sorting and 2 ^ 194 by pairs (Adaptive/Quantum/Statement/StrongClaim). Counters with indexed sets make the work constant
for each move.
The sieve stands above the relay, so its log also holds each request for a share and each order, which M does not count
and no cap limits, and the figure for the relay's memory in Request/Statement/Claim does not bound it. The model, the
premises and the other limits are those of Request/Statement. Request/Carried/Statement has the forms with standard problems at the opening and at the locks.
The forms with standard problems at a pass, and the forms with a dealer on seeds and
after key generation (Turns/Keys), are not restated. -/
noncomputable section
namespace Graupel.OnRequest.Refused
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {α : Type}

/-- The reply refused, forecast for each command to reshare. -/
def refusal : Refusal (scheme F T N) := { no := Sent.same .refused }
/-- The adversary A behind the sieve. -/
def behind (A : Player F T N α) : Player F T N α := ((model F T N).sieve (refusal F T N) C).run A
/-- The quantum program that runs B behind the sieve, on the registers of B. -/
def quantumBehind (B : QuantumPlayer F T N α) : QuantumPlayer F T N α := B.inside ((model F T N).sieve (refusal F T N) C)
/-- The chance that A reaches a goal of Graupel's game, read on the log without refused commands to reshare. -/
def success (win : Goal (Graupel.scheme F T N) α) (A : Player F T N α) : ℝ :=
  (model F T N).adv (.random Oracle.dist) C (((rule F T N).goal win).heeded (Sent.same .refused)) A
/-- A forgery on a message that does not count as signed at the given moment. -/
def forge (moment : Moment) := success F T N C (goal F T N moment)
/-- One signature more than there are attempts whose locks all honest signers sent. -/
def forgeMore := success F T N C ((Graupel.model F T N).oneMore (answered F T N))
/-- A signature whose commitment hash no such attempt picked, or two signatures with one hash. -/
def forgeStrong := success F T N C fun y g => do pure ((← unmarked F T N y.1 g) ∨ (← twice F T N y g))
/-- A forgery on a message with no pass. This is OnRequest.forgeWith written out, with the stricter goal in its last line. -/
def forgeWith (ent : Keys → Config (Graupel.scheme F T N) → (x : Move (scheme F T N)) → x.Reply → List Release.Entry)
    (A : Player F T N (Forgery types)) : ℝ := (Env.random Oracle.dist).Pr do
  let κ ← keyGen; let y ← dealing F T N C κ
  let r ← (A y.1).serve (noting F T N (ent κ)) y.2
  ((rule F T N).goal (Release.goal F T N r.2.2)).heeded (Sent.same .refused) r.1 r.2.1
/-- With the value and the bit read from ciphertexts, and in the clear. -/
def forgePass := forgeWith F T N C fun _ => entries F T N
def forgeClear := forgeWith F T N C (clearEntries F T N)

/-- The scheme never reshares and meets the condition of the common claim. Each stricter chance is the chance behind the
sieve. The log without refused commands, read as a log of Graupel, is Graupel's log without refused commands, so these
goals are those of Graupel/Heeded. -/
def Transfers : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party),
  (scheme F T N).NeverReshares (Sent.same .refused) ∧ (model F T N).Foretold (refusal F T N) C ∧
  (∀ α (win : Goal (Graupel.scheme F T N) α) A, success F T N C win A = OnRequest.success F T N win C (behind F T N C A)) ∧
  (∀ A, forgePass F T N C A = OnRequest.forgePass F T N C (behind F T N C A) ∧
    forgeClear F T N C A = OnRequest.forgeClear F T N C (behind F T N C A)) ∧
  ∀ w : Log (scheme F T N), (rule F T N).log (w.heeded (Sent.same .refused)) = ((rule F T N).log w).heeded Output.refused
/-- Each stricter chance is at least the chance in the game as it stands. At the end of each play a holding is protected
exactly if it was born and fewer than its threshold of members are corrupt, and its line is that holding alone. -/
def NoLoss : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party),
  (∀ moment A, OnRequest.forge F T N moment C A ≤ forge F T N C moment A) ∧
  (∀ A, OnRequest.forgeMore F T N C A ≤ forgeMore F T N C A) ∧ (∀ A, OnRequest.forgeStrong F T N C A ≤ forgeStrong F T N C A) ∧
  (∀ ent A, OnRequest.forgeWith F T N ent C A ≤ forgeWith F T N C ent A) ∧
  ∀ α (A : Player F T N α), Leaves (fun r => let w := r.2.log.heeded (Sent.same .refused); ∀ strict h,
    ((model F T N).Protects w strict h ↔ w.Born h ∧ (model F T N).Fit w h) ∧
    ∀ h', (model F T N).Line w strict h h' ↔ h' = h) ((model F T N).play C A)
/-- One command to reshare to party i, toward a committee with no member and threshold 0, then a forgery with unbounded time. -/
def spoiler (i : Party) (msg : Bytes) : Player F T N (Forgery types) := fun y => do
  let _ ← call (Move.step (S := scheme F T N) i 0 (.inl (.reshare ⟨y.1.pk, committee T N⟩ ⟨0, ∅, ()⟩ (.inr (0, ∅)))))
  atOnce F T N (fun y => Control.breaker F T N y.1.pk msg) y
/-- Witness: the stricter game is won after a refused command, at both moments. -/
def Won : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) i msg moment, #C < T →
  forge F T N C moment (spoiler F T N i msg) = 1
/-- The bound of Graupel.OnRequest.Unforgeable. -/
def Unforgeable : Prop := ForClassical _ fun F T N C ε A qH M => let A' := relay F T N (behind F T N C A)
  forge F T N C .opened A ≤ bound (calls qH M) ε (Graupel.advPrf F T N C A' .opened + advCollision F T N C A')
    (Graupel.advOpening F T N C A' + Graupel.advCircular F T N C A' + Graupel.advGenerator F T N C A' +
      Graupel.advLock F T N C A') (Graupel.advForgery F T N C A')
/-- The bound of Graupel.OnRequest.UnforgeableAtLocks. -/
def UnforgeableAtLocks : Prop := ForClassical _ fun F T N C ε A qH M => let A' := relay F T N (behind F T N C A)
  forge F T N C .answered A ≤ bound (calls qH M) ε (Graupel.advPrf F T N C A' .answered + advCollision F T N C A')
    (LastMessage.machinery F T N C A') (2 ^ (1.21 : ℝ) * LastMessage.advForgery F T N C A')
/-- The bound of Graupel.OnRequest.OneMoreUnforgeable. -/
def OneMoreUnforgeable : Prop := ForClassical _ fun F T N C ε A qH M => ∀ n, (∀ x, Leaves (·.2.2.length ≤ n) (A x)) →
  let A₀ := relay F T N (behind F T N C A); let A' := OneMore.packed F T N n A₀
  forgeMore F T N C A ≤ OneMore.advMsis F T N C n A₀ + bound (calls (qH + 7 * n + 2 ^ 66) M) ε
    (OneMore.advPrf F T N C A' + advCollision F T N C A') (OneMore.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * OneMore.advForgery F T N C A')
/-- The bound of Graupel.OnRequest.StronglyUnforgeable. -/
def StronglyUnforgeable : Prop := ForClassical _ fun F T N C ε A qH M =>
  let A₀ := relay F T N (behind F T N C A); let A' := Marked.first F T N A₀; let n := calls (qH + 2 ^ 66) M
  forgeStrong F T N C A ≤ OneMore.advMsis F T N C 2 (Marked.both F T N A₀) + n ^ 2 / 2 ^ 387 + bound n ε
    (Marked.advPrf F T N C A' + advCollision F T N C A') (Marked.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Marked.advForgery F T N C A')
/-- The bound of Graupel.OnRequest.QuantumUnforgeable. -/
def QuantumUnforgeable : Prop := ForQuantum _ fun F T N C ε B q d h M =>
  let A' := (quantumRelay F T N (quantumBehind F T N C B)).shadow
  forge F T N C .opened B.shadow ≤ quantumBound (d * q + calls (q + h) M) ε
    (Graupel.advPrf F T N C A' .opened + advCollision F T N C A')
    (Graupel.advOpening F T N C A' + Graupel.advCircular F T N C A' + Graupel.advGenerator F T N C A' +
      Graupel.advLock F T N C A') (Graupel.advForgery F T N C A')
/-- The bound of Graupel.OnRequest.QuantumUnforgeableAtLocks. -/
def QuantumUnforgeableAtLocks : Prop := ForQuantum _ fun F T N C ε B q d h M =>
  let A' := (quantumRelay F T N (quantumBehind F T N C B)).shadow
  forge F T N C .answered B.shadow ≤ quantumBound (d * q + calls (q + h) M) ε
    (Graupel.advPrf F T N C A' .answered + advCollision F T N C A') (LastMessage.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * LastMessage.advForgery F T N C A')
/-- The bound of Graupel.OnRequest.QuantumOneMoreUnforgeable. -/
def QuantumOneMoreUnforgeable : Prop := ForQuantum _ fun F T N C ε B q d h M => ∀ n,
  (∀ x, Leaves (·.2.2.length ≤ n) (B.shadow x)) →
  let A := (quantumRelay F T N (quantumBehind F T N C B)).shadow; let A' := OneMore.packed F T N n A
  forgeMore F T N C B.shadow ≤ OneMore.advMsis F T N C n A + quantumBound (d * q + calls (q + (h + 7 * n + 2 ^ 66)) M) ε
    (OneMore.advPrf F T N C A' + advCollision F T N C A') (OneMore.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * OneMore.advForgery F T N C A')
/-- The bound of Graupel.OnRequest.QuantumStronglyUnforgeable. -/
def QuantumStronglyUnforgeable : Prop := ForQuantum _ fun F T N C ε B q d h M =>
  let A := (quantumRelay F T N (quantumBehind F T N C B)).shadow; let A' := Marked.first F T N A
  let n := calls (q + (h + 2 ^ 66)) M; let D := d * q + n
  forgeStrong F T N C B.shadow ≤ OneMore.advMsis F T N C 2 (Marked.both F T N A) + D * n / 2 ^ 379 + quantumBound D ε
    (Marked.advPrf F T N C A' + advCollision F T N C A') (Marked.machinery F T N C A')
    (2 ^ (1.21 : ℝ) * Marked.advForgery F T N C A')
/-- The bounds of Graupel.OnRequest.AtPass at ε, and those of Graupel.OnRequest.InClear at 2 ε. -/
def AtPass : Prop :=
  (ForClassical _ fun F T N C ε A qH M => let A' := relay F T N (behind F T N C A)
    let limit (ε : ℝ) := bound (calls qH M) ε (Release.advPrf F T N C A' + advCollision F T N C A')
      (Release.machinery F T N C A') (2 ^ (1.21 : ℝ) * Release.advForgery F T N C A')
    forgePass F T N C A ≤ limit ε ∧ forgeClear F T N C A ≤ limit (2 * ε)) ∧
  ForQuantum _ fun F T N C ε B q d h M => let A' := (quantumRelay F T N (quantumBehind F T N C B)).shadow
    let limit (ε : ℝ) := quantumBound (d * q + calls (q + h) M) ε (Release.advPrf F T N C A' + advCollision F T N C A')
      (Release.machinery F T N C A') (2 ^ (1.21 : ℝ) * Release.advForgery F T N C A')
    forgePass F T N C B.shadow ≤ limit ε ∧ forgeClear F T N C B.shadow ≤ limit (2 * ε)
end Graupel.OnRequest.Refused
