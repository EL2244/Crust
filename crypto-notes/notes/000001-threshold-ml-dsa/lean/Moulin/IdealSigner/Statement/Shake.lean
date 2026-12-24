import Common.Hops.Statement.ShortStream
import Moulin.IdealSigner.Statement
import Moulin.IdealSigner.Statement.Masks
/-! # The ideal signer with ExpandA computed from SHAKE128

Here the matrix is not one answer of an oracle. A random function gives the streams that ExpandA reads, the signer and
the verifier compute `A` from 30 of them as FIPS 204 does (`Fips204.Streams`), and the adversary calls that function. The claim
covers the game on `μ`, and the whole game with the parties' mask sampler and new messages.

Limits. A stream is cut at 1,344 bytes, and one that runs out is filled with zeros for signer and verifier alike. The game in
which the standard reads on, or stops after 448 turns or more, differs only if one of the 30 streams under the honest `ρ` runs
out, and it is not the one bounded. At the least bound that the standard allows, 298 turns, streams run out far more often. Later bytes and other inputs of SHAKE128 are not offered. SHAKE128 enters on the left side alone: the problems on
the right hand the solver a matrix that is drawn apart from `ρ`, while the proof in `proofs/moulin-signing.md` gives the key-only forger `ρ` and
SHAKE128. The protocol theorems that rest on this ideal signer keep ExpandA as one answer. A quantum solver simulates a third oracle of its own, on streams
that do not run out. -/
noncomputable section
namespace Moulin.IdealSigner.Shake
open Common ExpandA

/-- The signer's oracles, with `A` computed from streams. -/
def typed : (z : Oracle) → Prog (Spot ⊕ Oracle) (With Oracle.Answer) z.Answer
  | .expandA rho => expandA shake rho | z => call (Sum.inr z)
/-- The adversary makes all calls of the earlier game but those for a whole matrix. -/
def Plain (c : Call) : Prop := ∀ rho, c ≠ .oracle (.expandA rho)
/-- The oracle calls: SHAKE128, `H` and the hash of the weights. -/
abbrev mark : Ask Plain → Bool := Ask.isOra Call.isOracle
/-- The layer that answers calls of SHAKE128 from whole matrices. -/
abbrev toMat := narrow Unit Call.Reply Output Plain (.oracle <| .expandA ·) fun _ A => A
variable (C : Caps) (A : Unit → Prog (Ask Plain) (Ask.Reply Call.Reply) Output)
/-- The bound `y` holds for the game on `μ`. With the factor for the sampler it holds for that game with the parties' masks, and
with the term for two messages with one `μ` for the whole game. In each, `plusShort` adds the price of short streams, whose
values `ExpandA.Price` gives, and counts 30 streams for each step of the game, which is more than the game reads. -/
def Under (v : Gains) (M : ℕ) (y : ℝ) : Prop := let n := 30 * (M + 2); let c := Real.exp ((1 + C.resharings) / 2 ^ 88)
  (widen (game C .mu) Plain typed).chance A ≤ plusShort v n y ∧
  (widen (gameSampled C .mu) Plain typed).chance A ≤ plusShort v n (c * y) ∧
  (widen (gameSampled C .message) Plain typed).chance A ≤ plusShort v n (c * (y + v.collide 2 (64 * (M + 2)) (1 / 2 ^ 512)))
/-- The two bounds of `IdealSigner.Secure`, for the adversary under `toMat`. The terms `search` and `collide` count two calls for a
call, as that layer does. -/
def Secure (α : ℝ) (v : Gains) (M : ℕ) : Prop :=
  Under C A v M (bound C.resharings C.attempts α (toForgery C (toMat.run A) + v.search 2 (64 * (M + 2)) (1 / 2 ^ 512))) ∧
  Under C A v M (bound C.resharings C.attempts α (toLattices C (toMat.run A)))
/-- **Classical adversaries** with `n` oracle calls. -/
def Classical : Prop := ∀ C α A n M, Range C α → (∀ i, Law.Calls mark (A i) n) → Sends mark A M → n + M ≤ 2 ^ 256 →
  Secure C A α (Gains.counted n) M
/-- **Quantum adversaries** with `n` calls in superposition in `d` layers and `h` classical calls. -/
def Quantum : Prop := ∀ C α (A : Quantum.Attacker Unit _ (Ask.Reply Call.Reply (ok := Plain)) Output) n d h M, Range C α →
  A.Caps mark 1 n d h → Sends mark A.shadow M → n + h + M ≤ 2 ^ 256 → Secure C A.shadow α (Gains.quantum n d h) M
/-- The solver with the last step `last`, around an adversary on streams, is a quantum algorithm as in `IdealSigner.Light`. It
makes two calls for an oracle call, 128 for a message, and four for a slot in the usual model. These counts include calls of its
private oracles. -/
def Light {β : Type} (last : Output → Instance → State × Table → Code β) : Prop :=
  Hop.Reduction (toMat.comp (reduction C last)) mark (fun _ => true) (fun A => (reduction C last).run (toMat.run A))
    (fun u => (u.2.1, u.2.2.2)) (fun d => {x | d.2 x ≠ none}.encard ≤ (16 * C.attempts : ℕ))
    (fun d x => (narrowAns (.oracle <| .expandA ·) (fun _ A => A) () x).via (Hop.readsBoth reading d)) [Full, Out, Mat, Weights] 2 128 4
/-- **The solvers are cheap.** -/
def Cheap : Prop := ∀ C, Light C lastForgery ∧ Light C lastKey ∧ Light C lastVerdict ∧ Light C lastTarget
end Moulin.IdealSigner.Shake
