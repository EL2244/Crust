import MoulinHelped.Statement
/-! # Helped Moulin: the game with tests of a verdict

This game is that of `MoulinHelped/Model/Game` with one change: the move peek, which shows the step that a four-round phase would send on a
reply and changes nothing, also shows whether the verdict on this reply passes. It answers with the step commit, which no such phase
sends, if the verdict fails. Each test is one guess at 8 values modulo q, so the bound gains a term for tests.

The move is the one bit that a copy of a signer shows when it tests Verdict beside a signer that is never copied. The game has no
copies, and no claim in this folder covers one: a copy also sends messages, and a copy of the only honest signer gives the key. The
step from copies to this game belongs to the sealed layer (`MoulinHelped/Sealed`), where tests by copies that took another reply in an
earlier round are no moves of this game and have a term of their own. -/
open Common Common.Hop MoulinMajority MoulinMajority.IdealSigner MoulinMajority.Reduction MoulinHelped.Clean
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora X)
universe u
variable {G : Setup} {α : Type} {m : Type → Type u} [Monad m] (η : Hooks G m)

/-- The step that a fast session would send next, or commit if its test fails on the last padded message y. The state does not change. -/
def State.peekProbed (a : OnlineRun G) (s : State G) (y : Vals) : PostCommit G Unit → m Step
  | .ask z k => do State.peekProbed a s y (k (← η.lift (s.serve a z)).1)
  | .send f _ => pure (if f.holds y then f.step else .commit)
  | _ => pure .other
/-- The answers of Model/Game, but for peek. -/
def State.answerProbed : (x : OnlineMove G) → State G → m (x.Reply × State G)
  | .peek c r, s => do
    let (some a, some k) := (s.runs[c]?, s.fast.waits.lookup c) | pure (.other, s)
    (·, s) <$> State.peekProbed η a s ((s.fast.marks.lookup (a.party, a.transcript)).getD 0) (k r 0)
  | x, s => State.answer η x s
/-- The steps of Model/Game around these answers. -/
def modeProbed {m : Type → Type 1} [Monad m] (η : Hooks G m) (first : World G → PrepRun G → PrepResult G → m (Party G → OutputShares)) :
    Mode G (StateT (State G) m) := { mode η first with online := State.answerProbed η }
/-- How the game answers a move. -/
abbrev coreProbed : (x : Move G) → GameState G → X (x.Reply × GameState G) := host (modeProbed realHooks fun _ _ _ => pure 0)
/-- The game, whose verdict is the step last. -/
def gameProbed (last : α → State G → X Bool) : Game Unit (Move.Reply (G := G)) α :=
  .on Ora.law (pure ((), GameState.init)) coreProbed fun a z => last a z.2
/-- The moves that test. -/
def Move.isPeek : Move G → Bool | .online (.peek ..) => true | _ => false
/-- The simulator of Model/Claims, which answers a test from the message that it formed. -/
def simulatorProbed (G : Setup) : Layer Unit (Move.Reply (G := G)) Win Unit MoulinMajority.IdealSigner.Call.Reply Box.Output :=
  { simulator G with host := fun x z => lowered (host (modeProbed Sim.hooks Sim.firstCommit) x z) }
namespace KeyOnly
/-- The adversary with this simulator, seen from one key. -/
def innerProbed (G : Setup) (all : Bool) (κ : ℕ) (A : Adversary G Win) : Caller :=
  (oneKey G.caps κ).run ((simulatorProbed G).run fun i => trim all <$> A i)
/-- The advantage of the forger for one key, and that of the finder if keys and shares count. -/
def advantageProbed (G : Setup) (all : Bool) (κ : ℕ) (A : Adversary G Win) : ℝ :=
  nma (forger G.caps (innerProbed G all κ A)) + if all then recover (finder G.caps (innerProbed G all κ A)) else 0
/-- The bound of Model/KeyOnly, with one more term for P tests. -/
def boundTested (G : Setup) (all : Bool) (A : Adversary G Win) (P : ℕ) (e : ℝ) : ℝ := P / 2 ^ 183 +
  (G.maxRuns / 2 ^ 329 + G.maxRuns / 2 ^ 169 + ∑ κ ∈ range G.maxKeys, (1.07 * (advantageProbed G all κ A + e) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133))
/-- The bound on a win on mu, and on a win on the message, which adds the chance of two messages with one mu. -/
def WinsTested (G : Setup) (A : Adversary G Win) (P : ℕ) (e e' : ℝ) : Prop := ∀ all,
  (gameProbed (stock all true)).chance A ≤ boundTested G all A P e ∧ (gameProbed (stock all false)).chance A ≤ boundTested G all A P e + e'
/-- A coarser form, which counts all M moves. -/
def boundProbed (G : Setup) (all : Bool) (A : Adversary G Win) (M : ℕ) (e : ℝ) : ℝ := M / 2 ^ 182 +
  (G.maxRuns / 2 ^ 329 + G.maxRuns / 2 ^ 169 + ∑ κ ∈ range G.maxKeys, (1.07 * (advantageProbed G all κ A + e) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133))
/-- The two wins under it. -/
def WinsProbed (G : Setup) (A : Adversary G Win) (M : ℕ) (e e' : ℝ) : Prop := ∀ all,
  (gameProbed (stock all true)).chance A ≤ boundProbed G all A M e ∧ (gameProbed (stock all false)).chance A ≤ boundProbed G all A M e + e'
/-- The simulator, which first trims the adversary's output. -/
def trimmedProbed (G : Setup) (all : Bool) := { simulatorProbed G with last := fun o z => (simulatorProbed G).last (trim all o) z }
/-- The forger as one layer, as in Model/Solvers. -/
def forgingProbed (G : Setup) (all : Bool) (κ : ℕ) := let C := G.caps
  (trimmedProbed G all).comp ((oneKey C κ).comp ((coreFor C).comp (solverFor C fun o _ => o.1.getD ([], ⟨[], 0, fun _ => false⟩))))
end KeyOnly
/-- The reduction for key number κ, as in MoulinHelped/Statement. -/
def forgerProbed (G : Setup) (κ : ℕ) (A : Adversary G Win) : Ladder.KeyOnly .rom := KeyOnly.forger G.caps (KeyOnly.innerProbed G false κ A)
end MoulinHelped
