import MoulinHelped.Model.CorrectFast
/-! # The sums of the online phase in four rounds open beside corrupt parties

The game keeps a note of each message of such a phase, with the vector that the adversary named for the pads that the
signer shares with corrupt signers. PadsCancel says that, for any set of corrupt parties, the messages of all honest
signers on one transcript, less these vectors, sum to their values on their additive shares. So no pad of the round is
left at the places that all honest signers show. BesideCorrupt extends the correctness of the phase to corrupt signers and
helpers that send the values of the program. It does not assume that the honest signers pass their own tests of the MACs.
A signer whose test fails sends zeros in the last round, and the bound covers that case.

Limits. PadsCancel holds by the way in which the game draws its ideal pads and says nothing on pads from a PRF. It tests
nothing at the places of an honest signer's own verdicts, so with all signers honest the half modulo q of the round of
verdicts is untested. The values of rounds 2 to 4 keep the pad of the deposit, which runs over all holders of the batch
and cancels only with the terms of the other holders. The second half of BesideCorrupt assumes honest rounding parties, so
it is void beside a corrupt party where all holders round. There nothing says that y is short, and the first half promises
no valid signature. No premise bounds the cap on runs, and the bound is at least 1 from 2^168 runs on. -/
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.SumsOpen
open Classical Finset Shared.Games Moulin.Proof MoulinHelped.Correct
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- The run after it has sent, the vector x that the adversary named, the message m, and the run's message before it, with
no place hidden. -/
structure Note (G : Setup) where (a : OnlineRun G) (x m last : Vals)
/-- The note of run number c, if it has sent a message. -/
def noteAt (s : State G) (c : ℕ) (x : Vals) : Response G → List (Note G)
  | .sent b => (s.runs[c]?.map fun a => ⟨a, x, b.sum, s.last a⟩).toList
  | _ => []
/-- The note of a move that took the state s to s'. -/
def notes (s s' : State G) : (x : Move G) → x.Reply → List (Note G)
  | .online (.fastSign _ _ _ x) => noteAt s' s.runs.length x
  | .online (.fastNext c _ x) => noteAt s' c x
  | _ => fun _ => []
/-- The game with its notes, newest first. The adversary's moves and replies are those of the game. -/
def noted {α : Type} (last : α → GameState G × List (Note G) → X Bool) : Game Unit (Move.Reply (G := G)) α :=
  .on Ora.law (pure ((), GameState.init, [])) (fun x z => (fun r => (r.1, r.2, notes z.1.2 r.2.2 x r.1 ++ z.2)) <$>
    host (mode realHooks fun _ _ _ => pure 0) x z.1) last
/-- The signer's own test of the MACs held. It can fail in the last round alone, and the signer then sends zeros. -/
def Note.Formed (n : Note G) : Prop := ∀ y ∈ n.a.log.head?, y.1.holds n.last
/-- The value of the round on the signer's additive shares. -/
def Note.share (n : Note G) : Vals := n.a.log.head?.elim 0 fun y => (y.1.body (additiveShares n.a.transcript.task n.a.party n.a.own.2)).sum
/-- The message is v, but for the places that the round does not show: the signer's own verdicts and places past the end. -/
def Note.Shows (n : Note G) (v : Vals) : Prop := ∃ y ∈ n.a.log.head?, n.m = y.1.shown v
/-- All honest signers have formed a message on one transcript, and some pad is left in the sum. -/
def PadLeft (l : List (Note G)) : Prop := ∃ (d : Transcript G) (n : Party G → Note G),
  (∀ j ∈ d.task.signers \ G.corrupt, n j ∈ l ∧ (n j).a.party = j ∧ (n j).a.transcript = d ∧ (n j).Formed) ∧ ¬ ∃ v : Party G → Vals,
    (∀ j ∈ d.task.signers \ G.corrupt, (n j).Shows (v j)) ∧ ∑ j ∈ d.task.signers \ G.corrupt, (v j - (n j).x) = ∑ j ∈ d.task.signers \ G.corrupt, (n j).share
/-- No pad is left at the places that all honest signers show. No premise on the setup is needed. -/
def PadsCancel : Prop := ∀ (G : Setup) (α : Type) (A : Adversary G α), (noted fun _ z => pure (decide (PadLeft z.2))).chance A = 0

/-- A phase as the coordinator sees it, with the vector of each signer in each round. -/
structure Phase (G : Setup) extends FastPhase G where (x₁ x₂ x₃ x₄ : Party G → Vals)
variable (b : Phase G)
/-- Run a as it was n rounds ago. -/
def back (a : OnlineRun G) (n : ℕ) : OnlineRun G := { a with transcript := ⟨a.transcript.task, a.transcript.past.drop n⟩, log := a.log.drop n }
/-- Honest signer j holds the shares o j and has sent its four messages in turn. The coordinator and each corrupt signer
formed their values as j does, and a corrupt signer may keep the places of its own verdicts. -/
def Phase.Sent (s : State G) (l : List (Note G)) (o : Party G → OutputShares) (j : Party G) : Prop := ∃ c a k, s.runs[c]? = some a ∧
  (c, k) ∈ s.fast.waits ∧ a.party = j ∧ a.own = (b.no, o j) ∧ a.transcript = ⟨b.d.task, b.r₃ :: b.r₂ :: b.r₁ :: b.d.past⟩ ∧
  ∃ y₁ y₂ y₃ y₄ e₁ e₂ e₃ e₄, a.log = [y₄, y₃, y₂, y₁] ∧ List.Sublist [⟨a, b.x₄ j, b.m₄ j, e₄⟩, ⟨back a 1, b.x₃ j, b.m₃ j, e₃⟩,
      ⟨back a 2, b.x₂ j, b.m₂ j, e₂⟩, ⟨back a 3, b.x₁ j, b.m₁ j, e₁⟩] l ∧
    [b.h₁, b.h₂, b.h₃, b.h₄] = [y₁, y₂, y₃, y₄].map (fun y => (y.1.body (b.coordinator o)).sum) ∧ ∀ i ∈ b.d.task.signers ∩ G.corrupt,
      let u (y : Outgoing G OutputShares × Message G) (x : Vals) := (y.1.body (additiveShares b.d.task i (o i))).sum + x
      b.m₁ i = y₁.1.shown (u y₁ (b.x₁ i)) ∧ b.m₂ i = y₂.1.shown (u y₂ (b.x₂ i)) ∧ b.m₄ i = y₄.1.shown (u y₄ (b.x₄ i)) ∧ ∀ k,
        (b.m₃ i k).1 = (u y₃ (b.x₃ i) k).1 ∧
        (k % #b.d.task.signers ≠ (b.d.task.signers.sort (· ≤ ·)).idxOf i → (b.m₃ i k).2 = (u y₃ (b.x₃ i) k).2)
/-- The corrupt parties of the batch take the values of the program: their shares lie on the polynomials through the
honest shares, their terms are formed on these shares, and their pads cancel those that honest parties share with
them. -/
def Phase.Follows (z : GameState G) (a : PrepRun G) (o : Party G → OutputShares) : Prop := let t := b.d.task; let L := t.parties ∩ G.corrupt
  (∀ j ∈ L, ∀ x, (x = .macKeys ∨ x = .key ∨ ∃ τ, x = .nonce τ ∨ x = .cross τ ∨ x = .noise τ) →
    o j x = through G.point (((t.parties \ G.corrupt).sort (· ≤ ·)).take (t.f + 1)).toFinset o (G.point j) x) ∧
  (∃ c ∈ z.2.runs, c.own.1 = b.no ∧ ∃ p, c.result = some (some p) ∧ ∀ j ∈ L, o j .part = depositShare t j p (o j)) ∧
  ∑ j ∈ L, o j .pad = -∑ i ∈ t.parties \ G.corrupt, (z.1.peerRun a.transcript i).elim 0 fun e => padOver i (insert i L) (z.1.own e).streams .online
/-- The named vectors cancel, the replies are the true sums, and the verdict is 1 under the returned value of the test. -/
structure Phase.Completed (l : List (Note G)) (z : GameState G) (A : Mat) (pick : ℕ → Option Pick) (a : PrepRun G) (o : Party G → OutputShares) : Prop
    extends b.phase.Ready z A a where
  sent : ∀ j ∈ b.d.task.signers \ G.corrupt, b.Sent z.2 l o j
  deposited : ∀ j ∈ (b.d.task.parties \ b.d.task.signers) \ G.corrupt, ∃ c ∈ z.2.runs, c.party = j ∧ c.own = (b.no, o j) ∧ ∃ p, c.result = some (some p)
  follows : b.Follows z a o
  named : ∀ x ∈ [b.x₁, b.x₂, b.x₃, b.x₄], ∑ j ∈ b.d.task.signers, x j = 0
  sums : b.r₁.sum = ∑ j ∈ b.d.task.signers, b.m₁ j + b.h₁ ∧ b.r₂.sum = ∑ j ∈ b.d.task.signers, b.m₂ j + b.h₂ ∧
    b.r₃.sum = ∑ j ∈ b.d.task.signers, b.m₃ j + b.h₃
  passes : ∑ j ∈ range 120 with Admitted b.d.task.row (b.r₂.sum ((b.phase.taken pick).idxOf b.τ)).1 j,
    (secretOf b.d.task.parties b.d.task.f o (.noise b.τ) (1 + j)).1 = 1
/-- Then the response is y + c s1 plus the public offset under the one valid key, but for the errors of the check and of the key.
If all rounding parties are honest, the rounding is right too. -/
def BesideCorrupt : Prop := ∀ (G : Setup) (A : Adversary G (Phase G)), G.Ok →
  (noted fun b z => fails b.phase (b.Completed z.2) b.phase.Signs z.1).chance A ≤ 2 * checkError G + G.maxKeys / 2 ^ 146 ∧
  (noted fun b z => fails b.phase (b.Completed z.2) b.phase.Lifts z.1).chance A ≤ checkError G
/-- Both claims. -/
def Claims : Prop := PadsCancel ∧ BesideCorrupt
end MoulinHelped.SumsOpen
