import LowerBounds.Cheaters.Statement.Links
/-! # Answers on private links, and lost state

The model is that of `Statement.Links`. A witnessed log would be one more party that is never corrupt, and the
statements here show what happens without one.

* `AnswerOnALink`: if a party answers the coordinator alone, its silence looks like a coordinator that ignores the answer.
  `SilenceOnALink` says the same of an input that the party needs from any one corruptible party. So a verdict on silence
  needs a log or witnesses to carry both what the accused needs and its answer.
* `LostState`: if the network may restart an honest party at times that it picks by reading the messages of each round,
  with no bound on their number, a cheater that wipes its own state on any cue on those messages looks like an honest
  party that restarted. A cue that reads the party's own state lies outside, and with a budget of restarts a count of
  losses convicts (`Witness/Private.lean`). -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common Finset
open scoped ENNReal

variable {ι St Msg Out : Type}

/-- **Answers on a link.** Let honest code send the answers of `i` to the coordinator `c` alone. In the world where `i` is
corrupt and sends nothing to `c`, the coordinator is honest and `i` answers nobody. Yet any judge names `i` there exactly
as often as it names the honest `i` in the world where `c` ignores what `i` sends. -/
def AnswerOnALink : Prop :=
  ∀ (ι St Msg Out : Type) (P : ι → Code ι St Msg Out) (init : PMF (ι → St)) (n : ℕ) (c i : ι), c ≠ i →
    ∀ Answer : Msg → Prop, (∀ s j a, j ≠ c → (P i).send s j = some a → ¬ Answer a) →
    let K := fun a b => a = i ∧ b = c
    (cut P K (· = i) c = P c) ∧
    (∀ s₀ t j a, sent (cut P K (· = i)) s₀ t i j = some a → ¬ Answer a) ∧
    ∀ J, names J init n (cut P K (· = i)) i = names J init n (cut P K (· = c)) i

/-- The states when all run `P`, and party `i` restarts at the end of each round `t` for which `crash t` holds of the messages
that reached it. A restart maps its state by `wipe`, which keeps only what is durable. -/
def restarted (P : ι → Code ι St Msg Out) (i : ι) (wipe : St → St) (crash : ℕ → (ι → Option Msg) → Prop)
    (s₀ : ι → St) : ℕ → ι → St
  | 0 => s₀
  | t + 1 => fun k =>
    let inbox := fun j => (P j).send (restarted P i wipe crash s₀ t j) k
    let s := (P k).recv (restarted P i wipe crash s₀ t k) inbox
    if k = i ∧ crash t inbox then wipe s else s

/-- Code that follows `c`, and wipes its own state whenever the messages that reached it meet `cue`. -/
def Code.feign (c : Code ι St Msg Out) (wipe : St → St) (cue : (ι → Option Msg) → Prop) : Code ι St Msg Out where
  send := c.send
  recv s m := if cue m then wipe (c.recv s m) else c.recv s m
  hand := c.hand

/-- **Lost state.** Let the judge name honest `i` with chance at most `ε` under each pattern of restarts, which may follow the
round and the messages that reach `i`. Then it names a corrupt `i` that wipes its state on any cue on the messages of that
round, such as each request to sign, with chance at most `ε`. -/
def LostState : Prop :=
  ∀ (ι St Msg Out : Type) (P : ι → Code ι St Msg Out) (init : PMF (ι → St)) (n : ℕ) (i : ι) (wipe : St → St)
    (J : (ι → Out) → PMF (Option ι)) (ε : ℝ≥0∞),
    (∀ crash, (mean init fun s₀ => J (fun k => (P k).hand (restarted P i wipe crash s₀ n k)) (some i)) ≤ ε) →
    ∀ cue, names J init n (Function.update P i ((P i).feign wipe cue)) i ≤ ε

end LowerBounds.Cheaters
