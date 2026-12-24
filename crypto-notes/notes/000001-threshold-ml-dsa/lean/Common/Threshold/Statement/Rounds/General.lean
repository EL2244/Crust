import Common.Threshold.Rounds
import Common.Threshold.Statement.Votes
/-! # How the goals of a session relate

The claims hold for all schemes, models, coordinators and cheaters.
* Blame and robustness each contain correctness, and over authentic links robustness with no clock contains robustness with
  deadlines.
* A judge that cannot be misled by anyone convicts no honest party on what an honest coordinator heard.
* The coordinator and the cheaters together are an adversary of the game. So a session that signs a message which the log
  does not excuse is a forgery, and the bound on forgery at this adversary counts the coordinator's work.

*Costs.* The written adversaries also decide the model's rule, test whether a call is blind, and compute `origin`. A reader
checks that these are cheap. The claim on forgery is an inclusion of events, counted at approval. -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (K : Coordinator S) (B : Cheaters S) (M : Model S)

/-- **The order of the goals.** A failure among ready parties is unexplained and is a stall. Larger findings stand more
often, and a larger need is met less often. Over authentic links a stall is a win with no clock too. -/
def Order : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (B : Cheaters S)
  (M : Model S) (E : Env O RO) (C : Finset τ.Id) (n : ℕ) (need : Need τ) (k : ℕ), let a := K.adv B M E C n
  a (K.failed M need) ≤ a (K.unexplained M need k) ∧ a (K.failed M need) ≤ a (K.stalled M need) ∧
  (∀ k', k ≤ k' → a (K.framed M k') ≤ a (K.framed M k) ∧ a (K.unexplained M need k') ≤ a (K.unexplained M need k)) ∧
  (∀ need' : Need τ, need.old ≤ need'.old → need.new ≤ need'.new →
    a (K.stalled M need') ≤ a (K.stalled M need) ∧ a (K.hung M need') ≤ a (K.hung M need)) ∧
  (K.authentic → a (K.stalled M need) ≤ a (K.hung M need))

/-- The replies that the coordinator has heard, as exhibits. -/
def exhibits (l : List (Record S)) : List (Exhibit S) :=
  (l.flatMap (·.frames)).filterMap fun f => f.heard.map fun o => (f.card, f.input, o)
/-- On what the coordinator has heard over authentic links, the judge names a set that does not stand. -/
def misjudged (k : ℕ) (J : Court S) (s : ℕ) := K.goal s M fun w r l _ =>
  (fun out => Authentic w (r :: l) ∧ ∃ X ∈ out, ¬ r.task.Names k X (¬ w.Clean ·)) <$> J.convicts w.pub r.task (exhibits (r :: l))
/-- Moves under the rule of the model, for a game that has no rule. The state is a copy of the log. -/
def ruled : (x : Move S) → Log S → Prog (Move S) Move.Reply (x.Reply × Log S)
  | .step i run x, w => if M.allows w i run x then
      (fun y => (y, y.elim w fun y => w.add (.step i run x y.1 y.2))) <$> call (Move.step i run x) else pure (none, w)
  | .corrupt i, w => (fun y => (y, y.elim w fun _ => w.add (.corrupt i))) <$> call (Move.corrupt i)
  | x, w => (·, w) <$> call x
/-- The adversary that runs the coordinator and the cheaters once, under the rule, and shows the judge the last task and
all replies. -/
def accuser (C : Finset τ.Id) (n : ℕ) (t₀ : Task τ) : Adversary S (Task τ × List (Exhibit S)) := fun x =>
  (fun y => (y.1.head?.elim t₀ (·.task), exhibits y.1)) <$> (K.beside B n x).serve (ruled M) ⟨x.1, C.toList.map .corrupt⟩
/-- **A sound judge is sound on what the coordinator heard.** The replies that it heard in the names of clean parties are
steps that these parties took. The claim reads the judge's output, and says nothing of the coordinator's own findings. -/
def HeardIsShown : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (B : Cheaters S)
  (M : Model S) (J : Court S) (C : Finset τ.Id) (n k : ℕ) (t₀), FixedAndRandom fun E =>
  K.adv B M E C n (misjudged K M k J) ≤ J.slandered M k E C (accuser K B M C n t₀)

/-- The forgery that the last session gives if it signed, under the holding in which `origin` says that the key was born. -/
def forgeryOf (origin : List (Record S) → Holding τ) : List (Record S) → Option (Forgery τ)
  | r :: l => match r.task with
    | .sign h _ m => if (origin (r :: l)).key = h.key then r.verdict.sig.map fun x => ⟨origin (r :: l), m, x⟩ else none
    | _ => none
  | [] => none
/-- The session signed under a protected key, and the approvals in the log do not excuse the message at this level. -/
def unexcused (level : Fin 5) (origin : List (Record S) → Holding τ) (s : ℕ) := K.goal s M fun w r l done =>
  pure (done ∧ ∃ f ∈ forgeryOf origin (r :: l), M.Protects w (strictAt level) f.origin ∧ M.New w w.Approved false level f)
/-- The forger that runs the coordinator and the cheaters once. -/
def forger (n : ℕ) (origin : List (Record S) → Holding τ) (f₀ : Forgery τ) : Adversary S (Forgery τ) := fun x =>
  (fun l => (forgeryOf origin l).getD f₀) <$> K.beside B n x
/-- **A session that signs with too few approvals forges**, at each level and in each environment. -/
def SignsOrForges : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (K : Coordinator S) (B : Cheaters S)
  (M : Model S) (E : Env O RO) (C : Finset τ.Id) (n : ℕ) (level : Fin 5) (origin f₀),
  K.adv B M E C n (unexcused K M level origin) ≤ M.adv E C (M.unapproved level) (forger K B n origin f₀)
end Common.Threshold.Rounds
