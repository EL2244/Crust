import Common.Threshold.Refused.Statement
/-! # Refused commands to reshare: a witness and three controls

All toys have two machines, one dealt key with threshold 2 and no oracle. The reply none is the refusal. The witness
shows that the stricter game is won after a refused command, where the game as it stands is not. Each control is built
to break one part of the condition, and states that the condition fails. There the stricter chance of one adversary is above the chance of every adversary in the game
as it stands, so that no program can take the place of the sieve. Refused/Controls has the controls for the rule on
corruptions and for the state of the ideal resources. -/
noncomputable section
namespace Common.Threshold.Refused.Witness
open Classical Finset Function

abbrev toy : Types := { Id := Bool, Card := Bool, Pub := Unit, Key := Unit, Msg := Unit, Sig := Unit }
/-- Both machines hold the key, and both must sign. -/
def home : Holding toy := ⟨(), 2, univ, 0⟩
/-- The command to move the key to a committee that no model with fewer than T corrupt parties bears. -/
def leave : Command toy := .reshare home ⟨0, ∅, 0⟩ ()
/-- Each machine holds a uniform secret bit, and a flag that is down at the start. A step is a function of the input and
the state, and notes nothing. The verifier accepts each signature. -/
abbrev scheme (step : Command toy ⊕ Unit → Bool × Bool → Option Bool × Bool × Bool) : Scheme toy Empty fun _ => Unit where
  In := Unit
  Out := Option Bool
  State := Bool × Bool
  setup := (fun b => ((), fun i => (b i, false), ())) <$> sample (unif (Bool → Bool))
  card _ i := i
  given _ h := h = home
  coins := pure ()
  step _ _ x _ s := pure (((step x s).1, []), (step x s).2)
  ideal _ _ x := x.elim
  verify _ _ _ _ := pure True
variable {step : Command toy ⊕ Unit → Bool × Bool → Option Bool × Bool × Bool}
/-- Static corruption of fewer than T parties. -/
abbrev static (step) : Model (scheme step) := .static fun c => c.T - 1
/-- Secrecy, with consents counted as above level 0: the adversary names both bits while the key is protected. -/
def named (M : Model (scheme step)) : Goal (scheme step) (Bool → Bool) := fun b g =>
  pure (M.Protects g.log true home ∧ ∀ i, b i = (g.state i).1)
/-- Sends an input to machine i in run 0, and returns the reply. -/
def send (i : Bool) (x : Command toy ⊕ Unit) : Prog (Move (scheme step)) Move.Reply (Option Bool) :=
  (fun y => y.bind (·.1)) <$> call (Move.step (S := scheme step) i 0 x)

/-! ## The witness -/
/-- Refuses each input. -/
def deaf (_ : Command toy ⊕ Unit) (s : Bool × Bool) : Option Bool × Bool × Bool := (none, s)
/-- One refused command, then a forgery. -/
def spoiler : Adversary (scheme deaf) (Forgery toy) := fun _ => do let _ ← send true (.inl leave); pure ⟨home, (), ()⟩
/-- With machine false corrupt, the condition holds. At each level the adversary has chance 0 in the game as it stands, 1
in the stricter game, and 1 in the game as it stands behind the sieve. -/
def Won : Prop := let M := static deaf; M.Foretold { no := none } {false} ∧ ∀ level,
  M.adv .closed {false} (M.unapproved level) spoiler = 0 ∧
  M.adv .closed {false} ((M.unapproved level).heeded none) spoiler = 1 ∧
  M.adv .closed {false} (M.unapproved level) ((M.sieve { no := none } {false}).run spoiler) = 1
/-- Accepts its first command to reshare and refuses all later ones. -/
def once : Command toy ⊕ Unit → Bool × Bool → Option Bool × Bool × Bool
  | .inl (.reshare ..), (b, false) => (some true, b, true)
  | _, s => (none, s)
/-- A forecast that reads the log: the machine was told to reshare before. -/
def again : Refusal (scheme once) := ⟨none, fun w i _ _ _ _ => ∃ run h new aux, w.Started i run (.reshare h new aux)⟩
/-- The condition holds with this forecast, and fails with each forecast that reads no log. An accepted command still
counts: after one, beside the corrupt machine false, the key is lost in the stricter game too. -/
def Forecast : Prop := let M := static once; (∀ C, M.Foretold again C) ∧
  (∀ told : Bool → ℕ → Holding toy → Committee toy → Unit → Prop, ¬ M.Foretold ⟨none, fun _ => told⟩ {false}) ∧
  M.adv .closed {false} ((M.unapproved 4).heeded none) (fun _ => do let _ ← send true (.inl leave); pure ⟨home, (), ()⟩) = 0

/-! ## Controls -/
/-- No forecast meets the condition, some adversary has the stricter chance a, and each adversary has a chance of at most
b in the game as it stands. -/
def Fails (M : Model (scheme step)) (C : Finset Bool) (a b : ℝ) : Prop := (∀ told, ¬ M.Foretold ⟨none, told⟩ C) ∧
  (∃ A, M.adv .closed C ((named M).heeded none) A = a) ∧ ∀ A, M.adv .closed C (named M) A ≤ b
/-- Replies to each command with the refusal, but raises its flag at the command to leave. With the flag up it gives its
bit for a message. -/
def sly : Command toy ⊕ Unit → Bool × Bool → Option Bool × Bool × Bool
  | .inl t, s => (none, s.1, if t = leave then true else s.2)
  | .inr _, s => (if s.2 then some s.1 else none, s)
/-- The state is not kept. -/
def NeedsKept : Prop := Fails (static sly) {false} 1 (1 / 2)
/-- Accepts the command to leave if its bit is true, refuses all else, and keeps its state. -/
def telling (x : Command toy ⊕ Unit) (s : Bool × Bool) : Option Bool × Bool × Bool :=
  (if x = .inl leave ∧ s.1 then some true else none, s)
/-- The refusal depends on a secret, and the public output is empty. With nobody corrupt, two commands show both bits, and the key is lost in the
stricter game only if both are accepted. In the game as it stands one command is free, and the second loses the key. -/
def NeedsPublic : Prop := Fails (static telling) ∅ (3 / 4) (1 / 2)
/-- Refuses each command, keeps its state, and gives its bit for a message. -/
def candid : Command toy ⊕ Unit → Bool × Bool → Option Bool × Bool × Bool
  | .inr _, s => (some s.1, s)
  | _, s => (none, s)
/-- A model that lets a message reach a machine only after a command to leave. -/
def gated : Model (scheme candid) := { static candid with allows w i _ x := x.isRight → ∃ run, w.Started i run leave }
/-- The model's rule forbids more once refused commands are left out. -/
def NeedsRules : Prop := Fails gated {false} 1 (1 / 2)
end Common.Threshold.Refused.Witness
