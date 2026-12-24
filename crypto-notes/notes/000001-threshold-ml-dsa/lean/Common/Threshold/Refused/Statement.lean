import Common.Threshold
import Quantum.Lift.Statement.Circuits
/-! # Refused commands to reshare

The game of Common.Threshold logs a command to reshare also when the party refuses it. A logged command counts as consent.
So one refused command beside T - 1 corrupt parties, toward a committee that the model does not bear, makes the key count
as lost, and no later forgery counts. This file states the stricter win, in which a refused command to reshare counts for
nothing, and the claim that a bound on the game as it stands is a bound on the stricter win.

The play is the same. The stricter win reads the goal on the log without the commands to reshare that got the refusal as
their reply. A named program, the sieve, stands between the adversary and the game. It answers each such command by the
refusal itself and passes all other moves on. The claim is exact. It holds for each goal and environment of Model.adv, and
for static, adaptive or mobile corruption, if the refusal can be told from the log (Foretold). The definitions in
specs/definitions.md count holders alone, where both wins count each member of the old committee, and they count a refused command too, which the stricter win does not. For
Graupel it drops the loss as the game of proofs/graupel.md does, and across resharing it asks less of the commands than
Theorem 3(a) of proofs/graupel-keygen.md.

The claims have these limits.
* Exact speaks of Model.adv. A game that runs Model.answer inside a host of its own, to keep a record or to play in
  stages, needs a proof of its own. OneMove covers one move of it. It asks for the condition at each state of that game, and
  it says nothing of the host's record.
* The reply no is chosen by each use, and a reply that is never given meets the condition and strikes nothing. So each
  use names the scheme's refusal, and states what is left of the loss, as Plain does.
* A scheme has one reply that refuses, and an accepted command gets another reply or a note. A scheme that accepts in
  silence, with the reply of a refusal, fails the condition, and the stricter win has no meaning for it. MoulinUnaided is such a
  scheme, and it also fails the condition of Statement/Deaf. A refusing step draws nothing and makes no oracle call.
* The forecast reads the log alone, which holds no answer of an oracle and no call of a resource, so a refusal that
  follows from these has no forecast. The condition has no error term, and it covers each path of a play, also paths of
  chance 0. It does not test that the forecast is easy to compute. A forecast may invert a public key, so each use
  prints it.
* Under the faults keeping, restoring, repeating and supplied of Threshold/Faults, a refusal changes the state or reads
  more than the log, and the condition can fail also for a scheme that never reshares. These faults keep the condition of
  Statement/Deaf on steps. No claim here covers a scheme that reshares under them.
* A refused command still uses its run number and still counts toward the model's caps. A command to reshare that the
  party accepts counts as before. So does each command of another kind, refused or not.
* The claims count calls and messages, and no time or memory. The sieve keeps the log, and for each message it evaluates
  the model's rules and the forecast on it. These are arbitrary functions here, so each use must show that they are
  cheap code. As written they read the whole log, about M ^ 2 / 2 entries for M messages. For caps on counts, counters
  and a table of runs make this one look-up for each message. The swap of Statement/Deaf keeps nothing, and is cheaper where it applies. -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-! ## The stricter win -/
/-- The event is a command to reshare that got the reply no, with no note. -/
def Event.Refused (no : S.Out) : Event S → Prop
  | .step _ _ (.inl (.reshare ..)) out notes => out = no ∧ notes = []
  | _ => False
/-- The log without these events. -/
def Log.heeded (w : Log S) (no : S.Out) : Log S := ⟨w.pub, w.events.filter fun e => ¬ e.Refused no⟩
/-- The stricter win: the goal, read on that log and on the same states. -/
def Goal.heeded (win : Goal S α) (no : S.Out) : Goal S α := fun a g => win a { g with log := g.log.heeded no }

/-! ## The condition -/
/-- How a scheme refuses. no is the reply. told is a forecast from the public log that machine i refuses the command to
move the holding to the committee in this run. By default it forecasts a refusal each time. -/
structure Refusal (S : Scheme τ O RO) where
  no : S.Out
  told : Log S → τ.Id → ℕ → Holding τ → Committee τ → τ.Aux → Prop := fun _ _ _ _ _ _ => True
/-- One step of machine i from the state g of the game, as Model.answer runs it. -/
def Config.step (g : Config S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (coins : S.Coins) :
    Prog O RO (((S.Out × List (Note τ)) × S.State) × S.Shared) :=
  (S.step i run x coins (g.state i)).serve (S.link g.log.Corrupt i) g.shared
variable (M : Model S) (R : Refusal S)
/-- In the state g the forecast is right for each honest machine, a refusal changes nothing, and the model's rules forbid
no more once refused commands are left out of the log. -/
structure Model.ForetoldAt (g : Config S) : Prop where
  refuses : ∀ i run h new aux coins, ¬ g.log.Corrupt i → R.told g.log i run h new aux →
    g.step i run (.inl (.reshare h new aux)) coins = pure (((R.no, []), g.state i), g.shared)
  accepts : ∀ i run h new aux coins, ¬ g.log.Corrupt i → ¬ R.told g.log i run h new aux →
    Leaves (fun r => r.1.1 ≠ (R.no, [])) (g.step i run (.inl (.reshare h new aux)) coins)
  allows : ∀ i run x, M.allows g.log i run x → M.allows (g.log.heeded R.no) i run x
  corruptible : ∀ i, M.corruptible g.log i → M.corruptible (g.log.heeded R.no) i
/-- Some play, with the machines of C corrupt from the start, ends in the state g on some path, for any answers of the
oracles and any values of the draws. -/
def Model.Attains (C : Finset τ.Id) (g : Config S) : Prop :=
  ∃ A : Adversary S Unit, ¬ Leaves (fun r => r.2 ≠ g) (M.play C A)
/-- The condition: this holds in each state that a play can reach. -/
def Model.Foretold (C : Finset τ.Id) : Prop := ∀ g, M.Attains C g → M.ForetoldAt R g
/-- The plain case: each machine refuses each command to reshare in each state, and keeps its state. -/
def Scheme.NeverReshares (S : Scheme τ O RO) (no : S.Out) : Prop :=
  ∀ i run h new aux coins s, S.step i run (.inl (.reshare h new aux)) coins s = pure ((no, []), s)

/-! ## The sieve -/
/-- The input is a command to reshare whose refusal is forecast. -/
def Refusal.Told (w : Log S) (i : τ.Id) (run : ℕ) : Command τ ⊕ S.In → Prop
  | .inl (.reshare h new aux) => R.told w i run h new aux
  | _ => False
/-- The sieve runs the adversary once. It keeps the log w of the game that the adversary plays. It refuses a move that
this game refuses, answers a command whose refusal is forecast by the refusal, and passes each other move on. -/
def Model.sieve (C : Finset τ.Id) : Quantum.Code (τ.Pub × (τ.Id → Option S.State)) (Move.Reply (S := S)) α
    (τ.Pub × (τ.Id → Option S.State)) (Move.Reply (S := S)) α where
  σ := Log S
  first y := pure (y, ⟨y.1, C.toList.map .corrupt⟩)
  host
    | .oracle z, w => (·, w) <$> call (Move.oracle z)
    | .ideal c x, w => (·, w) <$> call (Move.ideal (S := S) c x)
    | .corrupt i, w => if M.corruptible w i ∧ ¬ w.Corrupt i then (·, w.add (.corrupt i)) <$> call (Move.corrupt i)
        else pure (none, w)
    | .step i run x, w => if ¬ w.Corrupt i ∧ M.allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then
        if R.Told w i run x then pure (some (R.no, []), w.add (.step i run x R.no []))
        else (fun y => (y, y.elim w fun y => w.add (.step i run x y.1 y.2))) <$> call (Move.step i run x)
      else pure (none, w)
  last a _ := pure a

/-! ## Claims -/
namespace Refused
/-- **The stricter chance is the chance of the adversary behind the sieve in the game as it stands.** -/
def Exact : Prop := ∀ (τ : Types) (O α : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (R : Refusal S)
  (C : Finset τ.Id), M.Foretold R C → ∀ (E : Env O RO) (win : Goal S α) (A : Adversary S α),
  M.adv E C (win.heeded R.no) A = M.adv E C win ((M.sieve R C).run A)
/-- **The same for one move.** From a state that meets the condition, the sieve over the game on the shorter log gives the
game's own answer, and keeps the two logs in step. The two programs have one distribution under each host of the oracles. -/
def OneMove : Prop := ∀ (τ : Types) (O α : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (R : Refusal S)
  (C : Finset τ.Id) (g : Config S) (x : Move S), M.ForetoldAt R g → ∀ (σ : Type) (h : (z : O) → σ → PMF (RO z × σ)) (s : σ),
  lawWith h (((M.sieve (α := α) R C).host x g.log).serve M.answer { g with log := g.log.heeded R.no }) s =
    lawWith h ((fun r => ((r.1, r.2.log), { r.2 with log := r.2.log.heeded R.no })) <$> M.answer x g) s
/-- **The sieve keeps the adversary's counts.** It keeps each bound on moves of any kind, such as oracle calls or
messages, and it returns only outputs that the adversary can return. The
quantum program B.inside runs B once behind the sieve, on the registers of B. It keeps the caps on oracle calls, its
shadow has the distribution and the calls of the sieve's run on the shadow of B, and it returns only outputs that the
shadow of B can return. -/
def Counts : Prop := ∀ (τ : Types) (O α : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (R : Refusal S)
  (C : Finset τ.Id), let c := M.sieve (α := α) R C
  (∀ (A : Adversary S α) x, (∀ kind n, Law.Calls kind (A x) n → Law.Calls kind (c.run A x) n) ∧
    (∀ kind n, (A x).Calls kind n → (c.run A x).Calls kind n) ∧ ∀ P, Leaves P (A x) → Leaves P (c.run A x)) ∧
  ∀ (B : Quantum.Attacker _ (Move S) Move.Reply α) j q d h, B.Caps Move.isOracle j q d h →
    (B.inside c).Caps Move.isOracle j q d h ∧ (∀ x, Alike (c.run B.shadow x) ((B.inside c).shadow x)) ∧
    ∀ P, (∀ x, Leaves P (B.shadow x)) → ∀ x, Leaves P ((B.inside c).shadow x)
/-- **The win is stricter.** On each log, a key that is protected stays protected once the commands with the reply no are
left out, and the line of the key does not grow. So each adversary wins the stricter forms of the three counts of
unforgeability and of the strong form at least as often as the forms themselves. This asks nothing of the scheme or of
no. The one-more form, key secrecy and the goals of single designs need this step of their own. -/
def Stricter : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (no : S.Out),
  (∀ w strict h, (M.Protects w strict h → M.Protects (w.heeded no) strict h) ∧
    ∀ h', M.Line (w.heeded no) strict h h' → M.Line w strict h h') ∧
  ∀ (E : Env O RO) C level,
    (∀ win ∈ [M.unapproved level, M.unanswered level, M.unreleased level], ∀ A,
      M.adv E C win A ≤ M.adv E C (win.heeded no) A) ∧
    ∀ K A, M.adv E C (M.strong K level) A ≤ M.adv E C ((M.strong K level).heeded no) A
/-- **The plain case.** A scheme that never reshares meets the condition with the forecast that is always true, if the
model's rules forbid no more once refused commands are left out. At the end of each play its stricter win has no loss by
commands. The line of a key is its first committee alone. If no committee bears T corrupt parties, a key is protected
exactly if it was born and the model bears the corrupt parties of that committee. -/
def Plain : Prop := ∀ (τ : Types) (O α : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (no : S.Out)
  (C : Finset τ.Id), S.NeverReshares no →
  ((∀ w i run x, M.allows w i run x → M.allows (w.heeded no) i run x) →
    (∀ w i, M.corruptible w i → M.corruptible (w.heeded no) i) → M.Foretold { no } C) ∧
  ∀ A : Adversary S α, Leaves (fun r => ∀ strict h, (∀ h', M.Line (r.2.log.heeded no) strict h h' ↔ h' = h) ∧
    ((∀ c B, M.tolerates c B → #B < c.T) →
      (M.Protects (r.2.log.heeded no) strict h ↔ r.2.log.Born h ∧ M.Fit r.2.log h))) (M.play C A)
end Refused
end Common.Threshold
