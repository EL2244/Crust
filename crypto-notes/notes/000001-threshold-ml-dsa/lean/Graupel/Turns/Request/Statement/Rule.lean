import Common.Threshold
import Quantum.Lift.Statement.Circuits
/-! # Holding back a part of a message until it is asked for

Take any scheme S of the security game, and call it the whole scheme. A rule says what leaves at once of each message of
S, what the party keeps, and how it answers new inputs from what it keeps. The rule reads the inputs and the messages of
S alone. It reads no secret state, draws nothing and calls no oracle. This gives a second scheme, the form on request.

The first claim turns each adversary against the form on request into
one against S with the same chance. A named program, the relay, stands between the adversary and the game of S, keeps
what the honest parties would keep, and answers the new inputs itself. The second claim is the converse, for a rule under
which a message can be put together again by asking at once.

Both claims are exact, and hold for each model of corruption that the game has, adaptive corruption among them. They ask
that the model and the goal do not read the part that is held back. A goal may read the parties' states in S.

The claims have these limits.
* They count calls and messages, and no time or memory. The functions of a rule are arbitrary, and the relay runs them
  once for each message, so it costs what the rule costs. A rule that inverts a one-way function can send a secret in
  the clear, and the first claim still holds, since the relay inverts the function too (Toy.Inverts in Witness/Spec). So
  each use must show that its rule is cheap code.
* The first claim holds for each rule, also for one that never gives the held part back, or never drops it. So it does
  not test what a rule keeps and drops.
* They do not cover the faults of Common.Threshold.Faults (no erasure, leaks, restored backups, repeated or chosen
  coins) on the form on request, nor a party that keeps a value which S never sends. -/
noncomputable section
namespace Graupel.OnRequest
open Classical Function Common Common.Threshold
variable {τ : Types} {O α : Type} {RO : O → Type}

/-! ## The form on request -/
/-- A rule for holding back. Store is what a party keeps beside its state in S, Ask the new inputs, and Out the messages. -/
structure Rule (S : Scheme τ O RO) where
  (Store Ask Out : Type)
  empty : Store
  /-- What leaves at once. It is meant to be a part of the message of S, and nothing here enforces this. -/
  sent : S.Out → Out
  /-- The store after a step of S, from the run, the input and the whole message. -/
  keep : ℕ → Command τ ⊕ S.In → S.Out → Store → Store
  /-- The answer to a new input, and the store after it. -/
  serve : Ask → Store → Out × Store
  /-- The message of S for which a sent message stands in the log. -/
  read : Out → S.Out
variable {S : Scheme τ O RO} (W : Rule S)
namespace Rule
/-- Sorts an input into one of S or a new one. -/
def sort : Command τ ⊕ (S.In ⊕ W.Ask) → (Command τ ⊕ S.In) ⊕ W.Ask
  | .inl c => .inl (.inl c) | .inr (.inl x) => .inl (.inr x) | .inr (.inr a) => .inr a
/-- A party runs the step of S and sends a part of its message, or it answers a new input from its store. The notes are
those of S, and an answer from the store makes none. -/
abbrev scheme : Scheme τ O RO := { S with
  In := S.In ⊕ W.Ask, Out := W.Out, State := S.State × W.Store
  setup := (fun d => (d.1, fun i => (d.2.1 i, W.empty), d.2.2)) <$> S.setup
  step i run x u s := match W.sort x with
    | .inl x => (fun y => ((W.sent y.1.1, y.1.2), y.2, W.keep run x y.1.1 s.2)) <$> S.step i run x u s.1
    | .inr a => pure (((W.serve a s.2).1, []), s.1, (W.serve a s.2).2) }

/-! ## The game, read on the new log -/
/-- The log as a log of S. New inputs are left out, and each sent message stands for a message of S. -/
def log (w : Log W.scheme) : Log S := ⟨w.pub, w.events.filterMap fun
  | .step i run x y n => (W.sort x).getLeft?.map fun x => .step i run x (W.read y) n
  | .corrupt i => some (.corrupt i)⟩
/-- The rules of M, read on that log. New inputs may come at any time and in any number. -/
def model (M : Model S) : Model W.scheme where
  tolerates := M.tolerates
  corruptible w := M.corruptible (W.log w)
  mobile := M.mobile
  allows w i run x := ∀ x' ∈ (W.sort x).getLeft?, M.allows (W.log w) i run x'
/-- A goal of the game of S, read on that log and on the parties' states in S. -/
def goal (win : Goal S α) : Goal W.scheme α := fun a g => win a ⟨W.log g.log, fun i => (g.state i).1, g.shared⟩
/-- A log of S with each message cut to the part that leaves at once. -/
def cut (w : Log S) : Log S := ⟨w.pub, w.events.map fun
  | .step i run x y n => .step i run x (W.read (W.sent y)) n
  | .corrupt i => .corrupt i⟩
/-- The model and the goal do not read the part that is held back. -/
structure Blind (M : Model S) (win : Goal S α) : Prop where
  allows : ∀ w, M.allows (W.cut w) = M.allows w
  corruptible : ∀ w, M.corruptible (W.cut w) = M.corruptible w
  goal : ∀ a g, win a { g with log := W.cut g.log } = win a g

/-! ## From the form on request to the whole scheme -/
/-- Code that runs an adversary against S' once, as an adversary against S. -/
abbrev Around (S' S : Scheme τ O RO) (α : Type) := Quantum.Code (τ.Pub × (τ.Id → Option S'.State)) (Move.Reply (S := S')) α
  (τ.Pub × (τ.Id → Option S.State)) (Move.Reply (S := S)) α
/-- The relay keeps the store of each honest party, and none for a corrupt one. It passes each move of S on, cuts the
reply and updates the store. It answers a new input from the store, and adds the store to the state of a party that is
corrupted. -/
def relay : Around W.scheme S α where
  σ := τ.Id → Option W.Store
  first y := pure ((y.1, fun i => (y.2 i).map (·, W.empty)), fun i => if (y.2 i).isSome then none else some W.empty)
  host
    | .oracle z, k => (·, k) <$> call (Move.oracle z)
    | .ideal c x, k => (·, k) <$> call (Move.ideal (S := S) c x)
    | .corrupt i, k => (k i).elim (pure (none, k)) fun s =>
        (fun y => (y.map (·, s), if y.isSome then update k i none else k)) <$> call (Move.corrupt i)
    | .step i run x, k => (k i).elim (pure (none, k)) fun s => match W.sort x with
      | .inl x => (fun y => (y.map fun y => (W.sent y.1, y.2), update k i (some (y.elim s fun y => W.keep run x y.1 s)))) <$>
          call (Move.step i run x)
      | .inr a => pure (some ((W.serve a s).1, []), update k i (some (W.serve a s).2))
  last a _ := pure a
/-- Marks the moves that are neither oracle calls nor new inputs. -/
def isMessage : Move W.scheme → Bool | .oracle _ => false | .step _ _ x => (W.sort x).isLeft | _ => true
/-- New inputs cost the relay no message. If the adversary makes at most n marked moves, and any number of new inputs,
its relay makes at most n moves that are no oracle calls. -/
def Absorbs (α : Type) : Prop := ∀ (A : Adversary W.scheme α) n,
  (∀ x, Law.Calls W.isMessage (A x) n) → ∀ y, Law.Calls (!Move.isOracle ·) (W.relay.run A y) n

/-! ## From the whole scheme to the form on request -/
/-- The answers to a list of new inputs in turn, and the store after them. -/
def serveAll : List W.Ask → W.Store → List W.Out × W.Store
  | [], s => ([], s)
  | a :: l, s => let y := W.serve a s; let r := serveAll l y.2; (y.1 :: r.1, r.2)
/-- A way to ask at once. asks gives the new inputs to send after a message, from the run, the sent part and the store
before the step. join makes a message of S from the sent part and the answers. -/
structure Recall where
  asks : ℕ → W.Out → W.Store → List W.Ask
  join : W.Out → List W.Out → S.Out
variable {W} (V : W.Recall)
/-- The answers give back the whole message. -/
def Recall.Whole : Prop :=
  ∀ run x y s, V.join (W.sent y) (W.serveAll (V.asks run (W.sent y) s) (W.keep run x y s)).1 = y
/-- After each step of a party, this code sends the new inputs that V names, and hands the joined message to the
adversary. It follows the store of each party. -/
def Recall.atOnce : Around S W.scheme α where
  σ := τ.Id → W.Store
  first y := pure ((y.1, fun i => (y.2 i).map (·.1)), fun _ => W.empty)
  host
    | .oracle z, k => (·, k) <$> call (Move.oracle z)
    | .ideal c x, k => (·, k) <$> call (Move.ideal (S := W.scheme) c x)
    | .corrupt i, k => (fun y => (y.map (·.1), k)) <$> call (Move.corrupt (S := W.scheme) i)
    | .step i run x, k => call (Move.step (S := W.scheme) i run (x.map id .inl)) >>= fun y => y.elim (pure (none, k)) fun y => do
      let l := V.asks run y.1 (k i)
      let r ← l.mapM fun a => call (Move.step (S := W.scheme) i run (.inr (.inr a)))
      let whole := V.join y.1 (r.filterMap (Option.map (·.1)))
      pure (some (whole, y.2), update k i (W.serveAll l (W.keep run x whole (k i))).2)
  last a _ := pure a
end Rule

/-! ## Claims -/
/-- The run under the code c stays within bounds that the adversary keeps. If the adversary makes at most n oracle calls,
so does the run. If it makes at most n other moves (messages, refused or not, corruptions and calls of ideal resources),
the run makes at most k n. The run returns only outputs that the adversary can return. -/
def Counts {S S' : Scheme τ O RO} (c : Rule.Around S' S α) (k : ℕ) : Prop := ∀ (A : Adversary S' α) n (P : α → Prop),
  ((∀ x, Law.Calls Move.isOracle (A x) n) → ∀ y, Law.Calls Move.isOracle (c.run A y) n) ∧
  ((∀ x, Law.Calls (!Move.isOracle ·) (A x) n) → ∀ y, Law.Calls (!Move.isOracle ·) (c.run A y) (k * n)) ∧
  ((∀ x, Leaves P (A x)) → ∀ y, Leaves P (c.run A y))
/-- The quantum program B.inside c runs B once under the code c, on the registers of B. It stays within the caps on oracle
calls that B keeps. Its shadow has the distribution and the calls of the run of c on the shadow of B, and it returns only
outputs that the shadow of B can return. -/
def Lifts {S S' : Scheme τ O RO} (c : Rule.Around S' S α) : Prop := ∀ (B : Quantum.Attacker _ (Move S') Move.Reply α) j q d h,
  B.Caps Move.isOracle j q d h → (B.inside c).Caps Move.isOracle j q d h ∧
  (∀ y, Alike (c.run B.shadow y) ((B.inside c).shadow y)) ∧
  ∀ P, (∀ x, Leaves P (B.shadow x)) → ∀ y, Leaves P ((B.inside c).shadow y)
/-- Each adversary against the form on request has the chance of its relay against the whole scheme. The relay stays
within the same bounds on oracle calls and on messages, also as a quantum program, and new inputs cost it no message. -/
def Relays : Prop := ∀ (τ : Types) (O α : Type) (RO : O → Type) (S : Scheme τ O RO) (W : Rule S),
  (∀ (M : Model S) (win : Goal S α) E C A, W.Blind M win →
    (W.model M).adv E C (W.goal win) A = M.adv E C win (W.relay.run A)) ∧
  Counts (W.relay (α := α)) 1 ∧ Lifts (W.relay (α := α)) ∧ W.Absorbs α
/-- The converse. Each adversary against the whole scheme keeps its chance against the form on request if it asks at
once. It stays within the same bound on oracle calls. With at most k new inputs after a step, it stays within k + 1 times
the bound on messages. -/
def Recalls : Prop := ∀ (τ : Types) (O α : Type) (RO : O → Type) (S : Scheme τ O RO) (W : Rule S) (V : W.Recall),
  (∀ (M : Model S) (win : Goal S α) E C A, W.Blind M win → V.Whole →
    (W.model M).adv E C (W.goal win) (V.atOnce.run A) = M.adv E C win A) ∧
  (∀ k, (∀ run y s, (V.asks run y s).length ≤ k) → Counts (V.atOnce (α := α)) (k + 1)) ∧ Lifts (V.atOnce (α := α))
end Graupel.OnRequest
