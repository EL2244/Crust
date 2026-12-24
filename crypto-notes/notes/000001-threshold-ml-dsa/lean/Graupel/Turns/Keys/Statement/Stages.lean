import Graupel.Statement.IdealKeygen.Layers
import Graupel.Turns.Request.Statement.Rule
/-! # Signing by turns after key generation: the stages before the first step of a party

The key has one of two origins. It comes from the dealer of Graupel/Statement/Tamper/Game, or from the ideal key generation
of Graupel/Statement/IdealKeygen/Game. Each game here has the three stages of the second file. The adversary first sees ρ, t,
the seed of the table and the states of the corrupt parties, with no half c0 and no handle. It then makes a choice and gets
the halves c0. With the dealer the choice is empty, and the halves are the dealer's. It then names one change, as in the
first file. Honest parties run no step before the change. The oracles answer at all times, the oracle for masks among them.

A forgery counts only if each row of the changed table has a short error. The game reads this test with the secret keys, and
no party runs it. The change moves Γ by at most 11,900 in norm. An evaluator that passes no block meets both premises. The
limits that the two files list hold here too. The seeds ρ and that of the table are independent, and no claim here covers seeds
from one coin. Only Random in Tokens/Claim has random functions in place of the PRF. All
parties get one handle, before any step. The protocol of key generation and resharing are not modelled.

After the ideal key generation the reductions that play the stages draw once from the sampler that the adversary names.
These are the reductions to the PRFs, to the hash, to ring-LWE under the opening key and to circular security. The sampler
is a law here and no program, so their terms have content only where the sampler is code. The solvers of the generator, of
the lock and of key-only forgery read the centre alone, a real vector.

The order of reading is this file, Graupel, FormZero, and then Game, Layers and Claim in Tokens. -/
noncomputable section
namespace Graupel.Turns.Keys
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Tamper (Change Named Short late)
open Graupel.IdealKeygen (Drawn bodies drawn)
open Graupel.Release (recorded)
open Graupel.OnRequest (Rule)

/-! ## The two origins -/
inductive Origin | dealer | ideal
abbrev Origin.Choice : Origin → Type | dealer => Unit | ideal => IdealKeygen.Choice
/-- The keys after the choice. -/
def Origin.draw : (o : Origin) → o.Choice → Keys → PMF Keys | dealer, _, κ => pure κ | ideal, c, κ => c.draw κ
/-- The premise on the evaluator. -/
def Origin.Correct : Origin → Evaluator → ℝ → Prop | dealer => Tamper.Correct | ideal => IdealKeygen.Correct
/-- The halves c0 under sk and under ok. -/
abbrev Halves := IdealKeygen.Bodies
/-- The replies R, an empty reply to a change of type D, and the halves c0 for the first choice. -/
abbrev Reply (o : Origin) {Q : Type} (R : Q → Type) (D : Type) : (Q ⊕ D) ⊕ o.Choice → Type := Drawn (Named R D) o.Choice Halves

/-! ## Schemes on Graupel's table -/
/-- The vocabulary of these schemes. -/
abbrev terms (Aux Mark : Type) : Types where
  Id := Party
  Card := Party
  Pub := Table
  Key := PK
  Msg := Bytes
  Sig := Sig
  Label := Unit
  Aux := Aux
  Mark := Mark
variable {Aux Mark O D N α β : Type} {RO : O → Type}
/-- What the stages need of a scheme S: the law of its oracles, its dealer, a way to rewrite the record of secrets in a
state, the part of a change that names the table, and the state of each party after a change. -/
structure Dealt (S : Scheme (terms Aux Mark) O RO) (D : Type) where
  dist : (z : O) → PMF (RO z)
  deal : Prog O RO (Keys × (Party → S.State) × S.Shared)
  secrets : (Secrets → Secrets) → S.State → S.State
  base : D → Change
  change : D → Keys → Party → S.State → S.State
variable {S : Scheme (terms Aux Mark) O RO} (K : Dealt S D) (o : Origin) (C : Finset Party)
/-- What the adversary gets at the start. -/
abbrev View (S : Scheme (terms Aux Mark) O RO) := Table × (Party → Option S.State)
/-- An adversary makes the moves of the game of S, a choice and a change. -/
abbrev Player (S : Scheme (terms Aux Mark) O RO) (D α : Type) := View S → Prog _ (Reply o (Move.Reply (S := S)) D) α
/-- Marks the calls of oracles. -/
abbrev isOracle : (Move S ⊕ D) ⊕ o.Choice → Bool := onBelow (onBelow Move.isOracle)
/-- A makes at most qH oracle calls and sends at most M messages. The choice and the change count as messages. -/
def Bounded (A : Player o S D α) (qH M : ℕ) : Prop :=
  ∀ x, Law.Calls (isOracle o) (A x) qH ∧ Law.Calls (!isOracle o ·) (A x) M
/-- The entries that a move adds to the record, from the keys and the state before the move. -/
abbrev Noting (S : Scheme (terms Aux Mark) O RO) (N : Type) := Keys → Config S → (x : Move S) → x.Reply → List N
namespace Dealt
/-- The reply to a message that comes too early. -/
def refusal : (x : Move S) → x.Reply
  | .oracle z => (K.dist z).support_nonempty.some | .step .. | .corrupt _ | .ideal .. => none
def early : (x : Move S ⊕ D) → Named Move.Reply D x | .inl x => K.refusal x | .inr _ => ()
/-- A view with all halves c0 and the handle set to 0. -/
def hide (y : View S) : View S :=
  (IdealKeygen.fill 0 y.1, fun i => (y.2 i).map (K.secrets fun p => { p with table := IdealKeygen.fill 0 p.table, handle := 0 }))
/-- The log and all states with the halves b. -/
def filled (b : Halves) (g : Config S) : Config S :=
  ⟨{ g.log with pub := IdealKeygen.fill b g.log.pub }, fun i => K.secrets (fun p => { p with table := IdealKeygen.fill b p.table }) (g.state i), g.shared⟩
/-- The log and all states after the change. -/
def changed (d : D) (κ : Keys) (g : Config S) : Config S :=
  ⟨{ g.log with pub := (K.base d).table g.log.pub }, fun i => K.change d κ i (g.state i), g.shared⟩
/-- The dealer's view for the adversary, the keys and the first state. -/
def opening : Prog O RO (View S × Keys × Config S) := (fun y =>
  ((y.1.table, fun i => if i ∈ C then some (y.2.1 i) else none), y.1, ⟨⟨y.1.table, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩)) <$> K.deal

/-! ## The games -/
section
variable {Q σ Z : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (ora : (z : O) → Prog (Q ⊕ Z) (Two R V) (RO z)) (u : σ)
  (host : (x : Move S) → Config S × σ → Prog (Q ⊕ Z) (Two R V) (x.Reply × Config S × σ)) (note : Noting S N)
  (last : α → List N → Config S × σ → Prog (Q ⊕ Z) (Two R V) β)
/-- A layer that plays the game of S by host and last. It keeps the keys, a state that starts at u, and a record to which
note adds entries. No step reads the record. -/
def keeping : Layer (View S) (Move.Reply (S := S)) α Unit R β :=
  recorded (α := α) ⟨Keys × Config S × σ, Z, V, ν, fun _ => (fun y => (y.1, y.2.1, y.2.2, u)) <$> (K.opening C).via ora,
      fun x s => (fun r => (r.1, s.1, r.2)) <$> host x s.2, fun a s => last a [] s.2⟩ []
    (fun x s r l => note s.1 s.2.1 x r.1 ++ l) fun a s l => last a l s.2
/-- This layer with the three stages. It shows the view with no halves c0, draws at the first choice, and applies the first
change after it, where turn moves its own state. It returns lost if no change was made or if an error is long. -/
def playing (lost : β) (turn : Config S → σ → σ := fun _ u => u) : Layer (View S) (Reply o (Move.Reply (S := S)) D) α Unit R β :=
  let L := K.keeping C ν ora u host note last
  drawn (late L Move.isOracle K.refusal lost fun d s => let κ := (K.base d).moved s.1.1; let g := K.changed d s.1.1 s.1.2.1
      pure (decide (Short κ), (κ, g, turn g s.1.2.2), s.2)) (onBelow Move.isOracle) K.early
    (fun i => (fun y => (K.hide y.1, (), none, y.2)) <$> L.first i)
    fun c _ s => (fun κ => (bodies κ, s.1, (κ, K.filled (bodies κ) s.2.1.2.1, s.2.1.2.2), s.2.2)) <$> sample (o.draw c s.2.1.1)
end
/-- The chance that A makes its choice and a change that leaves all errors short, and then reaches the goal win in the game
with the model M. The goal reads the record. -/
def chance (M : Model S) (note : Noting S N) (win : List N → Goal S α) (A : Player o S D α) : ℝ :=
  let ora (z : O) : Prog (Empty ⊕ O) (Two Nothing RO) (RO z) := call (Sum.inr z)
  Game.chance (K.playing o C K.dist ora () (fun x g => (fun r => (r.1, r.2, ())) <$> (M.answer x g.1).via ora) note
    (fun a l g => (fun b => decide b) <$> (win l a g.1).via ora) false) A

/-! ## The form on request -/
variable (W : Rule S)
/-- The parties keep a store beside their states. The stages leave it empty. -/
def held : Dealt W.scheme D where
  dist := K.dist
  deal := (fun y => (y.1, fun i => (y.2.1 i, W.empty), y.2.2)) <$> K.deal
  secrets f s := (K.secrets f s.1, s.2)
  base := K.base
  change d κ i s := (K.change d κ i s.1, s.2)
end Dealt
variable (W : Rule S)
/-- The record on request. A sent message stands for a message of S, and a new input adds no entry. -/
def Noting.held (note : Noting S N) : Noting W.scheme N
  | κ, g, .step i run (.inr (.inl x)), r =>
      note κ ⟨W.log g.log, fun j => (g.state j).1, g.shared⟩ (.step i run (.inr x)) (r.map fun y => (W.read y.1, y.2))
  | _, _, _, _ => []

/-! ## Code between two games with stages -/
/-- The stage: before the choice, before the change, or after it. -/
inductive Stage | choosing | changing | signing
section
variable {I J Q G G' D₀ : Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type}
/-- The code c, for a caller that also makes a choice and a change. Both go below, by choose and tell, and c updates its own
state by fill and change. Before the change, a call that oracle does not mark gets the reply no. up renames the calls of c. -/
def through (c : Quantum.Code I R α J RG β) (oracle : Q → Bool) (no : (x : Q) → R x) (up : (y : G) → Prog G' RG' (RG y))
    (choose : D₀ → Prog G' RG' (Option Halves)) (tell : D → Prog G' RG' Unit) (fill : Halves → c.σ → c.σ) (change : D → c.σ → c.σ) :
    Quantum.Code I (Drawn (Named R D) D₀ Halves) α J RG' β where
  σ := Stage × c.σ
  first j := (fun y => (y.1, .choosing, y.2)) <$> (c.first j).via up
  host
    | .inl (.inl x), s => if s.1 = .signing ∨ oracle x then (fun r => (r.1, s.1, r.2)) <$> (c.host x s.2).via up else pure (no x, s)
    | .inl (.inr d), s => (fun _ => ((), if s.1 = .changing then (.signing, change d s.2) else s)) <$> tell d
    | .inr k, s => (fun r => (r, r.elim s fun b => (.changing, fill b s.2))) <$> choose k
  last a s := (c.last a s.2).via up
end
/-- The relay of Graupel/Turns/Request/Statement/Rule, which passes the choice and the change on. -/
def relay : Quantum.Code (View W.scheme) (Reply o (Move.Reply (S := W.scheme)) D) α (View S) (Reply o (Move.Reply (S := S)) D) α :=
  through W.relay Move.isOracle (K.held W).refusal (fun x => call (Sum.inl (Sum.inl x))) (fun c => call (Sum.inr c))
    (fun d => call (Sum.inl (Sum.inr d))) (fun _ k => k) fun _ k => k
/-- A makes at most qH oracle calls and sends at most M messages, beside the new inputs of the rule. -/
def BoundedHeld (A : Player o W.scheme D α) (qH M : ℕ) : Prop :=
  ∀ x, Law.Calls (isOracle o) (A x) qH ∧ Law.Calls (Sum.elim (Sum.elim W.isMessage fun _ => true) fun _ => true) (A x) M
end Graupel.Turns.Keys
