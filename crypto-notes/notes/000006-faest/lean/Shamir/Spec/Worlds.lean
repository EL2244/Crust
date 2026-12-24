import Shamir.Spec.Scheme
import Rep3.Spec.Network
/-!
# One instance with n members: the network, the set-up, and what it means to realise the box

This follows `Rep3/Spec/Network.lean` and `Rep3/Spec/Worlds.lean`. A message is a list of elements of K. A program has three slots for inputs
and three for private outputs, and `Roles` gives each of their bits to a member.
-/
namespace Faest.Shamir
open Rep3 (K total Party Program Output Status Stream)
open Prog hiding pure bind
open List (finRange range)
variable {n : Nat} {α : Type}

abbrev Msg := List K

/-- In a round a member first sends, and then waits for all its messages. One that it does not wait for is read as []. -/
inductive Proc (n : Nat) (α : Type) where
  | done (a : α)
  | stop
  | round (send : Fin n → Option Msg) (wait : Fin n → Bool) (k : (Fin n → Msg) → Proc n α)

structure Trace (n : Nat) (α : Type) where
  sent : Fin n → List Msg
  status : Status α

/-- All that a process has done once it has received these messages. -/
def Proc.run : Proc n α → (Fin n → List Msg) → Trace n α
  | .done a, _ => ⟨fun _ => [], .output a⟩
  | .stop, _ => ⟨fun _ => [], .stopped⟩
  | .round send wait k, q =>
    let t : Trace n α :=
      if (finRange n).all fun j => !wait j || !(q j).isEmpty then
        (k fun j => if wait j then (q j).headD [] else []).run fun j => if wait j then (q j).tail else q j
      else ⟨fun _ => [], .waiting⟩
    ⟨fun j => (send j).toList ++ t.sent j, t.status⟩

structure Net (n : Nat) (α : Type) where
  proc : Fin n → Option (Proc n α) := fun _ => none
  /-- arrived i j are the messages from i that have reached j -/
  arrived : Fin n → Fin n → List Msg := fun _ _ => []

structure View (n : Nat) (α : Type) where
  /-- messages i j are those that the honest member i has sent to j, overwritten with zeros if j is honest -/
  messages : Fin n → Fin n → List Msg
  status : Fin n → Status α

/-- The strings of the three input slots. A member supplies the bits that it owns. -/
abbrev Input := Party → Bits

inductive Action (n : Nat) where
  | join (i : Fin n) (ident : Bits) (input : Input)
  /-- the corrupt member c sends j any message -/
  | send (c j : Fin n) (m : Msg)
  /-- the next message from the honest member i, if there is one, reaches j -/
  | deliver (i j : Fin n)

namespace Net
variable (N : Net n α) (corrupt : Members n)

def trace (i : Fin n) : Trace n α := (N.proc i).elim ⟨fun _ => [], .waiting⟩ (·.run (N.arrived · i))

def push (i j : Fin n) (m : Msg) : Net n α :=
  { N with arrived := fun i' j' => if i' = i ∧ j' = j then N.arrived i j ++ [m] else N.arrived i' j' }

def act (code : Fin n → Bits → Input → Proc n α) : Action n → Net n α
  | .join i ident input => { N with proc := fun j => if j = i ∧ corrupt i = false then (N.proc i).or (some (code i ident input)) else N.proc j }
  | .send c j m => if corrupt c then N.push c j m else N
  | .deliver i j => ((N.trace i).sent j)[(N.arrived i j).length]?.elim N (N.push i j)

def view : View n α where
  messages i j := if corrupt j then (N.trace i).sent j else ((N.trace i).sent j).map (·.map fun _ => 0)
  status i := (N.trace i).status

end Net

def viewAfter (corrupt : Members n) (code : Fin n → Bits → Input → Proc n α) (h : List (Action n)) : View n α :=
  (h.foldl (fun (N : Net n α) a => N.act corrupt code a) {}).view corrupt

/-! ## Streams and the set-up -/

inductive StreamId (n : Nat) where
  | own (i : Fin n)
  /-- for the dealings of i -/
  | share (i j : Fin n) | pad (i j : Fin n)
  | group (Q : BitVec n)
  deriving DecidableEq

def setOf (Q : BitVec n) : Members n := fun i => Q.getLsbD i

def StreamId.heldBy (i : Fin n) : StreamId n → Bool
  | .own a => a = i
  | .share a b | .pad a b => a = i ∨ b = i
  | .group Q => setOf Q i

abbrev Streams (n : Nat) := StreamId n → Stream

/-- Uniform streams of B bits each, cut from one string. -/
def cut (ids : List (StreamId n)) (B : Nat) (σ : BitVec (ids.length * B)) : Streams n := fun s k => k < B && σ.getLsbD (ids.idxOf s * B + k)

/-- What a member does after the set-up. -/
abbrev Protocol (n : Nat) := (i : Fin n) → (ident : Bits) → Input → Streams n → Proc n Output

def common (ids : List (StreamId n)) (i j : Fin n) : List (StreamId n) := ids.filter fun s => s.heldBy i && s.heldBy j

/-- 256 bits -/
abbrev Seed := K × K

/-- The strings that i sends to j in the set-up. -/
def strings (ids : List (StreamId n)) (fresh : StreamId n → Seed) (i j : Fin n) : Msg :=
  (common ids i j).flatMap fun s => [(fresh s).1, (fresh s).2]

/-- The seed of s at member i, the sum of one string from each holder. -/
def seedOf (ids : List (StreamId n)) (fresh : StreamId n → Seed) (i : Fin n) (got : Fin n → Msg) (s : StreamId n) : Seed :=
  let half (b : Nat) (mine : K) := sum fun j => if j = i then mine else times (s.heldBy j) ((got j).getD (2 * (common ids j i).idxOf s + b) 0)
  (half 0 (fresh s).1, half 1 (fresh s).2)

/-- The members exchange strings, and then compare their identifiers. -/
def Protocol.start (π : Protocol n) (ids : List (StreamId n)) (expand : StreamId n → Seed → Stream) (fresh : StreamId n → Seed)
    (i : Fin n) (ident : Bits) (input : Input) : Proc n Output :=
  let name : Msg := ident.map GF.ofBool
  .round (fun j => if j = i then none else some (strings ids fresh i j)) (· ≠ i) fun a =>
  .round (fun j => if j = i then none else some name) (· ≠ i) fun b =>
  if (finRange n).all fun j => j = i ∨ b j = name then π i ident input fun s => expand s (seedOf ids fresh i a s) else .stop

/-- A member reads only the first B bits of the streams that it holds. -/
def Protocol.Reads (π : Protocol n) (ids : List (StreamId n)) (B : Nat) : Prop := ∀ i ident input (τ τ' : Streams n),
  (∀ s ∈ ids, s.heldBy i → ∀ k, k < B → τ s k = τ' s k) → π i ident input τ = π i ident input τ'

/-! ## The two worlds -/

abbrev World (n : Nat) := List (Action n) → View n Output
abbrev Acts (n : Nat) : Sig := ⟨Action n, fun _ => View n Output⟩
abbrev Env (n : Nat) := Prog (Acts n) Bool

/-- The environment's guess and all its actions. -/
def interact (Z : Env n) (w : World n) : Prog Sig.empty (Bool × List (Action n)) :=
  Z.simulate (S := Acts n) (fun a h => .pure (w (h ++ [a]), h ++ [a])) []

/-- All of this is arbitrary, and the environment may know it. -/
structure Setting (n : Nat) where
  corrupt : Members n
  /-- the string that each honest member sends for each stream -/
  fresh : Fin n → StreamId n → Seed
  /-- how a seed becomes a stream, for the streams that a corrupt member holds -/
  expand : StreamId n → Seed → Stream

def hidden (corrupt : Members n) (s : StreamId n) : Bool := (finRange n).all fun i => !(corrupt i && s.heldBy i)

def Setting.streams (E : Setting n) (σ : Streams n) (s : StreamId n) (seed : Seed) : Stream :=
  if hidden E.corrupt s then σ s else E.expand s seed

def Setting.real (E : Setting n) (π : Protocol n) (ids : List (StreamId n)) (σ : Streams n) : World n :=
  viewAfter E.corrupt fun i => π.start ids (E.streams σ) (E.fresh i) i

/-- Who supplies each bit of an input slot, and who receives each bit of an output slot. -/
structure Roles (n : Nat) where
  (owner receiver : Party → Nat → Fin n)

/-- The opened values and the private outputs of the members of Q. The other bits are cleared. -/
def Roles.only (R : Roles n) (Q : Members n) (o : Output) : Output :=
  ⟨o.opened, fun a => (o.given a).mapIdx fun b v => v && Q (R.receiver a b)⟩

def joined (h : List (Action n)) (i : Fin n) : Option (Bits × Input) :=
  h.findSome? fun | .join j ident input => if j = i then some (ident, input) else none | _ => none

def allJoined (corrupt : Members n) (h : List (Action n)) : Bool := (finRange n).all fun i => corrupt i || (joined h i).isSome

def Action.hide : Action n → Action n | .join i ident _ => .join i ident fun _ => [] | a => a

/-- A simulator with its coins fixed. It sees the actions without the honest inputs. -/
structure Simulator (n : Nat) where
  /-- the inputs of the corrupt members, once it wants the box to run -/
  supply : List (Action n) → Option Input
  /-- given what the box has told it: the messages, and which honest members are to get their output or ⊥ -/
  view : List (Action n) → Option Output → View n Unit
  /-- two strings, which may collide under the hash -/
  pair : List (Action n) → Option Output → Msg × Msg

/-- Each bit comes from its owner. -/
def Roles.inputs (R : Roles n) (P : Program) (x : Fin n → Input) (a : Party) : BitVec (P.inputs a) :=
  bvOfFn _ fun b => (x (R.owner a b) a).getD b false

def inputOf (h : List (Action n)) (i : Fin n) : Input := (joined h i).elim (fun _ => []) (·.2)

/-- The box runs once, at the first moment at which all honest members have joined and the simulator supplies its inputs. -/
def boxOutput (corrupt : Members n) (R : Roles n) (P : Program) (coins : BitVec P.coins) (S : Simulator n) (h : List (Action n)) :
    Option Output :=
  (range (h.length + 1)).findSome? fun k =>
    if allJoined corrupt (h.take k) then (S.supply ((h.take k).map Action.hide)).map fun x =>
      P.run (R.inputs P fun i => if corrupt i then x else inputOf (h.take k) i) coins
    else none

def ideal (corrupt : Members n) (R : Roles n) (P : Program) (coins : BitVec P.coins) (S : Simulator n) : World n := fun h =>
  let out := boxOutput corrupt R P coins S h
  let v := S.view (h.map Action.hide) (out.map (R.only corrupt))
  ⟨v.messages, fun i => match v.status i, out with
    | .output _, some o => .output (R.only (· = i) o)
    | .stopped, _ => .stopped
    | _, _ => .waiting⟩

/-! ## Realisation -/

/-- What is fixed for a committee. -/
structure Frame (n : Nat) where
  /-- the number of corruptions -/
  d : Nat
  roles : Roles n
  ids : List (StreamId n)
  /-- the length of a stream -/
  length : Nat
  hash : Msg → K × K

namespace Frame
variable (Φ : Frame n)

def realProb (π : Protocol n) (E : Setting n) (Z : Env n) : Rat := Prog.prob do
  let σ ← bits (Φ.ids.length * Φ.length)
  let r ← interact Z (E.real π Φ.ids (cut Φ.ids Φ.length σ))
  return r.1

/-- A run of the ideal world, scored by f. -/
def idealRun (P : Program) (sim : Streams n → Simulator n) (corrupt : Members n) (Z : Env n)
    (f : Bool → Msg × Msg → Bool) : Rat := Prog.prob do
  let σ ← bits (Φ.ids.length * Φ.length)
  let coins ← bits P.coins
  let S := sim (cut Φ.ids Φ.length σ)
  let r ← interact Z (ideal corrupt Φ.roles P coins S)
  return f r.1 (S.pair (r.2.map Action.hide) ((boxOutput corrupt Φ.roles P coins S r.2).map (Φ.roles.only corrupt)))

def idealProb (P : Program) (sim : Streams n → Simulator n) (corrupt : Members n) (Z : Env n) : Rat :=
  Φ.idealRun P sim corrupt Z fun guess _ => guess

def collides (x : Msg × Msg) : Bool := x.1 ≠ x.2 ∧ Φ.hash x.1 = Φ.hash x.2

/-- The success of the collision finder that runs the environment, the box and the simulator. -/
def collisionProb (P : Program) (sim : Streams n → Simulator n) (corrupt : Members n) (Z : Env n) : Rat :=
  Φ.idealRun P sim corrupt Z fun _ x => Φ.collides x

/-- π realises the box for P against at most d static corruptions, with error ε plus the success of the collision finder.
Every hash has collisions, so this has content only for a named simulator. -/
structure Realises (π : Protocol n) (P : Program) (sim : Setting n → Streams n → Simulator n) (ε : Rat) : Prop where
  reads : π.Reads Φ.ids Φ.length
  close : ∀ (E : Setting n) Z, E.corrupt.size ≤ Φ.d →
    let error := ε + Φ.collisionProb P (sim E) E.corrupt Z
    Φ.realProb π E Z ≤ Φ.idealProb P (sim E) E.corrupt Z + error ∧ Φ.idealProb P (sim E) E.corrupt Z ≤ Φ.realProb π E Z + error
  /-- The same in the form that lets many instances share one collision finder. -/
  unlessCollision : ∀ (E : Setting n) Z, E.corrupt.size ≤ Φ.d →
    Φ.idealRun P (sim E) E.corrupt Z (fun guess x => guess && !Φ.collides x) ≤ Φ.realProb π E Z + ε
  /-- Until every honest member has joined, the two worlds are the same and use no coins. -/
  idle : ∀ (E : Setting n) σ σ' coins h, allJoined E.corrupt h = false →
    E.real π Φ.ids σ h = ideal E.corrupt Φ.roles P coins (sim E σ') h

end Frame
end Faest.Shamir
