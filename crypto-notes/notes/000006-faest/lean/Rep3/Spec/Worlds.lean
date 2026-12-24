import Rep3.Spec.Network
/-!
# What it means to realise one instance of the box (figure `fig:box` of the paper)

This is straight-line simulation with the dummy adversary. One unbounded environment gives the honest parties their inputs when
it likes, reads their outputs, plays the corrupt party and schedules all messages. With its coins fixed, a world is a function from
the environment's actions so far to all that it has been shown.
-/
namespace Faest.Rep3
open Prog hiding pure bind

inductive Action where
  /-- an honest party joins with an extended identifier, which names its listing, and an input (cut or padded to its length) -/
  | join (i : Party) (ident input : Bits)
  | send (j : Party) (m : Bits)
  | deliver (i j : Party)

/-- The oldest action is first. -/
abbrev World := List Action → View Result

abbrev Acts : Sig := ⟨Action, fun _ => View Result⟩
abbrev Env := Prog Acts Bool

def interact (Z : Env) (w : World) : Prog Sig.empty Bool :=
  (Z.simulate (S := Acts) (fun a h => .pure (w (h ++ [a]), h ++ [a])) []).bind (.pure ·.1)

/-- All of this is arbitrary, and the environment may know it. -/
structure Setting where
  corrupt : Option Party
  /-- the strings that each honest party sends in the set-up -/
  fresh : Party → Seed × Seed
  /-- how a seed becomes a stream, for the streams other than the hidden one -/
  expand : Party → Seed → Stream

def netAfter {α : Type} (corrupt : Option Party) (code : Party → (ident input : Bits) → Proc α) (h : List Action) : Net α :=
  h.foldl (init := {}) fun N a => match a with
    | .join i ident input => N.join corrupt i (code i ident input)
    | .send j m => N.send corrupt j m
    | .deliver i j => N.deliver i j

namespace Setting
variable (E : Setting)

/-- The stream that the corrupt party does not hold, or `σ₂` if nobody is corrupt. -/
def hidden : Party := E.corrupt.getD 0 + 2

def streams (σ : Stream) (j : Party) (seed : Seed) : Stream := if j = E.hidden then σ else E.expand j seed

/-- The real world, with `σ` as the hidden stream. -/
def real (π : Protocol) (σ : Stream) : World := fun h =>
  (netAfter E.corrupt (fun i => π.start (E.streams σ) (E.fresh i) i) h).view E.corrupt

end Setting

/-! ## The ideal world -/

/-- The identifier and the input with which party `i` has joined. -/
def joined (h : List Action) (i : Party) : Option (Bits × Bits) :=
  h.findSome? fun | .join j ident input => if j = i then some (ident, input) else none | _ => none

def allJoined (corrupt : Option Party) (h : List Action) : Bool := ∀ i, corrupt ≠ some i → (joined h i).isSome

def Action.hide : Action → Action | .join i ident _ => .join i ident [] | a => a

/-- A simulator with its coins fixed. It sees the actions without the honest inputs. -/
structure Simulator where
  /-- the corrupt party's input, once it wants the box to run -/
  supply : List Action → Option Bits
  /-- given what the box has told it: the messages, and which honest parties are to get their output or `⊥` -/
  view : List Action → Option Result → View Unit

/-- The box runs once, at the first moment at which all honest parties have joined and the simulator supplies an input. -/
def boxOutput (corrupt : Option Party) (P : Program) (coins : BitVec P.coins) (S : Simulator) (h : List Action) : Option Output :=
  (List.range (h.length + 1)).findSome? fun n =>
    if allJoined corrupt (h.take n) then (S.supply ((h.take n).map Action.hide)).map fun x =>
      P.run (fun i => ofBits _ (if corrupt = some i then x else ((joined (h.take n) i).getD ([], [])).2)) coins
    else none

/-- What the box tells the adversary. -/
def Output.leak (o : Output) (corrupt : Option Party) : Result := (o.opened, corrupt.elim [] o.given)

/-- Unlike `fig:box`, nothing here stops a simulator from taking back a message or an output, or from stopping a party that has not joined. The real world
never does either and the environment sees the whole view, so a simulator that halts instead has the same error. -/
def ideal (corrupt : Option Party) (P : Program) (coins : BitVec P.coins) (S : Simulator) : World := fun h =>
  let out := boxOutput corrupt P coins S h
  let v := S.view (h.map Action.hide) (out.map (·.leak corrupt))
  ⟨v.messages, fun i => match v.status i, out with
    | .output _, some o => .output (o.to i)
    | .stopped, _ => .stopped
    | _, _ => .waiting⟩

/-! ## Realisation -/

def realProb (π : Protocol) (B : Nat) (E : Setting) (Z : Env) : Rat := Prog.prob do
  let σ ← bits B
  interact Z (E.real π σ.getLsbD)

def idealProb (P : Program) (sim : Stream → Simulator) (B : Nat) (corrupt : Option Party) (Z : Env) : Rat := Prog.prob do
  let σ ← bits B
  let coins ← bits P.coins
  interact Z (ideal corrupt P coins (sim σ.getLsbD))

/-- `π` realises the box for `P` with error `ε`, against at most one static corruption. The simulator has `B` random bits. -/
structure Realises (π : Protocol) (P : Program) (sim : Setting → Stream → Simulator) (B : Nat) (ε : Rat) : Prop where
  reads : π.Reads B
  close : ∀ E Z, realProb π B E Z ≤ idealProb P (sim E) B E.corrupt Z + ε ∧ idealProb P (sim E) B E.corrupt Z ≤ realProb π B E Z + ε
  /-- Until every honest party has joined, the two worlds are the same and use no coins. -/
  idle : ∀ (E : Setting) σ σ' coins h, allJoined E.corrupt h = false → E.real π σ h = ideal E.corrupt P coins (sim E σ') h

end Faest.Rep3
