import Common.Layer
/-! # Records on private cells give ideal frames

A protocol hands messages to links. A message has a *head*, which the network sees and which fixes the length, and a
*body*. A link sends it as a *record*: a tag, and the body plus a pad. The tag is the value of an oracle on the slot and
the body, and the pad is its value on the slot and the tag. A *slot* names sender, receiver, context and head, where the
context stands for the nonces of a connection and the count of the record. The adversary picks each context, so nonces
may repeat, as they do under a bad source or beside a copy of a process. A *clash* is a pair of messages that were sent
in one slot while neither end had fallen. Messages count by number, so two equal messages clash too. No sender refuses a clash. The game counts them, and a win counts if there
are at most r. The chance of more than r clashes, as when fresh nonces repeat, is a term to add.

Here the oracle's values for an ordered pair of parties are *cells* that the adversary reads only once an end has
fallen. This grants each pair an agreed and authentic key that leaks at a fall alone, and an encoding of slots that is
one to one. Statement/Link brings signatures, a KEM and a random oracle to this form. Parties fall at any time. The
claim holds for every protocol in which messages and falls stay (Grows), and for every program as adversary, with no
bound on its calls but for records handed over: an explicit simulator, which sees the heads alone until an end falls,
wins as often over ideal frames, up to guessed and repeated tags. For a bound on both sides, let the output hold a flag.

Ideal frames show one thing more than heads: on request, whether two messages are equal, ends and head included. The
simulator asks this at most r times, so never if r is 0. Each clash does show this bit, at any length of tags.

*Left out.* Ideal frames deliver a message any number of times, to any process of its receiver, so replay, order and the
tie of a message to its connection are not claimed. A process does not see a false tag. A fall opens each earlier
message of the party, so erasure, forward secrecy and the release of a party are not covered. Time is not counted. -/
noncomputable section
namespace Adaptive.Records
open Classical Common Function

/-- A protocol as a machine. Its code may call G. The list out holds each message made so far, with sender and
receiver. oracle answers a query and keeps the state. act runs any other step that the adversary may drive, a fall
among them, and take lets a process take a message from a party. -/
structure Net (G : Type) (RG : G → Type) (I α : Type) : Type 1 where
  (P Pid Hd St Act View O : Type) (Body : Hd → Type) (RO : O → Type)
  [group : ∀ h, AddCommGroup (Body h)] [finite : ∀ h, Fintype (Body h)]
  start : Prog G RG (I × St)
  out : St → List (P × P × (h : Hd) × Body h)
  owner : St → Pid → Option P
  fell : St → P → Prop
  oracle : (y : O) → St → Prog G RG (RO y)
  act : Act → St → Prog G RG (View × St)
  take : Pid → P → (h : Hd) × Body h → St → Prog G RG (View × St)
  win : α → St → Prog G RG Prop
attribute [instance] Net.group Net.finite
variable {G I α : Type} {RG : G → Type} (N : Net G RG I α)
namespace Net
abbrev Msg := (h : N.Hd) × N.Body h
/-- Messages stay in their places, and a fallen party stays fallen. -/
def Later (s s' : N.St) : Prop := N.out s <+: N.out s' ∧ ∀ p, N.fell s p → N.fell s' p
/-- Each step of the machine keeps messages and falls. -/
def Grows : Prop := (∀ a s, Leaves (fun r => N.Later s r.2) (N.act a s)) ∧ ∀ p q m s, Leaves (fun r => N.Later s r.2) (N.take p q m s)
/-- What the network sees: ends and head of each message, the messages with a fallen end, who fell, and whose each process is. -/
structure Shown where
  (heads : List (N.P × N.P × N.Hd)) (body : ℕ → Option N.Msg) (fell : N.P → Prop) (owner : N.Pid → Option N.P)
/-- The look at a state. -/
def shown (s : N.St) : N.Shown where
  heads := (N.out s).map fun y => (y.1, y.2.1, y.2.2.1)
  body i := (N.out s)[i]?.bind fun y => if N.fell s y.1 ∨ N.fell s y.2.1 then some y.2.2 else none
  fell := N.fell s
  owner := N.owner s

/-! ## Ideal frames -/
/-- The calls of both games. inject hands a process any message, if sender or receiver has fallen. -/
inductive Pub | ask (y : N.O) | act (a : N.Act) | inject (p : N.Pid) (q : N.P) (m : N.Msg) | look
abbrev Pub.Reply : N.Pub → Type | .ask y => N.RO y | .act _ => N.View | .inject .. => Option N.View | .look => N.Shown
/-- The answers to these calls. -/
def pub : (x : N.Pub) → N.St → Prog G RG (x.Reply N × N.St)
  | .ask y, s => (·, s) <$> N.oracle y s
  | .act a, s => N.act a s
  | .inject p q m, s => if ∃ b ∈ N.owner s p, N.fell s q ∨ N.fell s b then Prod.map some id <$> N.take p q m s else pure (none, s)
  | .look, s => pure (N.shown s, s)
/-- arrive delivers message number i to a process of its receiver, and same tells whether two messages are equal. -/
inductive Ideal | pub (x : N.Pub) | arrive (p : N.Pid) (i : ℕ) | same (i j : ℕ)
abbrev Ideal.Reply : N.Ideal → Type | .pub x => x.Reply N | .arrive .. => Option N.View | .same .. => Prop
/-- The ideal frames. -/
def frames : (x : N.Ideal) → N.St → Prog G RG (x.Reply N × N.St)
  | .pub x, s => N.pub x s
  | .arrive p i, s => match (N.out s)[i]? with
    | some y => if N.owner s p = some y.2.1 then Prod.map some id <$> N.take p y.1 y.2.2 s else pure (none, s)
    | none => pure (none, s)
  | .same i j, s => pure ((N.out s)[j]? = (N.out s)[i]?, s)
/-- **The game over ideal frames.** -/
def ideal (B : I → Prog N.Ideal (Ideal.Reply N) α) : Prog G RG Prop := do
  let y ← N.start; let r ← (B y.1).serve N.frames y.2
  N.win r.1 r.2

/-! ## Records -/
/-- Sender, receiver, context and head. -/
structure Slot (S : Type) where
  (src dst : N.P) (ctx : S) (hd : N.Hd)
variable {N} {S T : Type}
/-- The cell of the tag on a body, and the cell of the pad under a tag. -/
inductive Cell (N : Net G RG I α) (S T : Type) | tag (k : N.Slot S) (b : N.Body k.hd) | pad (k : N.Slot S) (t : T)
abbrev Cell.Val : N.Cell S T → Type | .tag .. => T | .pad k _ => N.Body k.hd
def Cell.slot : N.Cell S T → N.Slot S | .tag k _ => k | .pad k _ => k
def Cell.law [Fintype T] [Nonempty T] : (z : N.Cell S T) → PMF z.Val | .tag .. => unif T | .pad k _ => unif (N.Body k.hd)
section
variable {X : Type} {RX : X → Type} (read : (z : N.Cell S T) → Prog X RX z.Val) (k : N.Slot S)
/-- The record of a body. -/
def sealBy (b : N.Body k.hd) : Prog X RX (T × N.Body k.hd) := do
  let t ← read (.tag k b); let p ← read (.pad k t)
  pure (t, b + p)
/-- The body of a record, if its tag holds. -/
def openBy (t : T) (c : N.Body k.hd) : Prog X RX (Option (N.Body k.hd)) := do
  let p ← read (.pad k t); let t' ← read (.tag k (c - p))
  pure (if t' = t then some (c - p) else none)
end
/-- seal sends message number i in the slot k, open hands a record to a process, and peek reads a cell. -/
inductive Real (N : Net G RG I α) (S T : Type)
  | pub (x : N.Pub) | «seal» (i : ℕ) (k : N.Slot S) | «open» (p : N.Pid) (k : N.Slot S) (t : T) (c : N.Body k.hd)
  | peek (z : N.Cell S T)
abbrev Real.Reply : N.Real S T → Type
  | .pub x => x.Reply N | .seal _ k => Option (T × N.Body k.hd) | .open .. => Option N.View | .peek z => Option z.Val
/-- An end of the slot has fallen. -/
def Slot.Bare (k : N.Slot S) (fell : N.P → Prop) : Prop := fell k.src ∨ fell k.dst
/-- The one value that meets P, if there is one. -/
def pick {β : Type} (P : β → Prop) : Option β := if h : ∃ b, P b then some h.choose else none
/-- The messages sent in each slot, and the number of clashes. -/
abbrev Tally (N : Net G RG I α) (S : Type) := (N.Slot S → List ℕ) × ℕ
/-- A new message in a slot clashes with each earlier one. -/
def book (u : N.Tally S) (k : N.Slot S) (i : ℕ) : N.Tally S :=
  if i ∈ u.1 k then u else (update u.1 k (i :: u.1 k), u.2 + (u.1 k).length)
/-- Code on the first of two families of calls. -/
def left {X Z β : Type} {RX : X → Type} {V : Z → Type} (p : Prog X RX β) : Prog (X ⊕ Z) (Two RX V) β := p.via fun y => call (Sum.inl y)
/-- A call of the second family. -/
def cell {X Z : Type} {RX : X → Type} {V : Z → Type} (z : Z) : Prog (X ⊕ Z) (Two RX V) (V z) := call (Sum.inr z)
/-- The links. A record that passes its test is taken as a message of the slot's sender. -/
def records : (x : N.Real S T) → N.St × N.Tally S → Prog (G ⊕ N.Cell S T) (Two RG Cell.Val) (x.Reply × N.St × N.Tally S)
  | .pub x, s => (fun y => (y.1, y.2, s.2)) <$> left (N.pub x s.1)
  | .seal i k, s => match pick fun b => (N.out s.1)[i]? = some (k.src, k.dst, ⟨k.hd, b⟩) with
    | some b => (fun w => (some w, s.1, if k.Bare (N.fell s.1) then s.2 else book s.2 k i)) <$> sealBy cell k b
    | none => pure (none, s)
  | .open p k t c, s => if N.owner s.1 p = some k.dst then do
      match ← openBy cell k t c with
      | some b => (fun y => (some y.1, y.2, s.2)) <$> left (N.take p k.src ⟨k.hd, b⟩ s.1)
      | none => pure (none, s)
    else pure (none, s)
  | .peek z, s => if z.slot.Bare (N.fell s.1) then (fun v => (some v, s)) <$> cell z else pure (none, s)
variable [Fintype T] [Nonempty T]
/-- **The game on records**: a win with at most r clashes. -/
def real (r : ℕ) : Layer I (Real.Reply (N := N) (S := S) (T := T)) α Unit RG Prop :=
  ⟨N.St × N.Tally S, N.Cell S T, Cell.Val, Cell.law, fun _ => (fun y => (y.1, y.2, fun _ => [], 0)) <$> left N.start,
    records, fun a s => (· ∧ s.2.2 ≤ r) <$> left (N.win a s.1)⟩

/-! ## The simulator -/
/-- It keeps the last look at the network, the records that it made up, by message, and the number of clashes. -/
structure Sim (N : Net G RG I α) (S T : Type) where
  (seen : N.Shown) (wires : (k : N.Slot S) → List (ℕ × T × N.Body k.hd)) (count : ℕ)
/-- Code of the simulator calls the ideal frames and a private table of cells. -/
abbrev Code (N : Net G RG I α) (S T : Type) := Prog (N.Ideal ⊕ N.Cell S T) (Two (Ideal.Reply N) Cell.Val)
def below (x : N.Ideal) : N.Code S T (x.Reply N) := call (Sum.inl x)
/-- The body of message i, if the last look shows it. -/
def Sim.plain (s : N.Sim S T) (k : N.Slot S) (i : ℕ) : Option (N.Body k.hd) := pick fun b => s.seen.body i = some ⟨k.hd, b⟩
/-- A cell of a pair with a fallen end. It fits the records that were made up, and is else a private uniform value. -/
def Sim.read (s : N.Sim S T) : (z : N.Cell S T) → N.Code S T z.Val
  | .tag k b => ((s.wires k).find? fun w => s.plain k w.1 = some b).elim (cell _) fun w => pure w.2.1
  | .pad k t => ((s.wires k).find? fun w => w.2.1 = t).elim (cell _) fun w => pure (w.2.2 - (s.plain k w.1).getD 0)
/-- A call that may change the machine, and then a new look. -/
def Sim.step (s : N.Sim S T) (x : N.Ideal) : N.Code S T (x.Reply N × N.Sim S T) := do
  let y ← below x
  pure (y, { s with seen := ← below (.pub .look) })
/-- The record of an earlier message that equals message i. -/
def twin {β : Type} (i : ℕ) : List (ℕ × β) → N.Code S T (Option β)
  | [] => pure none
  | w :: l => below (.same i w.1) >>= fun y => if y then pure (some w.2) else twin i l
/-- The record of message i between parties that have not fallen: an earlier one if the message is the same, and else
uniform strings. Past r clashes the simulator gives up. -/
def Sim.madeUp (r : ℕ) (s : N.Sim S T) (i : ℕ) (k : N.Slot S) : N.Code S T (Option (T × N.Body k.hd) × N.Sim S T) :=
  match (s.wires k).find? fun w => w.1 = i with
  | some w => pure (some w.2, s)
  | none => if s.count + (s.wires k).length ≤ r then twin i (s.wires k) >>= fun o =>
      (fun w => (some w, ⟨s.seen, update s.wires k ((i, w) :: s.wires k), s.count + (s.wires k).length⟩)) <$>
        o.elim (sample (unif (T × N.Body k.hd))) pure
    else pure (none, s)
/-- Its answers. -/
def Sim.host (r : ℕ) : (x : N.Real S T) → N.Sim S T → N.Code S T (x.Reply × N.Sim S T)
  | .pub (.ask y), s => (·, s) <$> below (.pub (.ask y))
  | .pub x, s => s.step (.pub x)
  | .seal i k, s => if s.seen.heads[i]? = some (k.src, k.dst, k.hd) then
      if k.Bare s.seen.fell then (fun w => (some w, s)) <$> sealBy s.read k ((s.plain k i).getD 0) else s.madeUp r i k
    else pure (none, s)
  | .open p k t c, s => if s.seen.owner p = some k.dst then
      if k.Bare s.seen.fell then do
        match ← openBy s.read k t c with
        | some b => s.step (.pub (.inject p k.src ⟨k.hd, b⟩))
        | none => pure (none, s)
      else match (s.wires k).find? fun w => w.2 = (t, c) with
        | some w => s.step (.arrive p w.1)
        | none => pure (none, s)
    else pure (none, s)
  | .peek z, s => if z.slot.Bare s.seen.fell then (fun v => (some v, s)) <$> s.read z else pure (none, s)
/-- **The simulator**, as a layer between the adversary and the ideal frames. -/
def simulator (r : ℕ) : Layer I (Real.Reply (N := N) (S := S) (T := T)) α I (Ideal.Reply N) α :=
  ⟨N.Sim S T, N.Cell S T, Cell.Val, Cell.law, fun i => (fun v => (i, ⟨v, fun _ => [], 0⟩)) <$> below (.pub .look),
    Sim.host r, fun a _ => pure a⟩
end Net
open Net

/-! ## The claims -/
/-- A claim on each machine, type of contexts and of tags, bound r on clashes, and adversary. -/
def Each (C : ∀ {G I α S T : Type} {RG : G → Type} [Fintype T] [Nonempty T] (N : Net G RG I α) (_ : ℕ)
    (_ : I → Prog (N.Real S T) Real.Reply α), Prop) : Prop :=
  ∀ (G I α S T : Type) (RG : G → Type) [Fintype T] [Nonempty T] (N : Net G RG I α) r (A : I → Prog (N.Real S T) Real.Reply α), C N r A
/-- **Records realize frames.** With n records handed to processes, the loss is n + r over the number of tags. -/
def Realizes : Prop := Each fun {_ _ _ _ T RG _ _} N r A => ∀ (E : Env _ RG) (n : ℕ), N.Grows →
  (∀ i, Law.Calls (· matches .open ..) (A i) n) →
  E.Pr ((real r).run A ()) ≤ E.Pr (N.ideal ((simulator r).run A)) + (n + r) / Fintype.card T
/-- The simulator passes each query on, makes one move for each move or record handed over, and asks at most r times
whether two messages are equal. For each call it reads at most two cells and makes at most two other calls. It answers a
query or a read of a cell by one call at most, with no draw and no change of state. To do so in superposition it needs a
scan of its records or a memory that is read in superposition, bodies of bounded length, and a PRF or an independent
family for its table. -/
def Frugal : Prop := Each fun {_ _ _ S T _ _ _} N r A => (∀ i (n : ℕ),
  (∀ o : N.O → Bool, Law.Calls (fun | .pub (.ask y) => o y | _ => false) (A i) n →
    Law.Calls (fun | .pub (.ask y) => o y | _ => false) ((simulator r).run A i) n) ∧
  (Law.Calls (fun | .pub (.act _) | .pub (.inject ..) | .open .. => true | _ => false) (A i) n →
    Law.Calls (fun | .pub (.act _) | .pub (.inject ..) | .arrive .. => true | _ => false) ((simulator r).run A i) n) ∧
  Law.Calls (· matches .same ..) ((simulator r).run A i) r) ∧
  (∀ (x : N.Real S T) s, (Sim.host r x s).Calls Sum.isRight 2 ∧
    (Sim.host r x s).Calls (Sum.elim (fun y => !y matches .same ..) fun _ => false) 2) ∧
  Law.Pointwise (fun x : N.Real S T => x matches .pub (.ask _) | .peek _) (Sum.elim (· matches .pub (.ask _)) fun _ => true) 1 (Sim.host r)
def Claim : Prop := Realizes ∧ Frugal
end Adaptive.Records
