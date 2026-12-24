import Sylvanite.Spec.Cost.TableCode
/-!
How reductions are built. A reduction is a Rust state machine. The driver runs the
adversary once, hands each of its calls to the machine as a message, carries out what the machine asks
for, and passes the machine's state from each step to the next. Values are written as strings and
read back at one step per byte. Bounds on time mean something only for a named `Program`, whose
fields are translated functions with their traces, and named codecs.
-/
open Aeneas Aeneas.Std sylvanite_reduce

namespace Sylvanite.Cost
open Final Leak Impl

abbrev RMsg := alloc.vec.Vec (alloc.vec.Vec U8)

/-- A state machine: its first state, its step function on (state, opcode, strings, words) under a
hash function, the test that routes a hash call to the public table, and their traces. -/
structure Program where
  σ : Type
  init : σ
  step : (Bytes → Block) → σ → U8 → RMsg → alloc.vec.Vec U64 → Result (σ × act.Act)
  stepTr : (Bytes → Block) → σ → U8 → RMsg → alloc.vec.Vec U64 → Trace
  route : Slice U8 → Result Bool
  routeTr : Slice U8 → Trace
  seq : ∀ s o m w, (code (step · s o m w) (stepTr · s o m w)).Seq

/-- An opcode and strings. -/
abbrev Msg := U8 × List Bytes

/-- What the machine runs in. `run` executes code, with routed hash calls if the flag is set;
`none` is a refusal. -/
structure Env (Q : Type) (R : Q → Type) where
  tick : ℕ → Comp Q R Unit
  word : Comp Q R Word
  hash : Bytes → Comp Q R Block
  run : {α : Type} → Bool → Code α → Comp Q R (Option α)
  put : Bytes → Block → Comp Q R (Option Unit)
  mark : Comp Q R (Option Unit)
  undo : Comp Q R (Option Unit)
  ask : List Bytes → Comp Q R (Option (List Bytes))

/-- A list as a vector. Lists of 2^31 entries or more are refused. -/
def toVec {α : Type} (l : List α) : Option (alloc.vec.Vec α) :=
  if h : l.length < 2 ^ 31 then some (.from l (by scalar_tac)) else none

def toMsg (m : List Bytes) : Option RMsg := (m.mapM fun b => toVec (u8s b)).bind toVec
def ofMsg (m : RMsg) : List Bytes := m.val.map fun v => bytesV v.val
def size (m : List Bytes) : ℕ := (m.map (·.length + 1)).sum
/-- All strings and their number are below 2^31. -/
def Short (m : List Bytes) : Prop := m.length < 2 ^ 31 ∧ ∀ b ∈ m, b.length < 2 ^ 31

namespace Env
variable {Q α β : Type} {R : Q → Type} (E : Env Q R) (P : Program)

/-- Continues unless the first part is refused. -/
def andThen (c : Comp Q R (Option α)) (k : α → Comp Q R (Option β)) : Comp Q R (Option β) :=
  c >>= fun o => o.elim (pure none) k

def words : ℕ → Comp Q R (List Word)
  | 0 => pure []
  | n + 1 => do let w ← E.word; (w :: ·) <$> words n

/-- Steps until the machine returns, at most `n` of them. `none`: it panicked, a value was too long
or a call was refused. -/
def go : ℕ → P.σ → Bool → Msg → List Word → Comp Q R (Option (P.σ × List Bytes))
  | 0, _, _, _, _ => pure none
  | n + 1, s, routed, m, ws => do
    E.tick (size m.2 + ws.length)
    let some m' := toMsg m.2 | pure none
    let some w := toVec (u64s ws) | pure none
    andThen (E.run routed (code (P.step · s m.1 m' w) (P.stepTr · s m.1 m' w))) fun
      | (s, .Draw k b) => do go n s b (0#u8, []) (← E.words k.val)
      | (s, .Ask a) => do
        E.tick (size (ofMsg a))
        andThen (E.ask (ofMsg a)) fun r => go n s false (0#u8, r) []
      | (s, .Echo a) => go n s false (0#u8, ofMsg a) []
      | (s, .Put b v) => andThen (E.put (bytesV b.val) (blockV v)) fun _ => go n s false (0#u8, []) []
      | (s, .Mark) => andThen E.mark fun _ => go n s false (0#u8, []) []
      | (s, .Undo) => andThen E.undo fun _ => go n s false (0#u8, []) []
      | (s, .Return a) => (fun _ => some (s, ofMsg a)) <$> E.tick (size (ofMsg a))

/-- More steps than any call takes. -/
def fuel : ℕ := 2 ^ 64

/-- One message after another; the replies. -/
def feed : List Msg → P.σ → Comp Q R (Option (List (List Bytes)))
  | [], _ => pure (some [])
  | m :: ms, s => andThen (E.go P fuel s false m []) fun o => Option.map (o.2 :: ·) <$> feed ms o.1

end Env

/-- How the calls of an adversary and their answers are written. If `direct`, hash calls go past
the machine. -/
structure Codec (G : Type) (RG : G → Type) where
  enc : Bytes ⊕ G → Msg
  dec : ∀ q : Bytes ⊕ G, List Bytes → SumR (fun _ => Block) RG q
  direct : Bool

open Classical in
/-- On every path the adversary returns an output and not a refusal, what it writes is `Short`, and it writes at
most `l` bytes in its calls and `l` in its output, with one more for each string. -/
def Codec.Writes {G α : Type} {RG : G → Type} (C : Codec G RG) (out : α → List Msg)
    (A : timed.Adv G RG (Option α)) (l : ℕ) : Prop :=
  let w := fun q => if Short (C.enc q).2 then size (C.enc q).2 else l + 1
  A.Bound (Sum.elim (Sum.elim (fun _ => 0) fun b => w (.inl b)) fun q => w (.inr q)) l fun a =>
    ∃ x, a = some x ∧ (∀ m ∈ out x, Short m.2) ∧ ((out x).map (size ·.2)).sum ≤ l

/-- The ticks of the adversary add up to at most `t` steps. -/
def Ticks {G α : Type} {RG : G → Type} (A : timed.Adv G RG α) (t : ℕ) : Prop :=
  A.Cost (Sum.elim (Sum.elim (fun n : ℕ => n) fun _ => 0) fun _ => 0) t

namespace Env
variable {Q G α : Type} {R : Q → Type} {RG : G → Type} (E : Env Q R) (P : Program) (C : Codec G RG)

/-- One call. After a refusal the state is `none`. -/
def answer (q : Bytes ⊕ G) : Option P.σ → Comp Q R (SumR (fun _ => Block) RG q × Option P.σ)
  | some s => (fun o => (C.dec q (o.elim [] Prod.snd), o.map Prod.fst)) <$>
      E.go P fuel s false (C.enc q) []
  | none => pure (C.dec q [], none)

def serve : ∀ q : (timed.E ⊕ Bytes) ⊕ G, Option P.σ →
    Comp Q R (SumR (SumR timed.RE fun _ => Block) RG q × Option P.σ)
  | .inl (.inl n), s => (·, s) <$> E.tick n
  | .inl (.inr b), s => if C.direct then (·, s) <$> E.hash b else E.answer P C (.inl b) s
  | .inr q, s => E.answer P C (.inr q) s

/-- The machine gets `start`, the adversary gets its reply and runs, and the machine gets the
adversary's output, written by `out`. The result is the list of its last replies. -/
def drive (start : Msg × List Word) (A : List Bytes → timed.Adv G RG (Option α)) (out : α → List Msg) :
    Comp Q R (Option (List (List Bytes))) :=
  andThen (E.go P fuel P.init false start.1 start.2) fun o => do
    let (a, s) ← (A o.2).sim (E.serve P C) (some o.1)
    match a, s with
    | some a, some s => E.feed P (out a) s
    | _, _ => pure none

end Env

/-- The environment over the table operations. An oracle call is read from strings by `dec`
and its answer written by `enc`. -/
def tableEnv {X : Type} {RX : X → Type} (P : Program) (dec : List Bytes → Option X)
    (enc : ∀ x, RX x → List Bytes) : Env (TOp ⊕ X) (SumR TOp.Ans RX) where
  tick n := Upper.op (.tick n)
  word := Upper.op .word
  hash b := Upper.op (.hash b)
  run routed f := Upper.lift (fun b =>
    match routed, toSlice b with
    | true, some s => do
      Upper.op (.tick (P.routeTr s).length)
      if Option.ofResult (P.route s) = some true then Upper.op (.hash b) else Upper.op (.priv b)
    | _, _ => Upper.op (.hash b)) (f.tree Env.fuel [])
  put b v := some <$> Upper.op (.put b v)
  mark := some <$> Upper.op .mark
  undo := some <$> Upper.op .undo
  ask m := (dec m).elim (pure none) fun x => (fun r => some (enc x r)) <$> Upper.call x

end Sylvanite.Cost
