import Sylvanite.Spec.Cost.Drive
import Sylvanite.Spec.Final.RedOne
import Sylvanite.Spec.Final.Password
import Sylvanite.Spec.WireGames
/-!
A layer turns an adversary against one game into an adversary against another. It is a state
machine under the driver of Drive.lean, whose oracle calls go to the game below.
-/
open Aeneas Aeneas.Std
namespace Sylvanite.Cost
open Final Model Scheme Impl

section
variable {G G' α : Type} {RG : G → Type} {RG' : G' → Type}

/-- A tick or a hash call. -/
noncomputable def own (q : timed.E ⊕ Bytes) : timed.Adv G RG (SumR timed.RE (fun _ => Block) q) :=
  alone (Comp.ask q)

/-- A uniform word, at one step. -/
noncomputable def word : timed.Adv G RG Word := do
  own (.inl (1 : ℕ))
  Comp.coin (PMF.uniformOfFintype Word)

/-- A machine whose oracle is the hash function. -/
noncomputable def embed (B : Machine Bytes (fun _ => Block) α) : timed.Adv G RG α :=
  B.subst fun
    | .inl (.tick n) => own (.inl n)
    | .inl .word => word
    | .inr b => own (.inr b)

/-- Strings that the program's test refuses go to a private table. -/
def routed (P : Program) (b : Bytes) : Upper Bytes (fun _ => Block) Block :=
  match toSlice b with
  | some s => do
    Upper.op (.tick (P.routeTr s).length)
    if Option.ofResult (P.route s) = some true then Upper.call b else Upper.op (.priv b)
  | none => Upper.call b

/-- How calls of the game below are read from strings, and their answers written. -/
structure Below (G' : Type) (RG' : G' → Type) where
  dec : List Bytes → Option G'
  enc : ∀ g, RG' g → List Bytes

/-- Answers from below are cut to 2^10 strings of 2^24 bytes, which those of the games never reach. -/
def clip (m : List Bytes) : List Bytes := (m.take (2 ^ 10)).map (·.take (2 ^ 24))

/-- The environment of a layer. Each routed step has an empty private table, run by the table code. -/
noncomputable def layerEnv (P : Program) (D : Below G' RG') :
    Env ((timed.E ⊕ Bytes) ⊕ G') (SumR (SumR timed.RE fun _ => Block) RG') where
  tick n := own (.inl n)
  word := word
  hash b := own (.inr b)
  run r f := if r then embed (Upper.lift (routed P) (f.tree Env.fuel [])).compile
    else alone (f.tree Env.fuel [])
  put _ _ := pure none
  mark := pure none
  undo := pure none
  ask m := (D.dec m).elim (pure none) fun g => (fun r => some (clip (D.enc g r))) <$> call g

end

/-- A layer: a machine and how values are written for it. The adversary above is given a `κ` and
returns an `α`; the one below is given a `κ'` and returns a `β`. -/
structure Layer (G : Type) (RG : G → Type) (G' : Type) (RG' : G' → Type) (κ κ' α β : Type) where
  P : Program
  /-- The test of routed strings does not panic. -/
  routes : ∀ s, (Option.ofResult (P.route s)).isSome
  C : Codec G RG
  D : Below G' RG'
  start : κ' → List Bytes
  give : List Bytes → κ
  out : α → List Msg
  result : List (List Bytes) → β

namespace Layer
variable {G G' κ κ' α β : Type} {RG : G → Type} {RG' : G' → Type} (L : Layer G RG G' RG' κ κ' α β)

noncomputable abbrev env := layerEnv L.P L.D

/-- The replies to the messages, and then those to opcode 255 up to the first that is empty; `none` if `n` of these are
not empty. -/
noncomputable def finish : List Msg → ℕ → L.P.σ → timed.Adv G' RG' (Option (List (List Bytes)))
  | m :: ms, n, s => Env.andThen (L.env.go L.P Env.fuel s false m []) fun o =>
      Option.map (o.2 :: ·) <$> finish ms n o.1
  | [], n + 1, s => Env.andThen (L.env.go L.P Env.fuel s false (255#u8, []) []) fun o =>
      if o.2 = [] then pure (some []) else Option.map (o.2 :: ·) <$> finish [] n o.1
  | [], 0, _ => pure none

/-- The machine gets its start, the adversary gets the reply and runs once, and the machine gets the
adversary's output. `none` is a refusal, here or above. -/
noncomputable def run (A : κ → timed.Adv G RG (Option α)) (k : κ') : timed.Adv G' RG' (Option β) :=
  Env.andThen (L.env.go L.P Env.fuel L.P.init false (0#u8, L.start k) []) fun o => do
    let (some a, some s) ← (A (L.give o.2)).sim (L.env.serve L.P L.C) (some o.1) | pure none
    Option.map L.result <$> L.finish (L.out a) (2 ^ 128) s

end Layer

/-- Every coin is a uniform word and comes directly after a call that satisfies `tick`. -/
inductive Words {Q : Type} {R : Q → Type} {α : Type} (tick : Q → Prop) : Comp Q R α → Prop
  | pure (a) : Words tick (.pure a)
  | query (q) (k : R q → Comp Q R α) : (∀ r, Words tick (k r)) → Words tick (.query q k)
  | word (q) (k : R q → Word → Comp Q R α) : tick q → (∀ r w, Words tick (k r w)) →
      Words tick (.query q fun r => .sample (PMF.uniformOfFintype Word) (k r))

/-- A tick of at least one step. -/
def isTick {G : Type} : (timed.E ⊕ Bytes) ⊕ G → Prop
  | .inl (.inl n) => 1 ≤ (show ℕ from n)
  | _ => False

/-! ### How calls and answers are written -/

/-- A number in 16 bytes, least significant first. -/
def num (n : ℕ) : Bytes := (List.range 16).map fun i => BitVec.ofNat 8 (n / 256 ^ i)
def unnum (b : Bytes) : ℕ := Nat.ofDigits 256 (b.map BitVec.toNat)
def flag (b : Bool) : Byte := if b then 1 else 0

/-- The fields of an answer. Each call uses those that it needs. -/
structure Reply where
  leak : List ℕ := []
  a : Option Bytes := none
  b : Option Bytes := none
  outs : Option (List Bytes) := none
  ok : Bool := false

/-- The leakage in one byte per call, four flags, and the strings. -/
def Reply.enc (r : Reply) : List Bytes :=
  r.leak.map (BitVec.ofNat 8) :: [flag r.a.isSome, flag r.b.isSome, flag r.outs.isSome, flag r.ok] ::
    r.a.getD [] :: r.b.getD [] :: r.outs.getD []

def Reply.dec (m : List Bytes) : Reply :=
  let on i := decide ((m.getD 1 []).getD i 0 = 1)
  { leak := (m.getD 0 []).map BitVec.toNat
    a := if on 0 then some (m.getD 2 []) else none
    b := if on 1 then some (m.getD 3 []) else none
    outs := if on 2 then some (m.drop 4) else none
    ok := on 3 }

def Reply.of : ∀ q : Srv, q.Ans ℕ → Reply
  | .key _, r => { leak := r.1, a := r.2.map Prod.fst, b := r.2.map Prod.snd }
  | .corrupt _, r => { a := r }
  | .upkeep _, r | .eval .., r | .value .., r | .start .., r => { leak := r.1, a := r.2 }
  | .check .., r | .finish .., r => { leak := r.1, ok := r.2 }
  | .session .., r => { leak := r.1, a := r.2.1, b := r.2.2.1, outs := r.2.2.2 }

def Reply.to (r : Reply) : ∀ q : Srv, q.Ans ℕ
  | .key _ => (r.leak, r.a.bind fun a => r.b.map (a, ·))
  | .corrupt _ => r.a
  | .upkeep _ | .eval .. | .value .. | .start .. => (r.leak, r.a)
  | .check .. | .finish .. => (r.leak, r.ok)
  | .session .. => (r.leak, r.a, r.b, r.outs)

def srvMsg : Srv → Msg
  | .key none => (2#u8, [])
  | .key (some (j, l)) => (2#u8, [num j, l])
  | .corrupt i => (3#u8, [num i])
  | .upkeep i => (4#u8, [num i])
  | .eval i t r => (5#u8, [num i, t, r])
  | .value i t x => (6#u8, [num i, t, x])
  | .check i t x y => (7#u8, [num i, t, x, y])
  | .session i t xs shown => (8#u8, num i :: t :: [flag shown] :: xs)
  | .start i t xs => (9#u8, num i :: t :: xs)
  | .finish j r => (10#u8, [num j, r])

/-- A hash value from its 136 bytes. -/
def block (m : List Bytes) : Block := fun i => Hash.wordAt (m.getD 0 []) i

def srvCodec (direct : Bool) : Codec Srv (Srv.Ans ℕ) where
  enc := Sum.elim (fun b => (1#u8, [b])) srvMsg
  dec | .inl _, m => block m | .inr q, m => (Reply.dec m).to q
  direct := direct

/-- The first string is the opcode. -/
def srvBelow : Below Srv (Srv.Ans ℕ) where
  dec
    | [[2]] => some (.key none)
    | [[2], j, l] => some (.key (some (unnum j, l)))
    | [[3], i] => some (.corrupt (unnum i))
    | [[4], i] => some (.upkeep (unnum i))
    | [[5], i, t, r] => some (.eval (unnum i) t r)
    | [[6], i, t, x] => some (.value (unnum i) t x)
    | [[7], i, t, x, y] => some (.check (unnum i) t x y)
    | [8] :: i :: t :: s :: xs => some (.session (unnum i) t xs (s = [1]))
    | [9] :: i :: t :: xs => some (.start (unnum i) t xs)
    | [[10], j, r] => some (.finish (unnum j) r)
    | _ => none
  enc q r := (Reply.of q r).enc

def oneCodec : Codec One fun q => q.srv.Ans ℕ where
  enc
    | .inl b => (1#u8, [b])
    | .inr (.eval t r) => (5#u8, [t, r])
    | .inr (.check t x y) => (7#u8, [t, x, y])
    | .inr .upkeep => (4#u8, [])
  dec | .inl _, m => block m | .inr q, m => (Reply.dec m).to q.srv
  direct := true

def oneBelow : Below One fun q => q.srv.Ans ℕ where
  dec
    | [[5], t, r] => some (.eval t r)
    | [[7], t, x, y] => some (.check t x y)
    | [[4]] => some .upkeep
    | _ => none
  enc q r := (Reply.of q.srv r).enc

end Sylvanite.Cost
