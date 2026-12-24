import Sylvanite.Spec.Code.HashView
import Sylvanite.Spec.Final.Refine
import Sylvanite.Spec.Bridge
/-!
Rust entry points as a `Scheme`. The leakage of a call is `none` if it panics or does not
terminate; otherwise it tells whether Blind refused its input before the first attempt, which is
all that the kind of an error shows beyond the call that failed.
-/
open Aeneas Aeneas.Std

namespace Sylvanite.Impl.Code
open Final Bridge

abbrev Str := Slice U8
abbrev Strs := alloc.vec.Vec (alloc.vec.Vec U8)

/-- The string fits in a slice. -/
def Fits (b : Bytes) : Prop := b.length ≤ Usize.max
instance (b) : Decidable (Fits b) := inferInstanceAs (Decidable (_ ≤ _))

def slice (b : Bytes) : Option Str :=
  if h : Fits b then some (.from (b.map (⟨·⟩)) (by simpa [Fits] using h)) else none

def vec (b : Bytes) : Option (alloc.vec.Vec U8) := (slice b).map (⟨·⟩)

def vecs (l : List Bytes) : Option Strs :=
  (l.mapM vec).bind fun v => if h : v.length ≤ Usize.max then some (.from v h) else none

/-- A call on two strings, if both can be passed. -/
def on₂ {α : Type} (f : Str → Str → α) (a b : Bytes) : Option α :=
  (slice a).bind fun a => (slice b).map (f a)

/-- The entry points. Results are read as byte strings. -/
structure Calls where
  (SK CK St Err : Type)
  /-- The error `InvalidInput`. -/
  invalid : Err → Bool
  derive : (master label : Str) → Result (core.result.Result Bytes Err)
  generate : (seed : Str) → Result (core.result.Result (SK × Bytes) Err)
  (secret ref : SK → Bytes)
  blindEval : SK → (tag req : Str) → Result (core.result.Result Bytes Err)
  evaluate : SK → (tag input : Str) → Result (core.result.Result Bytes Err)
  verify : SK → (tag input out : Str) → Result Bool
  /-- The public key, if every call on the stored key succeeds. -/
  upkeep : SK → Result (core.result.Result Bytes Err)
  validate : (pk : Str) → (ref : Option Str) → Result (core.result.Result CK Err)
  shorten : (pk : Str) → Result (core.result.Result Bytes Err)
  stored : (short ref : Str) → Result (core.result.Result CK Err)
  cref : CK → Bytes
  blind : CK → (tag : Str) → Strs → (rnd : Str) → Result (core.result.Result (Bytes × St) Err)
  finalize : St → (resp : Str) → Result (core.result.Result (List Bytes) Err × St)
  /-- The session after a call of Finalize whose argument could not be passed. -/
  spend : St → St

/-- The value of a call that returns. -/
def value {α : Type} (x : Result α) : Option α :=
  match x.match with
  | .ok a => some a
  | _ => none

/-- The leakage and the result of a call. `flag` is what the leakage shows if the call returns. -/
def shown {α ε : Type} (flag : core.result.Result α ε → Bool) (x : Result (core.result.Result α ε)) :
    Option Bool × Option α :=
  match value x with
  | some (.Ok a) => (some (flag (.Ok a)), some a)
  | some (.Err e) => (some (flag (.Err e)), none)
  | none => (none, none)

/-- A call other than Blind, refused if an argument could not be passed. -/
def plain {α ε : Type} (x : Option (Result (core.result.Result α ε))) : Option Bool × Option α :=
  x.elim (some true, none) (shown fun _ => true)

def Calls.validateOn (c : Calls) (pk : Bytes) :
    Option Bytes → Option (Result (core.result.Result c.CK c.Err))
  | none => (slice pk).map (c.validate · none)
  | some r => on₂ (fun pk r => c.validate pk (some r)) pk r

def Calls.blindOn (c : Calls) (k : c.CK) (t : Bytes) (xs : List Bytes) (rnd : Bytes) :
    Option Bool × Option (Bytes × c.St) :=
  match slice t, vecs xs, slice rnd with
  | some t, some xs, some rnd => shown (fun
    | .Err e => c.invalid e
    | _ => false) (c.blind k t xs rnd)
  | _, _, _ => (some true, none)

/-- The calls as a scheme. `S` gives the constants and the function that a key defines. The calls
ask no oracle: the hash function is part of the code. A label that is too long to be passed is
hashed by the specification. -/
noncomputable def Calls.scheme (c : Calls) {Leak} (S : Scheme Bytes (RB Bytes Block) Leak) :
    Scheme Bytes (RB Bytes Block) (Option Bool) where
  SK := c.SK
  CK := c.CK
  St := c.St
  nOut := S.nOut
  out := S.out
  seed := S.seed
  master := S.master
  reqId := S.reqId
  fn := S.fn
  secret := c.secret
  ref := c.ref
  cref := c.cref
  derive m l := if Fits l then pure ((plain (on₂ c.derive m l)).2.getD []) else S.derive m l
  keyGen s := pure (plain ((slice s).map c.generate))
  blindEval k t r := pure (plain (on₂ (c.blindEval k) t r))
  evaluate k t x := pure (plain (on₂ (c.evaluate k) t x))
  verify k t x y := pure <| match slice t, slice x, slice y with
    | some t, some x, some y => (value (c.verify k t x y)).elim (none, false) (some true, ·)
    | _, _, _ => (some true, false)
  upkeep k := pure (plain (some (c.upkeep k)))
  validate pk r := pure (plain (c.validateOn pk r))
  shorten pk := pure (plain ((slice pk).map c.shorten)).2
  stored sh r := pure (plain (on₂ c.stored sh r))
  blind k t xs := c.blindOn k t xs <$> Comp.coin S.seed
  finalize st r := pure <| match slice r with
    | some r => (value (c.finalize st r)).elim ((none, none), st) fun o =>
      (plain (some (.ok o.1)), o.2)
    | none => ((some true, none), c.spend st)

/-- What the code shows of the number of attempts. -/
def noAttempt (n : ℕ) : Option Bool := some (n == 0)

end Sylvanite.Impl.Code
