import Aeneas
/-!
What an observer of time and memory access sees of a run: a list of events.

For every translated function `f`, the command `instrument` defines `Of.f.tr`, the trace of
`f` on the same arguments, from the term of `f` and the combinators below. Values come from `f`
itself, so there is no second program whose results could differ. Drops and boxes have no event.
-/
open Aeneas Aeneas.Std Result

namespace Sylvanite.Leak

inductive Ev
  /-- One step whose time and memory access do not depend on data. -/
  | op
  /-- The arm taken by an `if` or a `match`. -/
  | arm (i : ℕ)
  /-- An index, the ends of a range, or the operands of an operation of variable time. -/
  | see (v : List ℤ)
  /-- A vector needs room for at most this many bytes; growth may ask for twice as many. -/
  | alloc (bytes : ℕ)
  | call
  | ret
  /-- Values passed to `sylvanite_ct::public_*`. -/
  | pub (v : List ℕ)
  /-- A call of the hash oracle, in runs whose hash layer is an oracle (Spec/Cost/Code). -/
  | hash (m : List (BitVec 8))
  deriving DecidableEq

abbrev Trace := List Ev

namespace Tr
variable {α β : Type}

/-- `u a` if `m` returns `a`; nothing happens after a panic. -/
def after (m : Result α) (u : α → Trace) : Trace :=
  match m.match with
  | .ok a => u a
  | _ => []

/-- `let a ← m; ..`, where `t` is the trace of `m` and `u a` that of the rest. -/
def seq (t : Trace) (m : Result α) (u : α → Trace) : Trace := t ++ after m u

/-- The events `p` of evaluating operands come first. -/
def pre (p t : Trace) : Trace := p ++ t

def arm (i : ℕ) (t : Trace) : Trace := .arm i :: t

def call (t : Trace) : Trace := .call :: t ++ [.ret]

/-- The traces `bt x` of the body at the states `x` that the loop visits, in order. -/
def loop (body : α → Result (ControlFlow α β)) (bt : α → Trace) (x : α) : Trace :=
  after (Std.loop (fun s : α × Trace => body s.1 >>= fun
    | .cont y => ok (.cont (y, s.2 ++ bt s.1))
    | .done _ => ok (.done (s.2 ++ bt s.1))) (x, [])) id

end Tr

/-- The declassified values, in order. -/
def pubs (t : Trace) : List (List ℕ) := t.filterMap fun | .pub v => some v | _ => none

/-- Two runs that both return and declassify the same values have the same trace. -/
def SameTrace {α : Type} (m : Result α) (t : Trace) (m' : Result α) (t' : Trace) : Prop :=
  ∀ a a', m = ok a → m' = ok a' → pubs t = pubs t' → t = t'

/-- The trace `t x` of a run `f x` that returns is a function of the public part `view x` of the
arguments and of the declassified values. -/
def LeaksOnly {X V α : Type} (view : X → V) (f : X → Result α) (t : X → Trace) : Prop :=
  ∃ F : V → List (List ℕ) → Trace, ∀ x a, f x = ok a → t x = F (view x) (pubs (t x))

/-! Views of secret strings. -/
def lenS {α : Type} (s : Slice α) : ℕ := s.val.length
def lenV {α : Type} (v : alloc.vec.Vec α) : ℕ := v.val.length
def lens {α : Type} (v : alloc.vec.Vec (alloc.vec.Vec α)) : List ℕ := v.val.map lenV
def lens₃ {α : Type} (v : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec α))) : List (List ℕ) := v.val.map lens
def mapV {α β : Type} (f : α → β) (v : alloc.vec.Vec α) : List β := v.val.map f
def mapS {α β : Type} (f : α → β) (v : Slice α) : List β := v.val.map f

/-! Two values are related if they differ only in secrets. -/

/-- Wholly secret. -/
def Top {α : Type} (_ _ : α) : Prop := True
/-- The view `f` is public. -/
def On {α β : Type} (f : α → β) (a b : α) : Prop := f a = f b
/-- The length is public and the entries are related. -/
def RSlice {α : Type} (R : α → α → Prop) (a b : Slice α) : Prop := List.Forall₂ R a.val b.val
def RVec {α : Type} (R : α → α → Prop) (a b : alloc.vec.Vec α) : Prop := List.Forall₂ R a.val b.val
def RArr {α : Type} {n : Usize} (R : α → α → Prop) (a b : Array α n) : Prop :=
  List.Forall₂ R a.val b.val
/-- Whether there is a value is public. -/
def ROpt {α : Type} (R : α → α → Prop) : Option α → Option α → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False
def RRes {α ε : Type} (R : α → α → Prop) (S : ε → ε → Prop) :
    core.result.Result α ε → core.result.Result α ε → Prop
  | .Ok a, .Ok b => R a b
  | .Err a, .Err b => S a b
  | _, _ => False
def RProd {α β : Type} (R : α → α → Prop) (S : β → β → Prop) (p q : α × β) : Prop :=
  R p.1 q.1 ∧ S p.2 q.2

end Sylvanite.Leak
