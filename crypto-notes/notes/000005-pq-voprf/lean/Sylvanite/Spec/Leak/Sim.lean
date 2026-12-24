import Sylvanite.Spec.Leak.Prim
/-!
The simulator of traces. For every translated function `f`, the command `simulate` defines
`Of.f.sim`: the code of `f`, step by step, except that `public_*` returns the next entry of a tape
in place of its argument, and that arithmetic gives zero where it would overflow. Run on any
arguments with the public view of a real run, and on the values that the real run declassifies, it
must produce the real trace.
-/
open Aeneas Aeneas.Std Result

namespace Sylvanite.Leak

abbrev Tape := List (List ℕ)

/-- Reads from a tape; returns a value, a trace and the rest of the tape. -/
def Sim (α : Type) := Tape → Result (α × Trace × Tape)

namespace Sim
variable {α β : Type}

/-- A library function `m` with trace `t`. -/
def prim (m : Result α) (t : Trace) : Sim α := fun p => m >>= fun a => ok (a, t, p)

/-- Arithmetic that cannot fail. -/
def arith [Inhabited α] (m : Result α) (t : Trace) : Sim α := fun p =>
  ok ((Option.ofResult m).getD default, t, p)

def bind (s : Sim α) (k : α → Sim β) : Sim β := fun p =>
  s p >>= fun a => k a.1 a.2.2 >>= fun b => ok (b.1, a.2.1 ++ b.2.1, b.2.2)

def onTrace (f : Trace → Trace) (s : Sim α) : Sim α := fun p => s p >>= fun a => ok (a.1, f a.2.1, a.2.2)
def pre (t : Trace) : Sim α → Sim α := onTrace (Tr.pre t)
def arm (i : ℕ) : Sim α → Sim α := onTrace (Tr.arm i)
def call : Sim α → Sim α := onTrace Tr.call

def loop (body : α → Sim (ControlFlow α β)) (x : α) : Sim β := fun p =>
  Std.loop (fun s : α × Trace × Tape => body s.1 s.2.2 >>= fun
    | (.cont y, t, p) => ok (.cont (y, s.2.1 ++ t, p))
    | (.done y, t, p) => ok (.done (y, s.2.1 ++ t, p))) (x, [], p)

/-- The next entry of the tape, read by `f`. -/
def next (f : List ℕ → Option α) : Sim α
  | v :: p => (f v).elim (fail .panic) fun a => ok (a, [.pub v], p)
  | [] => fail .panic

def word {t} (n : ℕ) : UScalar t := ⟨BitVec.ofNat _ n⟩
def public64 : Sim U64 := next fun v => v.head?.map word
def public_bool : Sim Bool := next fun v => v.head?.map (· != 0)
def public_slice (t : UScalarTy) : Sim (Slice (UScalar t)) :=
  next fun v => if h : v.length ≤ Usize.max then some (.from (v.map word) (by simpa using h)) else none

/-- A call whose trace `t` is known. -/
def given (a : α) (t : Trace) : Sim α := fun p => ok (a, t, p.drop (pubs t).length)

end Sim

/-- From the public view of the arguments of a run `f x` that returns and from the values that it
declassifies, the simulator `s` computes its trace `t x`. -/
def Simulates {X V α : Type} (view : X → V) (f : X → Result α) (t : X → Trace) (s : X → Sim α) : Prop :=
  ∀ x y a, view x = view y → f x = ok a → ∃ b, s y (pubs (t x)) = ok (b, t x, [])

/-- The same, and the simulator also finds the public part `out a` of the result, on which later calls rely. -/
def SimulatesTo {X V W α : Type} (view : X → V) (out : α → W) (f : X → Result α) (t : X → Trace)
    (s : X → Sim α) : Prop :=
  ∀ x y a, view x = view y → f x = ok a → ∃ b, s y (pubs (t x)) = ok (b, t x, []) ∧ out a = out b

/-- The view `f` of a value, or the error. -/
def okView {α ε W : Type} (f : α → W) : core.result.Result α ε → W ⊕ ε
  | .Ok a => .inl (f a)
  | .Err e => .inr e

end Sylvanite.Leak
