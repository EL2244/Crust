import NistP.Models.Link.Defs
/-!
# Writing down sequences of steps and of uses of rules

Two small state monads.  No proof rests on them: the checker sees their results only.
-/
namespace NistP.Link
open NistP.Arith.Net

instance : Add Lin := ⟨fun a b => ⟨a.terms ++ b.terms, a.c + b.c⟩⟩
instance : HMul Int Lin Lin := ⟨fun c a => ⟨a.terms.map fun e => (e.1, c * e.2), c * a.c⟩⟩
instance : Neg Lin := ⟨fun a => (-1 : Int) * a⟩
instance : Sub Lin := ⟨fun a b => a + -b⟩

def Lin.const (c : Int) : Lin := ⟨[], c⟩

/-- Steps so far, the newest first, and the number of elements. -/
abbrev NetM := StateM (List FStep × Nat)

/-- Stage `id` on `args`, with `n` results. -/
def app (id : Nat) (args : List Lin) (n : Nat) : NetM (List Lin) := fun (l, k) =>
  ((List.range' k n).map Lin.var, (⟨id, args, k, n⟩ :: l, k + n))

/-- The steps and the results of a computation on `nIn` inputs. -/
def NetM.build (nIn : Nat) (f : List Lin → NetM (List Lin)) : List FStep × List Lin :=
  let r := f ((List.range nIn).map Lin.var) ([], nIn)
  (r.2.1.reverse, r.1)

/-- Acts so far, the newest first, and the number of local values. -/
abbrev ActM := StateM (List Act × Nat)

/-- Use a rule whose program has `n` results, with the first variables given. -/
def use (rule : Nat) (vars : List Expr) (n : Nat := 0) (bits : List Sched.Sel := []) (glob : Bool := false) :
    ActM (List Expr) := fun (l, k) =>
  ((List.range' k n).map Expr.var,
    (.use { rule := rule, vars := vars.map some, bits := bits.map some, glob := glob } :: l, k + n))

/-- The acts, for `k` local values at the start. -/
def ActM.build (k : Nat) (f : ActM Unit) : List Act := (f ([], k)).2.1.reverse

end NistP.Link
