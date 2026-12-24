import Gyre.Async.Statement.Circuit.Base
/-! # Runs of a circuit under a fixed hash -/
open Common

noncomputable section
namespace Gyre.Async.Arith
open Classical Finset

/-- A run of a circuit in the ideal arithmetic, for some choice of fresh values and the hash `H`. It relates the circuit
to the list of its openings, in order, and to its result. -/
inductive Runs {α : Type} (H : Bytes → Out) : Circ Fq α → List (List Fq) → α → Prop
  /-- A circuit that returns `a` at once has no openings and the result `a`. -/
  | ret (a) : Runs H (.ret a) [] a
  /-- A request for fresh values may receive any value `v`, and the run continues with `v`. -/
  | fresh {n k vs a} (v) : Runs H (k v) vs a → Runs H (.ask (.fresh n) k) vs a
  /-- A hash request on the bytes `x` receives `H x`, and the run continues with it. -/
  | hash {x k vs a} : Runs H (k (H x)) vs a → Runs H (.ask (.hash x) k) vs a
  /-- Revealing a shared vector `v` records `v` as the next opening, and the run continues with `v`. -/
  | reveal {n v k vs a} : Runs H (k v) vs a → Runs H (.ask (.reveal n v) k) (List.ofFn v :: vs) a
  /-- A masked multiplication of `x` and `y` with mask `l` computes `x * y - l`. The run records this value as the next
  opening and continues with it. -/
  | multiply {n x y l k vs a} : Runs H (k (x * y - l)) vs a →
      Runs H (.ask (.multiply n x y l) k) (List.ofFn (x * y - l) :: vs) a

end Gyre.Async.Arith
