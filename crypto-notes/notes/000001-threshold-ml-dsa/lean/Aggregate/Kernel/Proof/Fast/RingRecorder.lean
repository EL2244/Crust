import Aggregate.High.Statement.Recorder
import Aggregate.Kernel.Proof.Fast.Whole
import Aggregate.RingForm.Statement.Recorder
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast

open Aggregate.Iop.Fidelity.All (Circuit)
open Aggregate.High.Rec (Held place)

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R) (lb : R → Nat → R) {α β : Type}

namespace Ring

def verify (x : Circuit) (_ : Nat) (digest com bits : List (Lc R)) :=
  Top.verify O (salt O) (x.c.top true x.S) (All.parts O lb x.c true) [] digest com bits

def whole (x : Circuit) := outerRows O x.dims x.S (verify O lb x) (Fold.fold O x.S x.cz)

end Ring

namespace Near

def verify (x : Circuit) (lanes com bits : List (Lc R)) :=
  Top.verify O (salt O) (x.c.top false x.S) (All.parts O lb x.c false) lanes [] com bits

def lookUp (bs : List (List α)) (c : List α) (k : Nat) (d : α) : α :=
  lit k fun k => cond (Nat.blt k 2944) ((bs.getD (Nat.div k 64) []).getD (Nat.mod k 64) d) (c.getD k d)

def root (D : Dims) (verify : (lanes com bits : List (Lc R)) → M R (Left R β)) (clear : Left R β → List (Lc R))
    (fold : Lc R → List (Lc R) → List (Claim R) → M R α) : M R (Held R β × α) := do
  eqK O (var O (stmt 1)) (const O 65535)
  let h ← hashIn O (salt O) 0x1d (D.pre.map (fun x => some (const O x)) ++ List.replicate D.coms none)
  let _ ← seq (fun i => eqK O (var O (stmt (9 + i))) (h.2 i)) (List.range 7)
  let bits ← seq (fun _ => hintK O) (List.range D.words)
  let o ← verify (lanesOf O D) (h.1.drop D.pre.length) bits
  let _ ← each O (List.range D.words) fun i => eqK O (var O (stmt (D.payload + i))) (bits.getD i [])
  let _ ← each O (List.range 2064) fun i =>
    eqK O (var O (stmt (D.payload + D.words + 27 + i))) (lookUp (blocks 64 46 (clear o)) (clear o) (place i) [])
  let a ← fold (const O 65535) ((List.range 7).map fun i => var O (stmt (2 + i))) o.claims
  flush O
  pure (⟨h.1, h.2, bits, o⟩, a)

def whole (x : Circuit) := root O x.dims (verify O lb x) (·.rest.1.clear) (Fold.fold O x.S x.cz)

end Near

end Aggregate.Iop.Fidelity.Fast
