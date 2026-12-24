import Aggregate.Circuit.Statement.Fidelity.Outer
import Aggregate.Kernel.Proof.Fast.Recorder
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R)

def bitForms (x n : Nat) : List (Lc R) :=
  (List.range n).map fun i => if x.testBit i then const O 1 else []

def stackPoint (S : Stack) (slot row : List (Lc R)) (c : Nat) : List (Lc R) :=
  resize (resize (bitForms O c 2 ++ slot) S.mu ++ row.take 4 ++ row.drop 6) (S.mu + S.m) ++
    (row.drop 4).take 2 ++ bitForms O 14 S.lty

def demand (ok : Bool) : M R Unit := fun s => cond ok ((), s) ((), dead)

variable {α β : Type}

def innerRows (D : Dims) (verify : Nat → (digest com bits : List (Lc R)) → M R (Left R β)) (j : Nat) :
    M R (InnerRows R β) := do
  let h ← hashIn O (salt O) 0x1d (D.pre.map (fun x => some (const O x)) ++ List.replicate D.coms none)
  let ds ← seq (fun _ => hintK O) (List.range D.height)
  let c ← climb O (salt O) ds h.2
  let bits ← seq (fun _ => hintK O) (List.range D.words)
  let dg ← seq (fun _ => hintK O) (List.range 7)
  let o ← verify j dg (h.1.drop D.pre.length) bits
  pure ⟨h.1, ds, bits, dg, c.1, c.2, o⟩

def foldKey (ls : List (InnerRows R β)) : List (Lc R) :=
  (List.range 7).map (fun i => var O (stmt (2 + i))) ++ ls.flatMap (·.digest)

def foldClaims (S : Stack) (ls : List (InnerRows R β)) : List (Claim R) :=
  ls.zipIdx.flatMap fun x =>
    x.1.left.claims ++ [(stackPoint O S x.1.left.slot x.1.left.row x.2, x.1.left.value)]

def outerRows (D : Dims) (S : Stack) (verify : Nat → (digest com bits : List (Lc R)) → M R (Left R β))
    (fold : Lc R → List (Lc R) → List (Claim R) → M R α) : M R (List (InnerRows R β) × α) := do
  eqK O (var O (stmt 1)) (const O 65535)
  let outs ← each O (List.range D.k) (innerRows O D verify)
  let _ ← each O outs fun l => seq (fun i => eqK O (var O (stmt (9 + i))) (l.root i)) (List.range 7)
  let _ ← each O (List.range (D.k * D.shown)) fun x =>
    eqK O (var O (stmt (D.payload + x)))
      (((outs.map InnerRows.shown).getD (x / D.shown) []).getD (x % D.shown) [])
  demand (outs.zipIdx.all fun x => pointFits S x.1.left.slot x.1.left.row x.2)
  let a ← fold (const O 65535) (foldKey O outs) (foldClaims O S outs)
  flush O
  pure (outs, a)

end Aggregate.Iop.Fidelity.Fast
