import Aggregate.Circuit.Statement.Fidelity.Trees
import Aggregate.Kernel.Proof.Fast.Gadgets
import Aggregate.Kernel.Proof.Fast.Transcript

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.Tree

open Aggregate.Iop.Fidelity.Fast.Transcript

variable {R : Type} [Add R] [Mul R] [Kernel.Ck R] (O : Ops R)

export Aggregate.Iop.Fidelity.Tree (Pt)

export Aggregate.Iop.Fidelity.Tree (ofList)

export Aggregate.Iop.Fidelity.Tree (toList)

export Aggregate.Iop.Fidelity.Tree (put)

export Aggregate.Iop.Fidelity.Tree (cat)

export Aggregate.Iop.Fidelity.Tree (frm)

def halve (v : List (Lc R)) (x : Lc R) : M R (List (Lc R)) :=
  seq (fun p => mulAdd O x (add O (p.getD 0 []) (p.getD 1 [])) (p.getD 0 [])) (chunks 2 v.length v)

def mle (v r : List (Lc R)) : M R (Lc R) := do
  let w ← turns (halve O) r v
  pure (w.getLastD [])

def next (claim a0 a1 b0 b1 : Lc R) : M R (Lc R) := do
  let o ← hintE O
  assertGroup O [a0, a1] [b0, b1] (add O o claim)
  pure o

def rise (r : Lc R) (m : List (Lc R)) : M R (Lc R) :=
  turns (fun acc x => mulAdd O r acc x) m.dropLast.reverse (m.getLastD [])

def empty : M R Unit := assertMul [] [] []

def join4 (m0 m1 mm x0 x1 x2 s : Lc R) : M R (Lc R) := do
  let o ← hintE O
  assertGroup O [m0, m1, mm] [add O x0 x1, add O x0 x2, s] (add O o x0)
  pure o

def eqRound (diff : Bool) (tau claim : Lc R) : T R (Lc R × Lc R) := do
  let m ← readEs O 2
  let r ← chal O
  let s := add O (m.getD 0 []) (m.getD 1 [])
  let t ← lift (mulAdd O r (m.getD 1 []) (if diff then s else m.getD 0 []))
  lift empty
  let c ← lift (next O claim tau r (if diff then m.getD 0 [] else s) t)
  pure (c, r)

def layerEnd (claim : Lc R) : T R (Lc R × Lc R) := do
  let m ← readEs O 2
  let mu ← chal O
  let t ← lift (mulAdd O [] [] (add O (m.getD 0 []) (m.getD 1 [])))
  lift (assertMul (m.getD 0 []) (m.getD 1 []) claim)
  let c ← lift (next O (add O claim (m.getD 0 [])) (m.getD 0 []) mu (m.getD 1 []) t)
  pure (c, mu)

def eqRoundD (d : Nat) (pad : Bool) (tau claim : Lc R) : T R (Lc R × Lc R) := do
  let m ← readEs O d
  let r ← chal O
  let t ← lift (rise O r m)
  lift (if pad then empty else pure ())
  let c ← lift (next O claim tau r (sum O m) t)
  pure (c, r)

def plainRound (claim : Lc R) : T R (Lc R × Lc R) := do
  let c0 ← readE O
  let c2 ← readE O
  let r ← chal O
  let c ← lift (nextClaim O claim c0 c2 r)
  pure (c, r)

def polyRound (d : Nat) (claim : Lc R) : T R (Lc R × Lc R) := do
  let m ← readEs O d
  let r ← chal O
  let co := m.getD 0 [] :: m.tail.foldl (add O) claim :: m.tail
  let c ← lift (turns (fun acc x => mulAdd O acc r x) co.dropLast.reverse (co.getLastD []))
  pure (c, r)

def quadRows (v m : List (Lc R)) (claim : Lc R) : M R (Lc R) := do
  let a ← mul O (v.getD 0 []) (v.getD 1 [])
  let b ← mul O (v.getD 2 []) (v.getD 3 [])
  let mm ← mul O (m.getD 0 []) (m.getD 1 [])
  assertMul a b claim
  join4 O (m.getD 0 []) (m.getD 1 []) mm (v.getD 0 []) (v.getD 1 []) (v.getD 2 []) (sum O v)

def quadEnd (claim : Lc R) : T R (Lc R × List (Lc R)) := do
  let v ← readEs O 4
  let m ← chals O 2
  let o ← lift (quadRows O v m claim)
  pure (o, m)

def along (round : Lc R → Lc R → T R (Lc R × Lc R)) : List Nat → Lc R × Pt R → T R (Lc R × Pt R)
  | [], st => pure st
  | k :: ks, st => do
    lift (flush O)
    let o ← round (st.2 k) st.1
    along round ks (o.1, put st.2 k o.2)

def closed {α : Type} (p : T R α) : T R α := do
  let a ← p
  lift (flush O)
  pure a

def eqRoundsD (d n : Nat) (st : Lc R × Pt R) : T R (Lc R × Pt R) :=
  closed O (along O (eqRoundD O d false) (List.range n) st)

def plainRounds (n : Nat) (claim : Lc R) : T R (Lc R × Pt R) :=
  closed O (along O (fun _ => plainRound O) (List.range n) (claim, fun _ => []))

export Aggregate.Iop.Fidelity.Tree (layers)

export Aggregate.Iop.Fidelity.Tree (layerCoords)

export Aggregate.Iop.Fidelity.Tree (shiftIn)

def layer (nr np a : Nat) (st : Lc R × Pt R) : T R (Lc R × Pt R) :=
  if a = 1 then do
    let o ← along O (eqRound O false) (layerCoords nr np) st
    lift (flush O)
    let e ← layerEnd O o.1
    pure (e.1, shiftIn nr 1 o.2 fun _ => e.2)
  else do
    let o ← along O (eqRoundD O 4 true) (layerCoords nr np) st
    lift (flush O)
    let e ← quadEnd O o.1
    pure (e.1, shiftIn nr 2 o.2 (ofList e.2))

def layersFrom (nr : Nat) : List Nat → Nat → Lc R × Pt R → T R (Lc R × Pt R)
  | [], _, st => pure st
  | a :: as, np, st => do
    let o ← layer O nr np a st
    layersFrom nr as (np + a) o

def dense (nr np h : Nat) (st : Lc R × Pt R) : T R (Lc R × Pt R) :=
  closed O (layersFrom O nr (layers h) np st)

export Aggregate.Iop.Fidelity.Tree (BotOut)

def botRows (rb : Pt R) (x : List (Lc R)) (mu claim : Lc R) : M R Unit := do
  let f ← seq (fun b => mulAdd O (rb b) (x.getD b []) (compl O (rb b))) (List.range 4)
  let a ← mul O (f.getD 0 []) (f.getD 1 [])
  let b ← mul O (f.getD 2 []) (f.getD 3 [])
  assertMul mu (add O a b) (add O claim a)

def bot (nr w : Nat) (st : Lc R × Pt R) : T R (BotOut R) := do
  let o ← plainRounds O (w + 8) (compl O st.1)
  let r := o.2
  let nib : Pt R := fun k => if k < 3 then r (w + 5 + k) else r 4
  let word : Pt R := fun k => r (5 + k)
  let dv ← readE O
  let mv ← readE O
  lift (assertMul mv dv o.1)
  let k := nr + w + 4
  let g := nr - 3
  let m := nr + w - 5
  let p : Pt R := fun i =>
    if i < g then st.2 (3 + i) else if i < m then word (2 + (i - g))
    else if i < m + 4 then nib (i - m) else if i < m + 6 then word (i - (m + 4))
    else st.2 (i - (m + 6))
  let e0 ← lift (prod O ((List.range 4).map fun b => compl O (r b)))
  let a ← along O (eqRound O true) (List.range k) (add O mv e0, p)
  lift (flush O)
  let e ← layerEnd O a.1
  let c ← closed O (along O (eqRound O true) (List.range k) (e.1, a.2))
  let x ← readEs O 4
  lift (botRows O r x e.2 c.1)
  let nu ← chals O 2
  let value ← lift (mle O x nu)
  let q := c.2
  pure ⟨fun t => if t < 3 then q (m + 6 + t) else q (t - 3),
    fun t => if t < 2 then q (m + 4 + t) else q (g + (t - 2)),
    fun t => if t < 2 then ofList nu t else q (m + (t - 2)),
    value, r, fun t => st.2 (nr + t), fun t => if t < 4 then nib t else word (t - 4), dv⟩

def tree4 (nr np w : Nat) (st : Lc R × Pt R) : T R (BotOut R) := do
  let l ← dense O nr np (w + 4 - np) st
  bot O nr w l

end Aggregate.Iop.Fidelity.Fast.Tree
