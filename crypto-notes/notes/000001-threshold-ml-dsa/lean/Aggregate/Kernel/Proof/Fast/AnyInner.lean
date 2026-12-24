import Aggregate.Kernel.Proof.Fast.InnerVerifier
import Aggregate.Unregistered.Statement.Fidelity.InnerDefs
import Aggregate.Unregistered.Statement.Fidelity.OuterDefs
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast.Top.Any

export Aggregate.Iop.Fidelity.Top.Any (GClaims LinkOut Closed Parts order pointsFit Leaves)

open Aggregate.Iop.Fidelity.Fast.Transcript Aggregate.Iop.Fidelity.Fast.Paths

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R) (salt ts : Nat → Lc R) (p : Pins)

def frontA : T R (Both R) := do
  grind O p.gW
  let w ← drawn O
  let tf ← eachT O (List.range p.n) fun _ => drawn O
  let mq ← readDraw O 256 256 p.gR
  let rs ← eachT O (List.range p.n) fun _ => readDraw O 3 2 p.gSlot
  let v ← readDraw O 11 11 p.gPhi
  pure (w ++ tf.flatten ++ mq ++ rs.flatten ++ v)

def front (cap : List (List (Lc R))) :
    T R (Both R × (List (Lc R) × PcsClaim R) × List (Opn R)) := do
  let a ← frontA O p
  let o ← readOracle O p 0 p.cap2
  let q ← queryDraws O p
  let rows ← lift (openings O salt p cap q.1)
  let r ← registry O p
  pure (a ++ q.2 ++ rows.map (fun x => halvesOf p x.row) ++ r, o, rows)

def counted (cnt : Lc R) : M R (List (Lc R)) := scope O do
  let b ← seq (fun _ => hintK O) (List.range (p.n + 1))
  allBits O b
  let t ← combK O b ((List.range (p.n + 1)).map (2 ^ ·))
  eqK O t cnt
  pure b

variable {P G : Type} (Z : Parts R P G)

def machine (clear0 clear1 : List (Lc R)) : T R (LinkOut R × RowsOut R) := do
  grind O p.gR0
  let ch ← Z.draw
  let b ← scopeT O (Z.r1 ch)
  let lo ← scopeT O (Z.link (b.pt.take 12 ++ b.pt.drop p.lr) b.ll b.nl)
  let out ← scopeT O (Z.rows ch b ⟨⟨(lo.gPt, lo.gValue), (lo.gkPt, lo.gkValue)⟩, (lo.gaPt, lo.gaValue)⟩ clear0 clear1)
  pure (lo, out)

def tablePoint (t : TableClaim R) : List (Lc R) :=
  resize (resize (t.col.drop 14 ++ t.col.take 14) p.stack.mu ++ t.row.take 4 ++
    t.row.drop 6) (p.stack.mu + p.stack.m) ++ (t.row.drop 4).take 2 ++ [t.lambda] ++
    (bitForms O p.ty0 p.stack.lty).drop 1

def wirePoint (k : Nat) (w : Wire R) : List (Lc R) :=
  let o := order p k
  let r := o.2.1.map ((if o.1 then w.col else w.row).getD · [])
  let c := o.2.2.map ((if o.1 then w.row else w.col).getD · [])
  resize (resize c p.stack.mu ++ r.take 4 ++ [[]] ++ r.drop 6) (p.stack.mu + p.stack.m) ++
    (r.drop 4).take 2 ++ bitForms O (p.ty0 + 2 + k) p.stack.lty

def claimsOf (s b : TableClaim R) (ws : List (Wire R)) : List (Claim R) :=
  (tablePoint O p s, s.value) :: (tablePoint O p b, b.value) ::
    ws.zipIdx.map fun x => (wirePoint O p x.2 x.1, x.1.value)

def steps (com digest sBits : List (Lc R)) (cnt : Lc R) : T R (Leaves R G) := do
  let s ← start O p [] (statement O p com [] cnt digest)
  let f ← scopeT O (front O ts p (digestsOf (2 ^ p.capLog) (com.drop 1)))
  let o3 ← readOracle O p 1 p.cap3
  let items := sItems sBits ++ f.1
  lift (need (regionFits p (items.map (·.1)) && regionFits p (items.map (·.2))))
  let m ← machine O p Z (region p (items.map (·.1))) (region p (items.map (·.2)))
  let l ← Z.pushLinks m.1.l m.1.a s.2.1
  let c ← Z.boolean s.1 l.2.1 cnt (Z.linkEval l.1)
  let g ← scopeT O (Z.opening s.1.root c.main f.2.1.1 o3.1
    ([f.2.1.2, o3.2, onC2 p m.1.toLinkOut] ++ m.2.c3.map (onC3 p)))
  boundary O
  pure ⟨c.sig, c.block, m.2.wires ++ [m.1.omega], l.2.2, com, s.2.1, s.2.2, s.1.root, f.2.1.1, o3.1, f.2.2, g⟩

def run (digest com : List (Lc R)) (cnt : Lc R) : M R (Leaves R G × List (Lc R) × Tr R) := do
  need (digest.length == 7 && com.length == 1 + 7 * 2 ^ p.capLog)
  let b ← counted O p cnt
  let t ← newConst O salt p.tag
  let r ← steps O ts p Z com digest b cnt t
  need (pointsFit p r.1.sig r.1.block r.1.wires)
  pure (r.1, b, r.2)

def verify (digest com : List (Lc R)) (cnt : Lc R) : M R (Left R (Leaves R G × List (Lc R) × Tr R)) := do
  let r ← run O salt ts p Z digest com cnt
  pure ⟨claimsOf O p r.1.sig r.1.block r.1.wires, r.1.pub.slot, r.1.pub.row, r.1.pub.value, r⟩

end Aggregate.Iop.Fidelity.Fast.Top.Any

namespace Aggregate.Iop.Fidelity.Fast.Any

export Aggregate.Iop.Fidelity.Any (tableSalt InnerRows foldClaims)

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R)

variable {α β : Type}

def innerRows (ts : List Nat) (D : Dims) (verify : Nat → (own digest com : List (Lc R)) → Lc R → M R (Left R β))
    (j : Nat) : M R (InnerRows R β) := do
  let h ← hashIn O (tableSalt O ts) 0x1d (D.pre.map (fun x => some (const O x)) ++ List.replicate D.coms none)
  let own ← seq (fun _ => hintK O) (List.range 7)
  let s ← hintK O
  let dg ← seq (fun _ => hintK O) (List.range 7)
  let o ← verify j own dg (h.1.drop D.pre.length) s
  pure ⟨h.1, s, dg, own, h.2, o⟩

def foldKey : List (Lc R) := (List.range 7).map fun i => var O (stmt (2 + i))

def outerRows (ts : List Nat) (D : Dims) (verify : Nat → (own digest com : List (Lc R)) → Lc R → M R (Left R β))
    (fold : Lc R → List (Lc R) → List (Claim R) → M R α) : M R (List (InnerRows R β) × α) := do
  eqK O (var O (stmt 1)) (const O 65535)
  let outs ← each O (List.range D.k) (innerRows O ts D verify)
  let _ ← each O outs fun l => seq (fun i => eqK O (var O (stmt (9 + i))) (l.root i)) (List.range 7)
  let _ ← each O (List.range (D.k * 15)) fun x =>
    eqK O (var O (stmt (D.payload + 23 * (x / 15) + x % 15))) (((outs.map Fidelity.Any.InnerRows.shown).getD (x / 15) []).getD (x % 15) [])
  let _ ← each O (List.range (2 * D.k)) fun x =>
    assertZero (add O (Transcript.joined O ((List.range 4).map fun i =>
      var O (stmt (D.payload + 23 * (x / 2) + 15 + 4 * (x % 2) + i)))) (((outs.map Fidelity.Any.InnerRows.claimed).getD (x / 2) []).getD (x % 2) []))
  let a ← fold (const O 65535) (foldKey O) (foldClaims outs)
  flush O
  pure (outs, a)

end Aggregate.Iop.Fidelity.Fast.Any
