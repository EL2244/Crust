import Aggregate.Circuit.Statement.Fidelity.InnerVerifier
import Aggregate.Kernel.Proof.Fast.Outer
import Aggregate.Kernel.Proof.Fast.Paths
open Aggregate.Iop.Fidelity.Kernel

set_option linter.unusedVariables false

namespace Aggregate.Iop.Fidelity.Fast

namespace Top

open Aggregate.Iop.Fidelity.Fast.Transcript Aggregate.Iop.Fidelity.Fast.Paths

export Aggregate.Iop.Fidelity.Top (Weights)

export Aggregate.Iop.Fidelity.Top (PcsClaim)

export Aggregate.Iop.Fidelity.Top (Chal)

export Aggregate.Iop.Fidelity.Top (B2)

export Aggregate.Iop.Fidelity.Top (Wire)

export Aggregate.Iop.Fidelity.Top (C3Claim)

export Aggregate.Iop.Fidelity.Top (GClaims)

export Aggregate.Iop.Fidelity.Top (RowsOut)

export Aggregate.Iop.Fidelity.Top (BitClaim)

export Aggregate.Iop.Fidelity.Top (LinkOut)

export Aggregate.Iop.Fidelity.Top (Link)

export Aggregate.Iop.Fidelity.Top (Binding)

export Aggregate.Iop.Fidelity.Top (Session)

export Aggregate.Iop.Fidelity.Top (TableClaim)

export Aggregate.Iop.Fidelity.Top (MessageClaim)

export Aggregate.Iop.Fidelity.Top (Closed)

export Aggregate.Iop.Fidelity.Top (Parts)

export Aggregate.Iop.Fidelity.Top (Pins)

variable {R : Type} [Add R] [Mul R] [Ck R] (O : Ops R) (salt : Nat → Lc R) (p : Pins)

def scopeT {α : Type} (q : T R α) : T R α := do
  lift (flush O)
  let r ← q
  lift (flush O)
  pure r

export Aggregate.Iop.Fidelity.Top (Both)

def chalF : T R (List (Lc R)) := do
  let a ← squeeze O 7
  let b ← squeeze O 2
  pure (a ++ b)

def drawn : T R (Both R) := do
  let x ← chalF O
  pure [(x, x)]

def readAB (a b : Nat) : T R (Both R) := do
  let x ← seqT (fun _ => readKs O 5) (List.range a)
  boundary O
  let y ← seqT (fun _ => readKs O 5) (List.range b)
  pure (x.zip (y ++ List.replicate (a - b) (List.replicate 5 [])))

def readDraw (a b g : Nat) : T R (Both R) := do
  let m ← readAB O a b
  grind O g
  let x ← drawn O
  pure (m ++ x)

def frontA : T R (Both R) := do
  grind O p.gW
  let w ← drawn O
  let tf ← eachT O (List.range p.n) fun _ => drawn O
  let mq ← readDraw O 256 256 p.gR
  let rs ← eachT O (List.range p.n) fun _ => readDraw O 3 2 p.gSlot
  let v ← readDraw O 18 11 p.gPhi
  pure (w ++ tf.flatten ++ mq ++ rs.flatten ++ v)

export Aggregate.Iop.Fidelity.Top (families)

def query (cap : List (List (Lc R))) (f j : Nat) (w : Lc R) : M R (Opn R) := do
  let path ← climbPath O salt (const O p.innerTag) p.dl p.dn (p.lw0 + p.lw1) p.steps
  let sc := p.capLog - f
  let cb ← selectCap O ((cap.drop (j * 2 ^ sc)).take (2 ^ sc)) path.cur
  let rc := 13 - p.capLog
  let pw := (List.range rc).map (2 ^ ·) ++ (List.range p.lnc).map (fun i => 2 ^ (16 + i)) ++
    (List.range sc).map fun t => 2 ^ (rc + t)
  let cut ← and O w (const O (2 ^ (13 - f) - 1 + (2 ^ p.lnc - 1) * 2 ^ 16))
  let comb ← combK O (path.bits ++ cb) pw
  eqK O cut comb
  pure { tree := 0, bits := path.bits ++ cb ++ bitForms O j f, row := path.row, kids := path.kids }

export Aggregate.Iop.Fidelity.Top (halvesOf)

def queryDraws : T R (List (List (Lc R)) × Both R) := do
  grind O p.gReg
  let ws ← seqT (fun f => seqT (fun _ => chalK O) (List.range (2 ^ f))) (families p)
  let mu ← drawn O
  pure (ws, mu)

def openings (cap : List (List (Lc R))) (ws : List (List (Lc R))) : M R (List (Opn R)) := do
  let r ← seq (fun x => each O x.2.zipIdx fun q => query O salt p cap x.1 q.2 q.1) ((families p).zip ws)
  pure r.flatten

def registry : T R (Both R) := do
  let rs ← eachT O (List.range (6 + p.n)) fun _ => readDraw O 2 2 p.gRound
  let fu ← readAB O 2 2
  pure (rs.flatten ++ fu)

def readOracle (o digests : Nat) : T R (List (Lc R) × PcsClaim R) := do
  let cap ← readDigests O digests
  let pt ← chals O (p.logMsg + 6 + p.kappa - 1)
  let v ← readE O
  pure (cap, ⟨.eq (pt.drop (p.logMsg + 6) ++ [const O o]), .eq ((pt.drop p.logMsg).take 6),
    pt.take p.logMsg, v⟩)

export Aggregate.Iop.Fidelity.Top (sItems)

def front (cap : List (List (Lc R))) :
    T R (Both R × (List (Lc R) × PcsClaim R) × List (Opn R)) := do
  let a ← frontA O p
  let o ← readOracle O p 0 p.cap2
  let q ← queryDraws O p
  let rows ← lift (openings O salt p cap q.1)
  let r ← registry O p
  pure (a ++ q.2 ++ rows.map (fun x => halvesOf p x.row) ++ r, o, rows)

def counted (bitmap : List (Lc R)) : M R (List (Lc R) × Lc R × List (Lc R)) := do
  let sBits ← scope O do
    let b ← seq (fun _ => hintK O) (List.range (p.n + 1))
    allBits O b
    pure b
  let cnt ← combK O sBits ((List.range (p.n + 1)).map (2 ^ ·))
  let bs ← each O bitmap (bits O)
  pure (sBits, cnt, bs.flatten)

def statement (com bitmap : List (Lc R)) (cnt : Lc R) (digest : List (Lc R)) : List (Lc R) :=
  p.pre.map (const O) ++ com ++ bitmap ++ [cnt] ++ digest ++ List.replicate p.pad []

def start (lanes st : List (Lc R)) : T R (Session R × List (Lc R) × List (Lc R)) := do
  let _ ← scopeT O (seqT (absorb O)
    (p.vk.map (const O) ++ lanes ++ [const O (st.length + p.clearWords)] ++ st))
  let cw ← readCalls O (p.clearWords / 16)
  let sw ← readKs O p.saltWords
  let root ← readDigests O p.cap1
  let tau ← chals O p.n
  let pJ ← chals O p.logWords
  let v ← readE O
  pure (⟨root, ⟨tau, pJ, v⟩, lanes⟩, cw, sw)

export Aggregate.Iop.Fidelity.Top (writeAt)

def region (items : List (List (Lc R))) : List (Lc R) :=
  cond (inOrder p.clearEnd (items.zip p.clearAt) 0) (laid [] p.clearEnd (items.zip p.clearAt) 0)
    (Fidelity.Top.region p items)

export Aggregate.Iop.Fidelity.Top (regionFits)

variable {P G : Type} (Z : Parts R P G)

def machine (clear0 clear1 bits sBits : List (Lc R)) : T R (LinkOut R × RowsOut R) := do
  grind O p.gR0
  let ch ← Z.draw
  let b ← scopeT O (Z.r1 ch)
  let lo ← scopeT O (Z.link (b.pt.take 11 ++ b.pt.drop p.lr) b.ll b.nl)
  let out ← scopeT O (Z.rows ch b ⟨(lo.gPt, lo.gValue), (lo.gkPt, lo.gkValue)⟩ clear0 clear1 bits sBits)
  pure (lo, out)

export Aggregate.Iop.Fidelity.Top (onC2)

export Aggregate.Iop.Fidelity.Top (onC3)

def tablePoint (t : TableClaim R) : List (Lc R) :=
  resize (resize (t.col.drop p.logWords ++ t.col.take p.logWords) p.stack.mu ++ t.row.take 4 ++
    t.row.drop 6) (p.stack.mu + p.stack.m) ++ (t.row.drop 4).take 2 ++ [t.lambda] ++
    (bitForms O p.ty0 p.stack.lty).drop 1

export Aggregate.Iop.Fidelity.Top (order)

def wirePoint (k : Nat) (w : Wire R) : List (Lc R) :=
  let o := order p k
  let r := o.2.1.map ((if o.1 then w.col else w.row).getD · [])
  let c := o.2.2.map ((if o.1 then w.row else w.col).getD · [])
  resize (resize c p.stack.mu ++ r.take 4 ++ [[]] ++ r.drop 6) (p.stack.mu + p.stack.m) ++
    (r.drop 4).take 2 ++ bitForms O (p.ty0 + 2 + k) p.stack.lty

export Aggregate.Iop.Fidelity.Top (pointsFit)

def claimsOf (t : TableClaim R) (ws : List (Wire R)) : List (Claim R) :=
  (tablePoint O p t, t.value) :: ws.zipIdx.map fun x => (wirePoint O p x.2 x.1, x.1.value)

export Aggregate.Iop.Fidelity.Top (Leaves)

def steps (lanes com bitmap digest sBits : List (Lc R)) (cnt : Lc R) (bs : List (Lc R)) :
    T R (Leaves R G) := do
  let s ← start O p lanes (statement O p com bitmap cnt digest)
  let f ← scopeT O (front O salt p (digestsOf (2 ^ p.capLog) (com.drop 1)))
  let o3 ← readOracle O p 1 p.cap3
  let items := sItems sBits ++ f.1
  lift (need (regionFits p (items.map (·.1)) && regionFits p (items.map (·.2))))
  let m ← machine O p Z (region p (items.map (·.1))) (region p (items.map (·.2))) bs sBits
  let l ← Z.pushLinks m.1.l s.2.1
  let c ← Z.boolean s.1 l.2 cnt fun _ ps pj => Z.linkEval l.1 (m.1.l.bit ++ m.1.l.word) ps pj
  let g ← scopeT O (Z.opening s.1.root c.main f.2.1.1 o3.1
    ([f.2.1.2, o3.2, onC2 p m.1] ++ m.2.c3.map (onC3 p)))
  boundary O
  pure ⟨c.table, m.2.wires ++ [m.1.omega], c.message, com, s.2.1, s.2.2, s.1.root, f.2.1.1, o3.1, f.2.2, g⟩

def run (lanes digest com bitmap : List (Lc R)) :
    M R (Leaves R G × Lc R × List (Lc R) × Tr R) := do
  need (com.length == 1 + 7 * 2 ^ p.capLog && bitmap.length == 2 ^ p.n / 64)
  need (lanes.length == 27 && digest.isEmpty || lanes.isEmpty && digest.length == 7)
  let c ← counted O p bitmap
  let t ← newConst O salt p.tag
  let r ← steps O salt p Z lanes com bitmap digest c.1 c.2.1 c.2.2 t
  need (pointsFit p r.1.table r.1.wires)
  pure (r.1, c.2.1, c.1, r.2)

def verify (lanes digest com bitmap : List (Lc R)) :
    M R (Left R (Leaves R G × Lc R × List (Lc R) × Tr R)) := do
  let r ← run O salt p Z lanes digest com bitmap
  let m := r.1.message.getD ⟨[], [], []⟩
  pure ⟨claimsOf O p r.1.table r.1.wires, m.slot, m.row, m.value, r⟩

end Top

end Aggregate.Iop.Fidelity.Fast
