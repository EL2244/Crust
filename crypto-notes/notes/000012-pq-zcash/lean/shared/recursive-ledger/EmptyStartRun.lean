import LedgerRules.SpanLaneNet
import LedgerRules.WideSigner
import LedgerRules.CoreGame
/-! A chain from genesis and the empty lane at the standard dials: coinbase, wait, deposit, shielded payment, withdrawal.
    Stamps are taken as passed; the ledger and lane rules, SHA-256, BLAKE3 and SLH-DSA are run. Each form comes with a witness of the value relation.
    The replay builds a term of AccN. Argument: rows of the wallet's history table (16; the standard table has 16384). -/
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane CompiledCircuits CompiledCircuits.Cfg
namespace EmptyStart
def c : Cfg := stdFourW
def I : Inst := c.instQ rfl c.chid QuadByteHash.p12
def N : Prim := primL 1 8192
def issue : Nat := 50000
def q (n : Prim) : Cf W4 Bytes := cfBr n issue [addr N 1 1 1 2000] fun _ => 1
def L : LaneB W4 := laneNet N I.o (q N)
/-- the wallet's history table, of k rows; the node reads no row -/
abbrev Hw (k : Nat := 0) : Hist := hQuad c.P false true c.dQuad c.m k
abbrev Raw := ((W4 × W4) × W4) × Bytes × Bytes
structure Tip where
  s : St W4 (c.Hs.S W4) × L.S
  ar : Arch W4 (Win W4 × Ch W4)
  raw : List Raw
def Tip.lane (t : Tip) : Lane.St Nat := t.s.2.1
/-- A miner under the primitives n makes the block; the node under N judges it. -/
def Tip.next (t : Tip) (n : Prim) (ks : List (Pack W4)) (xs : List (Option (Sec Bytes))) (pay : Nat → Lane.Out Nat) : Except String Tip := do
  let some (lb, ms) := mine n I.o (q n) (t.lane, t.s.2.2) t.s.1.n ((Blk.heads I.o c.P ks).zip xs) [] pay | throw "no block"
  let l := ks.map (·, [1]); let cm := ms.map (mintCm I.o)
  let x : Raw := ((header c.P I.o ((apply I.o c.P c.Hs t.s.1 ks cm).toOption.getD t.s.1) l ms, L.word lb), lb, printBlk c.P l ms)
  match nodeTop I.o c.P c.Hs {} L (fun _ => true) t.s x.1 x.2.1 x.2.2 with
  | .ok r => pure ⟨r.1, t.ar.push I.o c.P Hw ks cm, x :: t.raw⟩
  | .error e => throw s!"refused {repr e}"
def verdict : Except String Tip → String | .ok _ => "taken" | .error e => e
def need (s : String) : Option α → IO α | some a => pure a | none => throw (IO.userError s)
end EmptyStart
open EmptyStart in
def main (args : List String) : IO Unit := do
  let rows := (args.head?.bind (·.toNat?)).getD 16
  let o := I.o; let P := c.P; let w (i : Nat) := o.H 97 [o.num i]
  let a := pkOf N 5 0; let kA := pak o box (w 0) 0; let kB := pak o box (w 1) 0
  let idle (k : Nat) (t : Tip) : IO Tip := (List.range k).foldlM (fun t _ => IO.ofExcept (t.next N [] [] (addr N 2 2 t.raw.length))) t
  let form (t : Tip) (k : PK W4) (r : Req (Note W4) W4) (z d : W4) : IO (Pack W4 × List (Note W4)) := do
    let n := t.raw.length - 8
    let p ← need "no plan" (build o P box (·.a) (fun _ => true) (fun _ => k) (P.x n) r z [] d)
    let (y, _) ← need "no witness" (prove o P (Hw rows) t.ar (fun _ => k.nk) p [] r.cap n)
    pure (y, p.outs)
  let report (s : String) (t : Tip) := let u := t.lane; let v := (u.U.map (·.v)).sum
    IO.println s!"{s}: blocks {t.raw.length}, pool {u.B}, lane {v}, issued {issue * t.raw.length}, pool + lane = issued {u.B + v == issue * t.raw.length}"
  let t0 : Tip := ⟨(genesis o P c.Hs, L.init), Arch.init o P Hw, []⟩
  IO.println s!"dials ok {c.ok}; wait {N.wait}; wallet rows {rows}; lane entries at the start {t0.lane.U.length}"
  let t1 ← IO.ofExcept (t0.next N [] [] (addr N a 7 0))
  let es := t1.lane.U.filter (own N a 7); report "coinbase" t1
  let x := draft N a 7 es [addr N a 7 1 10000] 0
  let deposit (t : Tip) := do
    let (y, ns) ← form t kA ⟨[], [(kA.pk o P, 37000, w 2)], -38000, 1000, kA.pk o P, [], ⟨(x.head (q N)).2, 0⟩⟩ (w 3) (x.head (q N)).1
    let h ← need "no head" (Blk.heads o P [y]).head?
    pure (y, ns, (signSec N (q N) 5 0 7 t.lane.ht x h.txid h.vbal []).2)
  let t2 ← idle (N.wait - 2) t1
  let (y, _, sx) ← deposit t2
  IO.println s!"deposit one block before the wait ends: {verdict (t2.next { N with wait := 0 } [y] [sx] (addr N 2 2 0))}"
  let t3 ← idle 1 t2
  let (y, ns, sx) ← deposit t3
  IO.println s!"deposit unsigned: {verdict (t3.next { N with verify := fun _ _ _ _ => true } [y] [x] (addr N 2 2 0))}"
  let t4 ← IO.ofExcept (t3.next N [y] [sx] (addr N 2 2 0)); report "deposit after the wait" t4
  let n1 ← need "no note" (ns.find? (·.v == 37000))
  let t5 ← idle 8 t4
  let (y, ns) ← form t5 kA ⟨[((0, 0), n1)], [(kB.pk o P, 36000, w 4)], 0, 1000, kA.pk o P, [], {}⟩ (w 5) .z
  let t6 ← IO.ofExcept (t5.next N [y] [none] (addr N 2 2 0)); report "shielded payment" t6
  IO.println s!"the same payment again: {verdict (t6.next N [y] [none] (addr N 2 2 0))}"
  let (y', _) ← form t5 kA ⟨[((0, 0), n1)], [(kA.pk o P, 36000, w 6)], 0, 1000, kA.pk o P, [], {}⟩ (w 7) .z
  IO.println s!"the same note to another payee: {verdict (t6.next N [y'] [none] (addr N 2 2 0))}"
  let n2 ← need "no note" (ns.find? (·.v == 36000))
  let t7 ← idle 8 t6
  IO.println s!"payee credits the note {accept o P Hw t7.ar kB n2}, payer's input still live {accept o P Hw t7.ar kA n1}"
  let e := draft N a 7 [] [addr N a 7 2 35000] (t7.lane.ht + 40)
  let (y, _) ← form t7 kB ⟨[((0, 0), n2)], [], 35000, 1000, kB.pk o P, [], {}⟩ (w 8) (e.head (q N)).1
  IO.println s!"withdrawal redirected: {verdict (t7.next N [y] [draft N a 7 [] [addr N 2 2 2 35000] (t7.lane.ht + 40)] (addr N 2 2 0))}"
  let t8 ← IO.ofExcept (t7.next N [y] [e] (addr N 2 2 0)); report "withdrawal" t8
  IO.println s!"own lane coins {(coins N a 7 t8.lane).map (·.v)}"
  IO.println s!"replay from bytes (blocks, stamps asked): {(replayN I P c.Hs {} L t8.raw).map fun r => (r.1.1.length, r.1.2.2.2.length)}"
