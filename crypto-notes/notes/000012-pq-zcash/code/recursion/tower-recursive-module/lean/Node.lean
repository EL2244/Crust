import Module
/-! node five|eight DIR OUT: Lean's validator on the files that the program chain wrote into OUT. It replays the chain, and tests each stamp of the last block with `sealOk`.
    On the state before that block, it runs `nodeR` on proofs and altered proofs, in mempool and in block form. -/
open Module LedgerRules LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.BackendDecider CompiledCircuits CompiledCircuits.Cfg
/-- a string with its length in front, at byte p; and the place after it -/
def record (b : ByteArray) (p : Nat) : ByteArray × Nat := let n := wd (b.extract p (p + 8)) 0; (b.extract (p + 8) (p + 8 + n), p + 8 + n)
/-- `nodeR` in mempool form, with this registry's id for the proof of one bundle -/
def poolR (o : Ops W4) (P : Par) (g : Rgy) (ev : Bytes) (vf : Nat → Nat → Leaf.Dg → Bytes → Bool) (p : Pack W4) : Bool :=
  let a := anc o p; let ws := opens o P p; let i := if ws.length = 1 then 6 else 7
  let m := (((List.range g.n).map (hdr o g false a ws ev)).set 0 (.ofNat 64 i)).toArray
  p.all (·.2.2 == a) && form o g false a ws ev && vf i (g.rk + 1) (FrameRows.kh fB 0 g.n (m.getD · 0) g.ka) ev
def main (x : List String) : IO UInt32 := do
  let R := regOf x[0]!; let file := fun (s : String) => IO.FS.readBinFile s!"{x[2]!}/{s}"
  let k ← IO.FS.readBinFile s!"{x[1]!}/k"; let b ← readCircuits R x[1]!; let key ← readKey x[1]!
  let P := cfg.P; let o := opsQuadK cfg.nt cfg.chid cfg.chid QuadByteHash.p12
  let some g := rgy (ws4 key) (reg R b) | throw (IO.userError "no registry record")
  IO.println s!"key {regKey k (reg R b) == ws4 key}; header words {g.n}, bytes {g.pool} and {g.blk}, seal {g.top}"
  let vf := Vf k (ws4 key) (par (fun s => (s, s.mats)) (reg R b))
  let mut store := []; let blobs ← file "store"; let mut p := 0
  while p < blobs.size do
    let (y, q) := record blobs p; store := ((bytes (hsh y)).toList, y.toList) :: store; p := q
  let ch ← file "chain"; let mut st := (genesis o P cfg.Hs, (lane0 P : Lane W4).init); let mut before := st; let mut last := []; let mut n := 0; p := 0
  while p < ch.size do
    let hd := words (ch.extract p (p + 64)); let (y, q) := record ch (p + 64)
    match checkBlock P o cfg.Hs {} (lane0 P) (fun _ _ => true) st (of4 hd, of4 (hd.extract 4 8)) y.toList with
    | .ok r => before := st; st := r.1; last := r.2.1.zip (evs P y.toList); n := n + 1
    | .error e => throw (IO.userError s!"block {n}: {repr e}")
    p := q
  let sealed := last.map fun y => sealOk o P g vf (fun e => (store.lookup e).getD []) y.1 y.2
  IO.println s!"blocks taken: {n}; stamps of the last block that pass sealOk: {sealed.count true} of {sealed.length}"
  let ts ← file "tests"; let mut jobs := #[]; p := 0
  while p < ts.size do
    let (y, q) := record ts (p + 2); let (e, q) := record ts q; let blk := ts[p]! == 1; let good := ts[p + 1]! == 1; let ancs := before.1.ancs
    jobs := jobs.push (good, Task.spawn fun _ => ((blkC P).parse y.toList).any fun (ws, _) => ws.all fun w => (res ancs w.txs w.off).any fun (pack : Pack W4) => if blk then nodeR o P g true e.toList vf pack else poolR o P g e.toList vf pack)
    p := q
  let r := jobs.map fun j => (j.1, j.2.get)
  IO.println s!"nodeR accepts {r.count (true, true)} of {r.countP (·.1)} proofs, and refuses {r.count (false, false)} of {r.countP (!·.1)} altered ones"
  pure (if sealed.all id && r.all (fun y => y.1 == y.2) then 0 else 1)
