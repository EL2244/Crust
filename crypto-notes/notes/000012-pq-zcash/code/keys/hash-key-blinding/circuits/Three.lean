import Driver
import LinkCircuit
import Side
import Advice.Batch
import Advice.Top
import Advice.ChildMap
import TowerChecks.PlainFromModel
import WordProgramProof.ImageTest
/-! three link R FILE : writes the operations of the link for R key proofs.  three terms ROW FILE : writes the terms of the key proof's verifier.
three signatures R FILE : the operations of the baseline's circuit for R signatures.  three label : the prefix of the SHA3 call.  three test R IMAGE ADVICE [PART ..] : runs the named parts of imageE, or all of them and then the whole test.
Build with --unit keys/hash-key-blinding. -/
open TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.SliceQuantum TowerProofs.SlotPrograms CompiledCircuits Advice LinkCircuit Driver
open TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin

def ledger (r : String) : CompiledCircuits.Cfg := { Kit.c4 with r := r.toNat! }

unsafe def test (c : CompiledCircuits.Cfg) (m : ByteArray) (dir : System.FilePath) (want : List String) : IO UInt32 := do
  let I := opn m; let pin := I.fd; let b := file m "row"; let lab := label c.nt c.chid
  IO.println s!"bytes {m.size}, digest {hex pin.l}"
  let k := later fun _ => do pure (Side.link I.S.P (← readAdv dir "L.prog") (← readAdv dir "R.prog") c.r lab)
  let lanes := later fun _ => do
    pure (Leaf.lane I.V.P (shpLane m 0) (sec m 7) (← readAdv dir "V.leaf"), Leaf.lane k.get.PL (shpLane m 1) (sec m 18) (← readAdv dir "L.leaf"), Side.row k.get.PR (← readAdv dir "R.leaf"))
  let lane := fun j => if j = 0 then lanes.get.1 else if j = 1 then lanes.get.2.1 else lanes.get.2.2
  let f := fun j => (lane j).1; let aL := fun j => (lane j).2; let kv := Thunk.mk fun _ => (f 2).kv
  let tp := later fun _ => do let x ← Batch.advice I dir; let t ← Top.advice I dir x; pure (join I x t, t)
  let GC := Thunk.mk fun _ => Side.tags ((t1 I tp.get.1 (pinF I f)).vk 0).ref
  let d := later fun _ => do
    let v := (WalletParts.circuitV c).advice (← readAdv dir "V"); let l := (circuit c (c.LP c.P)).advice (← readAdv dir "L")
    let (p, L) := v.headD noProg; let (p', L') := l.headD noProg; let gh := v.getD 1 noProg; let μ := ChildMap.map c gh
    pure (⟨p, p', L, L', gh, ChildMap.arithmetic c gh μ, μ, advOf v, advOf l, (wpW b).getD 7 0⟩ : CompiledCircuits.Cfg.AdE)
  let R := Thunk.mk fun _ => rwOf (shOf b) (prOf b) (cidR b)
  let l := fun j => (I.lf (pinF I f) j).norm
  run ([part "okP" fun _ => okP b c.nt c.chid, part "setR" fun _ => setR b I, part "headE" fun _ => c.headE m,
    part "checkE" fun _ => c.checkE (sec m 17) (sec m 18) d.get.p' d.get.L' d.get.x', part "checkC" fun _ => c.checkC (sec m 6) (sec m 7) d.get.p d.get.L d.get.gh d.get.x d.get.μ d.get.g,
    part "exact" fun _ => exact I.S.P ((k.get.PL, k.get.em 0) :: (shaP lab, k.get.em (c.r + 1)) :: (List.range' 1 c.r).map fun n => (k.get.PR, k.get.em n)) 0] ++
    named sideNames (fun _ => partsS (l 0) (l 1) k.get R.get c.r lab kv.get (aL 1) (aL 2) ++ noIdle k.get.PR (aL 2) (lfL (l 1) k.get.PL) (aL 1) 0 R.get kv.get) ++
    [part "tie" fun _ => tie m, part "hdLanes" fun _ => hdLanes m I.R I.K I.V I.S I.fdBatch I.f0] ++
    named ["okW", "okR", "setB", "disj"] (fun _ => partsE I tp.get.1 f aL tp.get.2.row GC.get k.get kv.get R.get c.r lab pin) ++
    [part "imageE" fun _ => c.imageE m d.get tp.get.1 f aL tp.get.2.row GC.get k.get kv.get pin]) want

unsafe def main : List String → IO UInt32
  | ["link", r, name] => do let c := ledger r; (circuit c (c.LP c.P)).write name; pure 0
  | ["signatures", r, name] => do (WalletParts.circuitS (ledger r)).write name; pure 0
  | ["terms", row, o] => do IO.FS.writeBinFile o (RowTerms.dump (← IO.FS.readBinFile row)); pure 0
  | ["label"] => do IO.println (hex (label Kit.c4.nt Kit.c4.chid)); pure 0
  | "test" :: r :: image :: dir :: want => do test (ledger r) (← IO.FS.readBinFile image) dir want
  | _ => pure 2
