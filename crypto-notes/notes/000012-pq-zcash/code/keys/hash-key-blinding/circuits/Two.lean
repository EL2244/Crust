import Driver
import LinkCircuit
import Side
import Advice.Batch
import Advice.Top
import GradedParts
import TowerBytes.ResidentSealCheck
import WordProgramProof.TowerProfile
import WordProgramProof.FormTest
/-! The link on (v_0, v_r) with a binding key. two link, terms, label : as in Three.lean.
two seal R IMAGE ADVICE [PART ..] : imageS, on two levels.  two tower R IMAGE ADVICE [PART ..] : imageW, on three.
two direct R IMAGE ADVICE : okPF, for the variant with no link.  two start : the constant at which its chain starts.
Build with --unit keys/hash-key-blinding/two-level. -/
open TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.SliceQuantum TowerProofs.SlotPrograms CompiledCircuits Advice LinkCircuit Driver
open TowerProofs.ByteImages.FTwoLanes.OneAttackerJoin

def ledger (r : String) : CompiledCircuits.Cfg := { CompiledCircuits.Cfg.stdFourW with r := r.toNat! }

unsafe def test (sealed : Bool) (c : CompiledCircuits.Cfg) (m : ByteArray) (dir : System.FilePath) (want : List String) : IO UInt32 := do
  let I := opn m; let pin := I.fd; let b := file m "row"; let lab := labD c.nt c.chid 0
  IO.println s!"bytes {m.size}, digest {hex pin.l}"
  let k := later fun _ => do pure (Side.link I.S.P (← readAdv dir "L.prog") (← readAdv dir "R.prog") c.r lab)
  let lanes := later fun _ => do
    pure (Leaf.lane (if sealed then (I.kx 0).P else I.V.P) (if sealed then I.shpX 0 else shpLane m 0) (sec m 7) (← readAdv dir "V.leaf"),
      Leaf.lane k.get.PL ((I.shpX 1).set 12 4) (sec m 18) (← readAdv dir "L.leaf"), Side.row k.get.PR (← readAdv dir "R.leaf"))
  let lane := fun j => if j = 0 then lanes.get.1 else if j = 1 then lanes.get.2.1 else lanes.get.2.2
  let f := fun j => (lane j).1; let aL := fun j => (lane j).2; let kv := Thunk.mk fun _ => (f 2).kv
  let tp := later fun _ => do let x ← Batch.advice I dir; let t ← Top.advice I dir x; pure (join I x t, t)
  let GC := Thunk.mk fun _ => Side.tags ((t1 I tp.get.1 (pinF I f)).vk 0).ref
  let d := later fun _ => do
    let v := (if sealed then GradedParts.circuitWide c else WalletParts.circuitV c).advice (← readAdv dir "V"); let l := (circuit c (c.LQ c.P)).advice (← readAdv dir "L")
    let (p, L) := v.headD noProg; let (p', L') := l.headD noProg; let gh := v.getD 1 noProg; let μ := ChildMap.map c gh
    pure (⟨p, p', L, L', gh, ChildMap.arithmetic c gh μ, μ, advOf (if sealed then v ++ [(anP, anL)] else v), advOf (l ++ [(anP, anL)]), (wpW b).getD 7 0⟩ : CompiledCircuits.Cfg.AdE)
  let R := Thunk.mk fun _ => rwOf (shOf b) (prOf b) (cidR b)
  let V := fun (_ : Unit) => if sealed then (I.lfX f 0).norm else (I.lf (pinF I f) 0).norm
  let both := [part "okP" fun _ => okP b c.nt c.chid 0, part "setR" fun _ => setR b I (if sealed then I.cdSeal 0 else cdP I 0),
    part "checkBind" fun _ => c.checkBind (sec m 17) (sec m 18) d.get.p' d.get.L' d.get.x',
    part "exact" fun _ => exact I.S.P ((k.get.PL, k.get.em 0) :: (shaP lab, k.get.em (c.r + 1)) :: (List.range' 1 c.r).map fun n => (k.get.PR, k.get.em n)) 0] ++
    named sideNames fun _ => partsS (V ()) (lfBind I f) k.get R.get c.r lab kv.get (aL 1) (aL 2) ++ noIdle k.get.PR (aL 2) (lfL (lfBind I f) k.get.PL) (aL 1) 4 R.get kv.get
  let _ : LedgerRules.Safe.DialE := LedgerRules.Safe.free
  run (both ++ if sealed then
    [part "checkCWide" fun _ => c.checkCWide (sec m 6) (sec m 7) d.get.p d.get.L d.get.gh d.get.x d.get.μ d.get.g,
     part "hdSeal" fun _ => I.hdSeal, part "disjSeal" fun _ => I.disjSeal, part "okV" fun _ => okV I f I.crt (aL 0) pin,
     part "imageS" fun _ => c.imageS m d.get f I.crt aL k.get kv.get pin]
  else
    [part "headE" fun _ => c.headE m, part "checkC" fun _ => c.checkC (sec m 6) (sec m 7) d.get.p d.get.L d.get.gh d.get.x d.get.μ d.get.g,
     part "tie" fun _ => tie m, part "hdLanes" fun _ => hdLanes m I.R I.K I.V I.S I.fdBatch I.f0] ++
    named ["okW", "okR", "setB", "disj"] (fun _ => ThreeLevelTower.partsE c.r lab I tp.get.1 f aL tp.get.2.row GC.get k.get kv.get R.get pin) ++
    [part "imageW" fun _ => c.imageW m d.get tp.get.1 f aL tp.get.2.row GC.get k.get kv.get pin]) want

unsafe def direct (c : CompiledCircuits.Cfg) (m : ByteArray) (dir : System.FilePath) (want : List String) : IO UInt32 := do
  let I := opn m; let pin := I.fd; let b := fun n => file m s!"row{n}"; let r := c.r
  IO.println s!"bytes {m.size}, digest {hex pin.l}"
  let files ← (List.range r).toArray.mapM fun n => readAdv dir s!"R{n}.prog"
  let P := files.map fun x => ((KeccakPrograms.ByteWires.parse x).P, KeccakPrograms.ByteWires.le x 4 4); let PR := fun n => (P.getD n (shaQ r, 0)).1
  let e := Side.places I.S.P (P.toList ++ [(shaQ r, 0)]); let em := (e.getD · ⟨0, 0, 0, 0, id, id⟩)
  let k : Lp := ⟨PR, em, fun i => let n := i / 4; 2 * (i % 4) + if n = r then 50 * (em r).c0 + 16 else if n < r then 50 * (em (n - 1)).c0 + 24 else 50 * (em 0).c0 + 32⟩
  let V := Leaf.lane (I.kx 0).P (I.shpX 0) (sec m 7) (← readAdv dir "V.leaf")
  let rows ← (List.range r).toArray.mapM fun n => do pure (Side.row (PR n) (← readAdv dir s!"R{n}.leaf"))
  let lane := fun j => if j = 0 then V else rows.getD (j - 1) V
  let f := fun j => (lane j).1; let aL := fun j => (lane j).2; let kv := fun n => (f (n + 1)).kv
  let l := fun (_ : Unit) => partsF I f I.crt aL k kv b r c.nt c.chid pin (ckL c.nt c.chid)
  run ([part "hdQ" fun _ => hdQ I, part "disjSeal" fun _ => I.disjSeal] ++ named ["okV", "setQ", "okQ", "wires", "formats"] l ++
    [part "rows" fun _ => ((l ()).drop 5).all (· ()), part "okPF" fun _ => okPF I f I.crt aL k kv b r c.nt c.chid pin]) want

unsafe def main : List String → IO UInt32
  | ["link", r, name] => do let c := ledger r; (circuit c (c.LQ c.P)).write name; pure 0
  | ["terms", row, o] => do IO.FS.writeBinFile o (RowTerms.dump (← IO.FS.readBinFile row)); pure 0
  | ["label"] => do let c := ledger "2"; IO.println (hex (labD c.nt c.chid 0)); pure 0
  | ["start"] => do let c := ledger "2"; IO.println (hex (LedgerRules.ChainCircuits.encW (LedgerRules.ChainCircuits.tagCv c.nt c.chid 44)).l); pure 0
  | "direct" :: r :: image :: dir :: want => do direct (ledger r) (← IO.FS.readBinFile image) dir want
  | test' :: r :: image :: dir :: want => do test (test' = "seal") (ledger r) (← IO.FS.readBinFile image) dir want
  | _ => pure 2
