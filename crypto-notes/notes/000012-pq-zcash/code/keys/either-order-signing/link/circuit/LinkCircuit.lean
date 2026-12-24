import Advice.CircuitText
import LedgerRules.KeyRowRelation
import LedgerRules.LaneSection
/-! link text one|many : prints the operations of the link's hash part for the circuit compiler.
link check one|many CIRCUIT EXPANDED ADVICE SECTION : runs the tests that ord_lane assumes (checkW, laneOk) for one, and their counterparts (sound, placed, section) for many, and tests that the two files have the same rows and no others. -/
open CompiledCircuits LedgerRules.ChainCircuits Advice.CircuitText EitherOrderSigning

/-- the tower design's configuration with four actions a group -/
def cfg : Cfg := { net := 1, C := 4, lgE := 12, L := 512, lag := 512, dI := 25, room := 65536, dH := 32, maxN := 4095, pid := 0, branch := 1, one := 1, D := 0, pend := 0, own := 1, win := 0, age := 0, dv := 3, two := 0, K := 4096, dQuad := 13, m := 8, ts := 1, r := 2, d := 4, sc := 2 }

/-- the key row of the many-message scheme: 104 words of planes -/
def manyRow (cv : Leaf.Dg) : Stm := open KeyRowHash in
  let out := call 0 64 12 iv (call 0 64 4 iv (chunk 0 0 (mapD cs cv) (ws 2 30)) (chunk 1 1 iv (ws 32 32))) (call 0 64 4 iv (chunk 2 1 iv (ws 64 32)) (chunk 3 1 iv (ws 96 12)))
  { KeyRowHash.stm cv with zs := (CompiledCircuits.zip x2 (wd 0) out).l }
def keyRow (many : Bool) : Stm := if many then manyRow (cfg.cv DomainTagNumber.ak) else KeyRowHash.stm (cfg.cv DomainTagNumber.ak)
def relation := ordR cfg.P 2 4

def parts (many : Bool) : List Source :=
  let v := Tr.oin.flat (Tr.oin.vars (OIn.blankL cfg.P 2 4))
  let names := relation.names.map fun n => ((toString (repr n)).splitOn "Ck.").getLast!.replace " " ""
  { p := (toProg (relation.stm cfg.cv) []).1, names, dense := some (6 * max v.ws.length (max v.ns.length v.bs.length)) } ::
    (List.range 2).map fun s => { p := (toProg (keyRow many) []).1, names := .replicate 4 "key-word", words := true, dense := some (if many then 432 else 400), unit := fun i => if i < 8 then none else some (s, i) }

def report (name : String) (r : Bool) : IO Bool := do IO.println s!"{name}: {r}"; pure r

def main (args : List String) : IO UInt32 := do
  match args with
  | ["chain"] => IO.println ((Leaf.D.l (encW cfg.chid)).map (·.toNat)); pure 0
  | ["text", scheme] =>
    let many := scheme = "many"
    IO.FS.withTempFile fun _ file => do
      writeText file.toString (if many then 14 else 12) 28 1 2 (fun u => (u, 0)) (parts many)
      IO.print (← IO.FS.readFile file)
    pure 0
  | ["check", scheme, cf, xf, af, sf] =>
    let many := scheme = "many"
    let c0 ← IO.FS.readBinFile cf; let ex ← IO.FS.readBinFile xf; let sec ← IO.FS.readBinFile sf
    let l := readAdvice (← IO.FS.readBinFile af) ((parts many).map (·.p))
    let (p, L) :: gs := l | throw (.userError "advice")
    let a ← report "loads" (loads c0 (parse ex) 8192)
    let b ← report "complete" (relation.fullL cfg.cv ex 8192 p (gs.map fun g => (keyRow many, g.1)) (advOf l))
    if many then
      let c ← report "sound" (relation.checkL cfg.cv [keyRow true, keyRow true] ex 8192 p L gs)
      let at' := fun n j => wd sec (13 + wd sec 6 + 2 * wd sec 7 + 52 * n + j)
      let d ← report "placed" (gs.zipIdx.all fun (g, n) => (List.range 416).all fun j => g.2.var (16 + j) == vr (256 * at' n (j / 8) + 168 + j % 8))
      let weights := (List.range 7).map (2 ^ ·) ++ [65, -192] ++ ((List.range 14).flatMap fun p => [512 * 2 ^ p, 2]) ++
        ((List.range 17).flatMap fun p => [-64 * 2 ^ p, if p = 0 then 17 else 1]) ++ ((List.range 8).map (2 ^ ·) ++ [32, -287]).flatMap ([·, 0])
      let e ← report "section" ((List.range 9).map (wd sec) == [0x656e616c, 1, 8380417, 1753, 6, 10 + 2 * 65536, 9, 41, 77356995] &&
        (List.range 91).map (fun i => sgn (wd sec (13 + i))) == (weights : List Int))
      pure (if a && b && c && d && e then 0 else 1)
    else
      let xb := (List.range 2).map fun n => (List.range 48).map fun j => wd sec (98 + 48 * n + j)
      let c ← report "checkW" (checkW cfg.P 2 4 cfg.cv ex 8192 p L gs xb)
      let d ← report "laneOk" (laneOk (wd sec) 2 xb)
      pure (if a && b && c && d then 0 else 1)
  | _ => throw (.userError "link text one|many | check one|many CIRCUIT EXPANDED ADVICE SECTION")
