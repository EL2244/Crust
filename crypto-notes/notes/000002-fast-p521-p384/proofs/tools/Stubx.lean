import NistP.Small.Check.Stub
import NistP.Small.Check.X86
import Isa.Text
open Isa NistP.Small NistP.Small.Stub
/-- stubx write FIELD DUMP OUT.S: writes the stubs and OUT.S.jobs for strictx.  stubx check FIELD DUMP MACHINE.S STUBS.S I..: the check of SysV.  Not trusted. -/
def main (args : List String) : IO UInt32 := do
  let mode :: field :: dump :: rest := args | return 2
  let D := Dump.parse (← IO.FS.readFile dump)
  if mode == "write" then
    IO.FS.writeFile rest.head! (file field D)
    IO.FS.writeFile (rest.head! ++ ".jobs") (String.join ((List.range 112).map fun i =>
      s!"{name field i} {stack (case D i)} 1 1 - 64 " ++ " ".intercalate ((Stub.args (case D i)).map fun a => s!"{if a.out then "out" else "in"}:{a.size}") ++ "\n"))
    return 0
  let p := (← Isa.Core.readFiles (rest.take 2) false).prog
  let F := X86.field field      -- the units of the runs, unjudged
  let rs := (X86.askFound p F).map X86.askReady
  let us := X86.findUnits p F rs (((rest.drop 2).map String.toNat!).map fun i => [case D i])
  let d := ((Done.start (F.fns 0 0 []) rs).units (fun _ _ f => some ([], f)) p us).getD (.start [])
  IO.println s!"{us.length} units, {d.uses.length} pass, aligned {(d.uses.filter (!·.c.aligns.isEmpty)).length}"
  for i in (rest.drop 2).map String.toNat! do
    let t ← IO.monoMsNow
    let s := search p (uses p d) (sig p field i (case D i))
    match s with
    | .error e => IO.println s!"{i}: {(e.replace "\n" "").take 150}"
    | .ok x => IO.println s!"{i}: found, steps {x.1.steps} {x.2.steps}, {(← IO.monoMsNow) - t} ms"
    (← IO.getStdout).flush
    IO.println s!"{i}: {sysOk p d (sig p field i (case D i)) s}, {(← IO.monoMsNow) - t} ms"
    if (← IO.getEnv "ORDERS").isSome then IO.println s!"{i}: orders {orders p (name field i) (sig p field i (case D i))}"
    if (← IO.getEnv "ALL").isSome then
      let g := sig p field i (case D i)
      IO.println s!"{i}: order {[true, false].map (Strict.checkOrder Isa.Core.Instr.isLfence p g 64 100000000)}, strict {Strict.check p g 64 100000000}, {p.forSecrets g.entry}"
    if (← IO.getEnv "WHERE").isSome then
      let g := sig p field i (case D i)
      let C := Strict.Cfg.of p g 64 ((8 + 16 - g.stack % 16) % 16)
      let some (_, ps) := Strict.runFast C 100000000 (C.start g.entry) | continue
      let rows := C.code.map (Strict.loadRow Isa.Core.Instr.isLfence)
      let mut m := 0
      let mut by' : Array (List Nat) := .replicate 300 []
      let mut seen : List Nat := []
      for pc in ps do
        let some r := rows[pc]? | continue
        match Strict.byLoadRow m r with
        | some k =>
          for e in r.sets do by' := by'.set! e.1 (if e.2.1 then [pc] else match e.2.2.find? m.testBit with | some l => (pc :: by'[l]!).take 12 | none => [])
          m := k
        | none =>
          if !seen.contains pc then IO.println s!"marked address or mask at {(Sym.where_ p pc).take 50}: {(r.addr.filter m.testBit).map fun l => (l, by'[l]!.map fun q => ((Sym.where_ p q).take 50).toString)}"
          seen := pc :: seen; m := 0
  return 0
