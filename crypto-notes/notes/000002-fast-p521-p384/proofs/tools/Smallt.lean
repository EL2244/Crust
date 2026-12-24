import NistP.Small.Check.Invert52
import NistP.Small.Check.X86
import NistP.Small.Check.X86Inv
import NistP.Small.Check.Settle
import Isa.Text
import Isa.Word.Text
open Isa Isa.Sym NistP.Small NistP.Small.X86 NistP.SmallBase.Trace
/-- smallt FILE.S FIELD DUMP FIELD.fn [PROGRAM..]: tries these programs, or all with writers and digests, and names what is refused; INVERT is taken as right.  Not trusted. -/
def main (args : List String) : IO UInt32 := do
  let file :: name :: dump :: table :: only := args | return 2
  let p := (← Isa.Core.readFiles [file] false).prog
  let D := Dump.parse (← IO.FS.readFile dump)
  let D ← match ← IO.getEnv "METHOD" with | some m => D.under <$> .parse <$> IO.FS.readFile m | none => pure D      -- a file of Methods/
  let .ok t := Isa.Word.parseTable (← IO.FS.readFile table) | return 1
  let (F, tb, q, n) := (field name, t.toList.map (·.2), D.constant 0, D.constant 4)
  if (← IO.getEnv "TAPE").isSome then IO.println s!"{(List.range 15).map D.tapeOk} {(List.range 4).map D.writerOk}"; return 0
  let tried := ((← IO.getEnv "PACES").map fun s => (s.splitOn ",").map (·.toNat!)).getD (List.range 16)      -- values of PACE
  let each (l : List Nat) := ((F.each l).map fun x => (x.1.filter tried.contains, x.2)).filter (·.1 != [])
  let bad ← IO.mkRef 0
  let refuse (s : String) := do IO.println s; (← IO.getStdout).flush; bad.modify (· + 1)
  for secret in [true, false] do
    let all := if only.isEmpty then allRuns D (F.tried tried) secret else (tried.flatMap fun v => only.map ((D.paced v).run ·.toNat!)).filter (·.secret == secret)
    let rs := (askFound p F).map askReady ++ (if F.ifma && F.lanes == 4 then (pairWords all ++ (divisions 34 [D]).map fun x => (x.1, x.2, Inv52.second (if D.form.bits = 384 then 21 else 28) x.2)).map (fun x => (Inv52.pairFound p (if D.form.bits = 384 then NistP.params384 else NistP.params521) (fun w => Inv52.pairPassFound p (.of (if D.form.bits = 384 then NistP.params384 else NistP.params521) w)) x).ready) ++ (divisions 33 [D]).map fun x => Inv52.divideReady (Inv52.divideFound p (if D.form.bits = 384 then NistP.params384 else NistP.params521) (Inv52.passFound p false) x) else []) ++
      ((invertWords all).map read).eraseDups.map fun x => (if F.ifma then Inv52.invertFound p (F.lanes == 2) (Inv52.passFound p (F.lanes == 2)) x
      else invertFound p (passesFound p (if D.form.bits = 384 then NistP.params384 else NistP.params521)) x).ready
    let mut known := #[]
    for (r, i) in all.zipIdx do
      match find p F r rs known with
      | .error e => refuse s!"run {i}: {(e.replace "\n" "").take 300}"
      | .ok (n, k) => known := k; if !only.isEmpty then IO.println s!"{n} steps, {k.size} units"; (← IO.getStdout).flush
    let mut d := Done.start (F.fns q n tb) rs
    for (j, us, jd, _) in known do
      let t ← IO.monoMsNow
      match d.unit (F.test q n tb) p (j, us, jd) with
      | some e => d := e; if (← IO.monoMsNow) > t + 20000 then IO.eprintln s!"{(where_ p j.entry).take 50}: {(← IO.monoMsNow) - t} ms"
      | none => refuse s!"unit at {(where_ p j.entry).take 50} fails: {(toString (repr jd)).take 100}"; d := (d.unit (F.test q n tb) p (j, us, .nothing)).getD d
    IO.println s!"{known.size} units"
    for x in each ((if secret then secrets else publics).filter fun i => only.isEmpty || only.contains (toString i)) do
      let r := (D.paced (x.1.headD 0)).run x.2
      let f := fnOf p d (call p F r)
      let lost := r.want.zipIdx.find? fun (w, k) => 0 < k && !secret && (net Atoms.enter Atoms.recall F.le d.means (rawBase + ·) r.given f [w] {}).isNone
      if let some w := lost then refuse s!"program {x.2}: nothing is known of result {w.2}"
      else unless caseOk p F F.le d D x do
        refuse s!"program {x.2} is refused"
        IO.println s!"judged {(D.paced (x.1.headD 0)).judged x.2 F.le d.means f (F.lanes == 0)}, {f.body.length} nodes"
        let A := atomsOf fun look back => net look back F.le d.means (rawBase + ·) r.given f (r.want.take 1)
        if let some s := (NistP.SmallBase.Trace.each (Given.fact A.look A.back) r.given).bind (Net.through A.look A.back F.le d.means (rawBase + ·) · [] f) then
          let mut (k, seen) := (f.nIn, 0)
          for a in f.body do
            if let .app g args _ := a then
              if let some L := (d.means g).find? fun L => L.outs.head?.any fun | .elem _ (j :: _) _ | .data _ (j :: _) _ | .fields j _ => (s.near [.n (k + j)]).isEmpty | _ => false then if seen < 3 then
                seen := seen + 1; IO.println s!"nothing from {(where_ p (known[g - bases.length - rs.length]?.map (·.1.entry)).get!).take 50} {L.name}: {repr (L.ins.map fun | Arg.elem c pos => (c, (s.near (pos.map (args.getD · (.c 0)))).map fun | Fact.elem c .. => c | _ => 999) | a => (0, [if (s.arg F.le (rawBase + ·) (nodesOf args) a).isSome then 1 else 0]))} at {k}, from {repr (L.ins.map fun | .elem _ (j :: _) => args.getD j (.c 0) | _ => .c 0)}"
              if (← IO.getEnv "CALLS").isSome then IO.eprintln s!"{k} {((where_ p ((known[g - bases.length - rs.length]?.map (·.1.entry)).getD 0)).drop 12).take 40} {(d.means g).length} {repr (args.take 2)}"
            k := k + a.width
        let A := atomsAfter (met (Expect.program · (D.consts (F.lanes == 0)) x.2)) fun look back => net look back F.le d.means (rawBase + ·) r.given f r.want
        let look (a : NistP.SmallBase.Trace.Atom) := A.look a <|> match a with | .poly q => dbgTrace s!"not met: {q}" fun _ => none | _ => dbgTrace "not met: a cast" fun _ => none
        let S := { A.sig with mul := fun a b => do Poly.mul look (← a) (← b), get := fun a => do getOf look (← a) }
        if let .ret _ l := Expect.program S (D.consts (F.lanes == 0)) x.2 then IO.println s!"{l.countP (·.isNone)} results are not met"
        match (net A.look A.back F.le d.means (rawBase + ·) r.given f r.want : Option _), Expect.program A.sig (D.consts (F.lanes == 0)) x.2 with
        | some (.ret n' v'), .ret n v => IO.println s!"ordered {A.ordered}; results that differ {((v.zip v').zipIdx.filter fun y => y.1.1 != some y.1.2).map (·.2)}; needs {(n'.filter fun x => !(noNeed x.1 || n.contains (x.1, x.2.map some))).map (·.1)}"
        | none, _ => IO.println "the net fails with the atoms of the expected results"
        | _, _ => pure ()
        if (← IO.getEnv "ATOMS").isSome then for i in [0:A.size] do if let some (.poly q) := A.back i then IO.eprintln s!"{i}: {q}"
    if !only.isEmpty then continue
    if secret then
      for x in each (List.range (D.form.size + 1)) do unless digestOk p F F.le d D x do refuse s!"digest {x} is refused"
      unless wipeOk p F d D 0 do refuse "END 1 is refused"
    else for x in each [0, 1, 3] do unless settledWriterOk p F F.le d D x do
      let l := settledFns p F d (D.paced (x.1.headD 0)) x.2
      let s := writerSteps d D x.2 (plainFns l)
      refuse s!"writer {x} is refused: leaves {l.map fun y => leavesOk p d (call p F (writerRun (D.paced (x.1.headD 0)) y.1)) y.2}, first {flowCheck F.le rawBase (state D).length writerGiven (carry F D) (s.take 1) noNeed Expect.onCurve}"
  IO.println s!"{name}: {← bad.get} refused"
  return if (← bad.get) == 0 then 0 else 1
