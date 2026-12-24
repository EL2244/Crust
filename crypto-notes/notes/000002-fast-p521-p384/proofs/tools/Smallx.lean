import NistP.Small.Check.X86
import NistP.Small.Check.Laid
import Isa.Text
import Isa.Word.Text
open Isa Isa.Sym NistP.Small NistP.Small.X86
/-- smallx FILE.S FIELD DUMP OUT.fn I..: runs the programs I, lists the units found and writes the base functions.  Not trusted. -/
def main (args : List String) : IO UInt32 := do
  let file :: name :: dump :: out :: is := args | return 2
  let copy := String.join ((List.range 9).map fun i => s!"  vmovq {8 * i}(%rsi), %xmm15\n  vmovq %xmm15, %rax\n  movq %rax, {8 * i}(%rdi)\n")      -- the sum of WMUL, where the cut looks for it
  let p := (← IO.ofExcept (Isa.Core.parseFiles [(true, (← IO.FS.readFile file).replace "  movq %rsi, %r8\n  jmp Lu_reduce" s!"  movq %rsi, %r8\n{copy}  jmp Lu_reduce")])).prog
  let D := Dump.parse (← IO.FS.readFile dump)
  let D ← match ← IO.getEnv "METHOD" with | some m => D.under <$> .parse <$> IO.FS.readFile m | none => pure D      -- a file of Methods/
  let D ← match ← IO.getEnv "LAYOUT" with | some m => D.laid <$> .parse <$> IO.FS.readFile m | none => pure D      -- or of Layouts/
  let paces := (((← IO.getEnv "PACE").getD "0").splitOn ",").map (·.toNat!)      -- with several, the checks of whole calls are run for these
  let D := D.paced (paces.headD 0)
  let all (l : List Nat) := l.map fun w => if w % 256 = 7 ∧ w / 4096 % 2 = 1 ∧ w < 2 ^ 64 then w - 4096 else w      -- INVERT with all passes
  let D := if (field name).ifma then { D with programs := D.programs.map all, writers := D.writers.map (·.map fun | .run l => .run (all l) | e => e) } else D
  let mut known := #[]
  let runOf (i : Nat) := if i < 100 then D.run i else writerRun D ((D.pieces (i / 100 - 1)).getD (i % 100) default).1
  for i in is do
    let t ← IO.monoMsNow
    match find p (field name) (runOf i.toNat!) ((askFound p (field name)).map askReady) known true with
    | .error e => IO.println s!"{i}: {e.take 1500}"
    | .ok (n, k) => known := k; IO.println s!"{i}: {n} steps, {k.size} units, {(← IO.monoMsNow) - t} ms"
  for v in paces.tail do for i in is.map (·.toNat!) do
    let E := D.paced v
    match find p (field name) (if i < 100 then E.run i else writerRun E ((E.pieces (i / 100 - 1)).getD (i % 100) default).1) ((askFound p (field name)).map askReady) known with
    | .error e => IO.println s!"{i} at {v}: {e.take 1500}"
    | .ok (_, k) => known := k
  if let some dir ← IO.getEnv "TURNS" then      -- for turns.py
    let straight := Ifma.stretches p (field name)
    for (j, _, _, u) in known do
      let some y := straight.find? (fun y => y.start == j.entry && (y.back == 0 || j.pre.any (·.2 == .code y.back))) | continue
      let n := y.named (field name) (match j.pre.lookup (.reg rbx) with | some (.c v) => v.toNat | _ => 0) fun r => match j.pre.lookup (.reg r) with | some (.ptr b o) => some (b, o.toNat) | _ => none
      let some (c, f) := check p j | continue
      let some h := NistP.Word.flatten .nil 0 f | continue
      let at' : Place → String
        | .reg l => s!"reg {l}"
        | .cell b k => match (y.own.filterMap fun r => (c.pre.lookup (.reg r)).map (Place.reg r, ·)).find? fun | (.reg _, .ptr a _) => a == b | _ => false with
          | some (.reg r, .ptr _ o) => s!"mem {r} {(8 * k : Int) - o.toInt}" | _ => "cell"
      IO.FS.writeFile s!"{dir}/{n}" (String.join (y.want.map fun l => s!"want {l}\n") ++ String.join (c.pre.filterMap fun | (l, .inp k) => some s!"in {k} {at' l}\n" | _ => none) ++ String.join (c.post.filterMap fun | (l, .inp k) => if at' l == "cell" || c.pre.contains (l, .inp k) then none else some s!"copy {k} {at' l}\n" | (l, .c v) => if at' l == "cell" then none else some s!"const {v.toNat} {at' l}\n" | _ => none) ++
        String.join (j.outs.zipIdx.map fun e => s!"out {e.2} {at' e.1}\n") ++ Isa.Word.fnText u.f n h)
    return 0
  let links : List String ← try pure ((← IO.FS.readFile (out ++ ".links")).splitOn "fn ").tail catch _ => pure []
  let mut text := ""
  for (b, i) in bases.zipIdx do
    if let some l := links.find? (·.startsWith (b ++ " ")) then text := text ++ s!"fn {i} {l}"; continue
    let mut done := i < 4 || b == "wmul" || b == "get" && !name.startsWith "mulx"
    let skip := done
    for (j, us, jd, _) in known do
      let l := (match jd with | .wrap _ l | .most l => l | .sign _ _ a n .. => [⟨n, a, a.length⟩] | _ => [] : List Part)
      let k := l.findIdx (·.base == i)
      let some x := l[k]? | continue
      if done || x.base != i || !x.args.Nodup then continue
      let some (_, f) := check p { j with uses := (known.toList.map (·.2.2.2)).filter (us.contains ·.f) } | IO.println s!"{b}: refused"; continue
      let f := match jd with | .sign d lo .. => (fix f d 1 1 lo).getD f | _ => f
      let some h := cutOut f ((l.take k).map (·.width)).sum x | continue
      text := text ++ Isa.Word.fnText i b h; done := true
      IO.println s!"{b}: {h.nIn} -> {h.outs.length}, {h.body.length} nodes"
    if !done || skip then text := text ++ s!"extern {i} {b}\n"
  if name == "mulx521" then      -- products, begun and finished
    let .ok t := Isa.Word.parseTable text | return 1
    let get (b : String) := ((t.getD (baseOf b) default).2).getD default
    for (b, g, k) in [("mul", "begin", 18), ("sqr", "beginSquare", 9)] do
      let some h := NistP.Word.flatten (Trie.ofList [get g, get "finish"]) 2 (joinFn k 33 9 0 1) | return 1
      text := text.replace s!"extern {baseOf b} {b}\n" (Isa.Word.fnText (baseOf b) b h)
  IO.FS.writeFile out text
  if name.startsWith "avx2" then IO.FS.writeFile (out ++ ".factors") (String.join (allFactors.map fun x => s!"{x.1} {String.join ((shape x.2).map fun t => s!"{if t.1 then "-" else "+"}{t.2}")}\n"))      -- for avx2.py
  if !(field name).ifma then return 0      -- smallt tries these
  if (field name).ifma then      -- for ifma.py
    let sum (x : Ifma.Piece) (s : Ifma.Sum) := "(0" ++ String.join (s.map fun t => s!" {if t.1 then "-" else "+"} v{(x.vars.map (·.1)).idxOf t.2}") ++ ")"
    IO.FS.writeFile (out ++ ".pieces") (String.join ((Ifma.all (field name).limbs).map fun x =>
      s!"{x.base}; {x.vars.map (·.2)}; {x.out}; {x.times} * {sum x x.a}; {(x.b.map (sum x)).getD ""}\n"))
  let .ok t := Isa.Word.parseTable text | return 1
  let fns := (field name).fns (D.constant 0) (D.constant 4) (t.toList.map (·.2))
  let F := field name
  let tb := t.toList.map (·.2)
  let mut d := Done.start fns ((askFound p F).map askReady)
  for (j, us, jd, _) in known do
    let t ← IO.monoMsNow
    match d.unit (F.test (D.constant 0) (D.constant 4) tb) p (j, us, jd) with
    | some e => d := if [p.labels.lookup "Lu_invert", p.labels.lookup "Lu_invert52", p.labels.lookup "Lu_invert128"].contains (some j.entry) then { e with lanes := e.lanes.set d.fns.size (9, [{ name := "inverse", ins := [.const (D.constant (match j.pre.lookup (.reg 2), j.pre.lookup (.reg 14) with | some a, some b => if a == b then 0 else 4 | _, _ => 0)), .data 0 (List.range 9)], outs := [.data 0 (List.range 9) 0] }]) } else e
    | none => IO.println s!"unit at {(where_ p j.entry).take 40} fails: {(toString (repr jd)).take 60}"; d := (d.unit (F.test (D.constant 0) (D.constant 4) tb) p (j, us, .nothing)).getD d
    if (← IO.monoMsNow) - t > 1000 then IO.println s!"{(where_ p j.entry).take 40}: {(← IO.monoMsNow) - t} ms"
  IO.println s!"ok {d.ok}, {known.size} units"
  if paces.length > 1 then
    for i in is.map (·.toNat!) do
      if i < 100 then IO.println s!"{i}: judged {caseOk p F F.le d D (paces, i)}"
    return 0
  for i in is.filter (·.length < 3) do
    let g := call p F (D.run i.toNat!)
    let .ok (n, _) := find p F (D.run i.toNat!) ((askFound p F).map askReady) known | continue
    let t ← IO.monoMsNow
    let some (c, f) := check p (g.job sysV p.data.length n d.uses.reverse) | IO.println s!"{i}: whole refused"; continue
    IO.println s!"{i}: whole {d.calls f && g.opens sysV p.data.length c && g.returns sysV p.data.length c} wipes {g.wipes sysV p.data.length margin c} {if g.secret then repr ((c.post.filter (·.2 == .any)).take 3) else ""} {(← IO.monoMsNow) - t} ms"
    IO.println s!"  accepts {D.accepts i.toNat! F.le d.means f (F.lanes == 0)} judged {D.judged i.toNat! F.le d.means f (F.lanes == 0)} {(← IO.monoMsNow) - t} ms"
    if D.accepts i.toNat! F.le d.means f (F.lanes == 0) then continue
    let r := D.run i.toNat!      -- the first calls whose results have no value
    let A := atomsOf fun look back => net look back F.le d.means (rawBase + ·) r.given f (r.want.take 1)
    let some s := (NistP.SmallBase.Trace.each (Given.fact A.look A.back) r.given).bind (Net.through A.look A.back F.le d.means (rawBase + ·) · [] f) | continue
    let mut (k, seen) := (f.nIn, 0)
    for a in f.body do
      if let .app g args _ := a then
        for L in d.means g do if seen < 4 ∧ L.name == "" ∧ L.outs.any fun | .elem _ pos _ => (s.near (pos.map fun j => .n (k + j))).isEmpty | _ => false then
          seen := seen + 1; IO.println s!"  call {g} at {k}: {repr (L.ins.map fun | Arg.elem c pos => (c, (s.near (pos.map (args.getD · (.c 0)))).map fun | Fact.elem c .. => c | _ => 999) | _ => (0, []))}"
      k := k + a.width
  return 0
