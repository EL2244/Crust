import NistP.Small.Check.Settle
import NistP.Small.Check.Stub
import Isa.Text
open NistP Isa Isa.Core Isa.X86 Isa.Sym NistP.Small NistP.Small.X86 NistP.Word NistP.Small.X86.Inv52
/-- inv52x FILE.S DUMP: tries the INVERT instructions of the dump on the units for IFMA (in 256 and 128 bits, and two at once); fails unless all pass.  Not trusted. -/
def main (args : List String) : IO UInt32 := do
  let [file, dump] := args | return 2
  let p := (← readFiles [file] false).prog
  let D := Dump.parse (← IO.FS.readFile dump)
  let (C, N, s) := if D.form.bits = 384 then (params384, 21, 383) else (params521, 28, 575)
  let mut all := true
  for narrow in [false, true] do
    let t := table narrow N C.p C.n (2 ^ s)
    let c := passFound p narrow
    let ok := Inv.tableOk t && passOk p narrow t c
    IO.eprintln s!"pass {ok}"
    if !ok then
      IO.eprintln s!"{Stub.stepsTo p (passJob p narrow) (.code (stop p narrow))}"
      if let some (_, f) := check p { passJob p narrow with steps := stop p narrow - label p narrow "_pass" } then
        IO.eprintln s!"differ: {(List.range f.outs.length).filter fun i => !alike (Inv.but t []) 8 (f.pick [i]) ((if narrow then narrowPass else pass).pick [i])}"
      return 1
    for w in inverts D do
      let r := invertOk p narrow t C N c (invertFound p narrow c (D.constants, w))
      IO.eprintln s!"{w}: {r} {if r then "" else toString <| Stub.stepsTo p { job p narrow w ((D.constants.drop (decode w).b).take 40) with uses := [use narrow c] } (.inp 10)}"
      all := all && r
      if (decode w).n / 16 != 0 then
        let r := (Settles.find p t (some narrow) (read (D.constants, w))).ok p t C N (some narrow)
        IO.eprintln s!"settles {r}"
        all := all && r
  let t := table false N C.p C.n (2 ^ s)
  let ks := [false, true].map fun wide => pairPassFound p (.of C wide)
  let k (wide : Bool) := ks.getD wide.toNat default
  for wide in [false, true] do
    let o := Form.of C wide
    let ok := pairPassOk p o t (k wide)
    IO.eprintln s!"pass of two {ok} {if ok then "" else toString <| Stub.stepsTo p (o.job p) (.code (o.stop p))}"
    if !ok then
      IO.eprintln s!"differ: {(List.range (2 * o.size)).filter fun i => !alike (Inv.but (t ++ [some (k wide).2]) []) 8 (o.spreadIn.pick [i]) (o.spreadOut.pick [i])}"
      return 1
  let words := (D.programs.flatMap decodeWords).eraseDups
  let c := passFound p false
  for w in words.filter (· % 256 == 33) do
    let r := divideOk p t C c (divideFound p C c (D.constants, w))
    let j := { divideJob p C D.constants w with uses := [use false c] }
    IO.eprintln s!"divide {w}: {r} {if r then "" else toString <| Stub.stepsTo p j (.inp 19)}"
    if !r then if let some (_, f) := check p { j with steps := (Stub.stepsTo p j (.inp 19)).toOption.getD 0 } then
      for (n, g) in [("code", f), ("ref", divideFn)] do if let some g := Word.normAt false (Inv.but t [use false c]) 8 g 19 (Word.idArgs 19) then IO.FS.writeFile s!"/tmp/{n}.fn" (toString (repr (g.body.take 260)))
    all := all && r
  let l := (inverts D).filter fun w => (decode w).n / 16 = 0
  for (w, w') in (l.flatMap fun w => l.filterMap fun w' => if paired w w' && (decode w).b != (decode w').b then some (w, w') else none) ++ (words.filter divides).map fun w => (w, second N w) do
    let x := pairFound p C k (D.constants, w, w')
    let r := pairOk p t C N k x
    IO.eprintln s!"{w} {w'}: {r} {if r then "" else toString <| [true, false].map fun wide => Stub.stepsTo p { pairJob p C D.constants w w' with path := [wide], uses := [(Form.of C wide).use (k wide).1] } (.inp x.ready.nArg)}"
    if !r then for wide in [true, false] do
      let (o, div, m') := (Form.of C wide, divides w, X86.modulus D.constants w')
      let (m, j) := (if div then C.p else X86.modulus D.constants w, { pairJob p C D.constants w w' with path := [wide], uses := [o.use (k wide).1] })
      let u := t ++ [some (k wide).2, some (pairPasses (2 * o.size) m m' (N - 1))]
      let g := pairFn o div (if div then 28 else base w) (base w') m m'
      if let some (c, f) := check p { j with steps := (Stub.stepsTo p j (.inp x.ready.nArg)).toOption.getD 0 } then
        IO.eprintln s!"table {Inv.tableOk u}, contract {{ c with post := x.2.post } == x.2} {c.coarser x.2.post}, values {alike (Inv.but u j.uses) 8 g f}, path {covers (Inv.but u j.uses) 8 { g with outs := [] } { f with outs := [] }}"
    all := all && r
  return if all then 0 else 1
