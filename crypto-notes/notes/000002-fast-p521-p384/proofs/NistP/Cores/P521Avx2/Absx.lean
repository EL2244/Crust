import NistP.Cores.P521Avx2.Retab
import Isa.Word.Text
import Std.Data.HashMap
/-!
# The tool that writes the functions on halves (not trusted)

`absx IN.fn OUT NAME..`: for each named function `f` of the table, in order, `f` on halves with the earlier named
ones called on halves and all others inlined.  A name with `=` in front keeps its words whole, and its choices are made by digits;
NAME@1*36,0*8@1*36 fixes which inputs and results are split.
Choices in OUT.given (name, inputs, results) are taken as they are.  Writes OUT.fn and OUT.split (name, number, which inputs and results are split).
-/
namespace NistP.Halves
open Isa Isa.Sym NistP.Word Isa.Word

/-- The inputs that are read by halves only, the results that are put together from halves. -/
def choose (f : Fn) : List Nat × List Nat := Id.run do
  let mut whole : Std.HashSet Nat := {}
  let mut half : Std.HashSet Nat := {}
  let mut packed : Std.HashSet Nat := {}
  let mut i := f.nIn
  let add (s : Std.HashSet Nat) : Atom → Std.HashSet Nat
    | .n k => s.insert k
    | _ => s
  for s in f.body do
    match s with
    | .cat l =>
      for x in l do
        if x.lo + x.len ≤ 32 || 32 ≤ x.lo then half := add half x.src else whole := add whole x.src
      if cutAt32 l 0 then packed := packed.insert i
    | .op (.sext 32) a _ _ => half := add half a
    | .op .mul32u a b _ | .op .mul32s a b _ => half := add (add half a) b
    | s => whole := s.atoms.foldl add whole
    i := i + s.width
  let si := (List.range f.nIn).map fun k => half.contains k && !whole.contains k
  (si.map (·.toNat), f.outs.map fun | .n k => (packed.contains k || si.getD k false).toNat | _ => 0)

def flags (l : List Nat) : String := String.ofList ('b' :: l.map Nat.digitChar)

/-- `1*36,0*8`: runs of flags. -/
def runs (s : String) : List Nat :=
  (s.splitOn ",").flatMap fun r => match r.splitOn "*" with
    | [b, k] => List.replicate k.toNat! b.toNat!
    | _ => []

def cli (args : List String) : IO UInt32 := do
  let inp :: out :: names := args | IO.eprintln "absx IN.fn OUT NAME.."; return 2
  let t ← IO.ofExcept (parseTable (← IO.FS.readFile inp))
  let given : List (String × List Nat × List Nat) ← if ← System.FilePath.pathExists (out ++ ".given") then
      (·.toList.filterMap fun l => match l.splitOn " " with
        | [n, a, b] => some (n, a.toList.tail.map (·.toNat - 48), b.toList.tail.map (·.toNat - 48))
        | _ => none) <$> IO.FS.lines (out ++ ".given") else pure []
  let mut tr : Trie Fn := .nil
  let mut text := ""
  for i in [0:t.size] do
    text := text ++ s!"extern {i} k_{t[i]!.1}\n"
    if let some f := t[i]!.2 then tr := tr.set i f
  let mut sp := ""
  let mut g := t.size
  for n in names do
    let n :: fixed := n.splitOn "@" | throw (IO.userError "name")
    if let [a, b] := n.splitOn ":" then
      let some i := t.findIdx? (·.1 == a) | throw (IO.userError s!"no function {a}")
      let some j := t.findIdx? (·.1 == b) | throw (IO.userError s!"no function {b}")
      if t[i]!.2 != t[j]!.2 then throw (IO.userError s!"{a} and {b} differ")
      tr := tr.set i (tr.get j).get!
      sp := sp ++ s!"# {a} {i} {b}\n"
      continue
    let keep := n.startsWith "="
    let n := if keep then (n.drop 1).toString else n
    let some i := t.findIdx? (·.1 == n) | throw (IO.userError s!"no function {n}")
    let some f := t[i]!.2 | throw (IO.userError s!"no body for {n}")
    let t0 ← IO.monoMsNow
    let some c := clean false tr 9 f | throw (IO.userError s!"{n}: cannot flatten")
    let (si, so) := if keep then (List.replicate f.nIn 0, List.replicate f.outs.length 0) else choose c
    let (si, so) := match fixed with
      | [a, b] => (if a == "" then si else runs a, if b == "" then so else runs b)
      | _ => (si, so)
    let (si, so) := (given.lookup n).getD (si, so)
    let some h := clean true tr 9 (onHalves i si so) | throw (IO.userError s!"{n}: cannot narrow")
    let some h := (if keep then retab h else some h) | throw (IO.userError s!"{n}: cannot rewrite the choices")
    IO.println s!"{n}: {h.nIn} inputs, {h.body.length} statements, {h.outs.length} results, round trip {roundTrip i g si so}, {(← IO.monoMsNow) - t0} ms"
    text := text ++ fnText g n h
    sp := sp ++ s!"{n} {i} {g} {flags si} {flags so}\n"
    tr := tr.set i (onWords g si so)
    g := g + 1
  IO.FS.writeFile (out ++ ".fn") text
  IO.FS.writeFile (out ++ ".split") sp
  pure 0

end NistP.Halves
