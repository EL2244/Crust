import NistP.Arith.Hint.Lanes
open NistP NistP.Arith NistP.Word Isa.Word
/-- `lanex lift FUNCTIONS PARTS` prints the functions that PARTS names on these parts of their words. -/
def lifted (fnFile partFile : String) : IO UInt32 := do
  let t ← IO.ofExcept (parseTable (← IO.FS.readFile fnFile))
  let parts ← IO.FS.lines partFile
  let sigs : Lanes.Sigs := t.toList.map fun e => do pure (← Hint.Lanes.part parts e.1 "in", ← Hint.Lanes.part parts e.1 "out")
  for ((n, f), i) in t.toList.zipIdx do
    match f, sigs.getD i none with
    | some f, some (a, b) =>
      let some g := Lanes.liftWith sigs f a b | IO.eprintln s!"{n}: no lift at {Hint.Lanes.lost f a b sigs}"; return 1
      IO.print (fnText i n g)
    | _, _ => IO.println s!"extern {i} {n}"
  pure 0

def main : List String → IO UInt32
  | ["lift", f, p] => lifted f p
  | a => Hint.Lanes.cli a
