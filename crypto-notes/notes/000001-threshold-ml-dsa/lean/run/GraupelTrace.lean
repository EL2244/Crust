import Graupel.Trace.Printer.Block
import Graupel.Trace.Printer.Last
/-! # Prints Graupel's lists of calls, and compares them with the files that the tests of the code read

With no argument the program compares its text with circuit.txt and last-stage.txt in code/graupel/fhe/vectors, apart
from the comment lines of these files. It also plants one changed line in each file, which the comparison must refuse.
It is a test and no proof. The argument circuit or last-stage prints the text of that file.

    lake build +Graupel.Trace.Printer.Block +Graupel.Trace.Printer.Last && lake env lean --run run/GraupelTrace.lean -/
open Graupel.Trace

def files : List (String × List String) := [("circuit", Printer.text), ("last-stage", Last.text)]

def main (a : List String) : IO UInt32 := do
  if let some (_, text) := files.find? (some ·.1 == a.head?) then
    text.forM IO.println
    return 0
  let dir := a.headD "../code/graupel/fhe/vectors"
  let mut good := true
  for (name, text) in files do
    let found := (← IO.FS.lines s!"{dir}/{name}.txt").toList.filter (!·.startsWith "#")
    let same := found == text
    let planted := found.modify (found.length / 2) (· ++ "0") == text
    IO.println s!"{name}.txt: {found.length} lines, equal {same}, equal after a planted change {planted}"
    good := good && same && !planted
  IO.println (if good then "pass" else "fail")
  return if good then 0 else 1
