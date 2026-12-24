import Graupel.Trace.Statement.List.Program
/-! # The text of the list

One line of text for each line of numbers: those of `front`, of `lines` and of the output wires. The program
run/GraupelTrace.lean prints the text and compares it with the file that the tests of the code read. No claim speaks of
this printer. A reader of the text forms the numbers again and checks the digests that `Summed` states. -/
namespace Graupel.Trace.Printer
open Graupel.Proof.Noise (Name derived)

def keyNames : List String := ["rk", "ks1", "gen", "frob", "rs8", "x5", "z11", "x511", "rk_mid", "k96", "rs0", "rs1", "rs2",
  "rs3", "rs4", "rs5", "rs6", "rs7", "gol1", "gol2", "gol3", "gol4", "gol5", "z2", "z4"]
def key (n : Name) : String := keyNames.getD (keyCode n) ""
def joined (s : String) (l : List String) : String := if l.isEmpty then "-" else s.intercalate l
def numbers (l : List ℕ) : String := " ".intercalate (l.map toString)
def pattern : Pattern → String
  | .spots l => "spots:" ++ joined "/" (l.map fun s => toString (slotCode s))
  | .rows l column other =>
    "rows:" ++ joined "/" (l.map fun r => toString (20 * r.1.val + r.2.val)) ++ ":" ++
      joined "/" (column.map fun v => toString v.val) ++ s!":{other.val}"
  | .marks l scale => "marks:" ++ joined "/" (l.map fun x => s!"{x.2.val}@{slotCode x.1}") ++ s!":{scale.val}"
def constant : Constant → String
  | .int k => toString k
  | .scalar n k => s!"s{n}:{k.val}"
  | .plain e p => s!"p{e}:{pattern p}"
  | .diagonal g b => s!"d{g}.{b}"
  | .stream i g b => s!"a{i}.{g}.{b}"
  | .delta => "delta"
def terms (t : List (ℕ × Constant)) : String :=
  "in=" ++ joined "," (t.map fun x => toString x.1) ++ " k=" ++ joined "," (t.map fun x => constant x.2)
def call : Call → String
  | .seed b => s!"seed b={b}"
  | .sbar i => s!"sbar i={i}"
  | .lin t k0 => s!"lin {terms t} k0={constant k0}"
  | .apply x n => s!"apply in={x} key={key n}"
  | .mulsum t rest n d =>
    "mulsum in=" ++ joined "," (t.map fun x => s!"{x.1}*{x.2}") ++ " rest=" ++ (rest.map toString).getD "-" ++
      s!" key={key n} drop={d}"
  | .rescale x d => s!"rescale in={x} drop={d}"
  | .widen x => s!"widen in={x}"
  | .raise x => s!"raise in={x}"
  | .shift x n => s!"shift in={x}" ++ (n.map fun n => s!" key={key n}").getD ""
  | .mixsum t => s!"mixsum {terms t}"
  | .absorb x i => s!"absorb in={x} i={i}"
def line (c : Line) : String := s!"{c.out} {call c.call} lvl={c.level - c.call.drop} sp={c.special} e={c.e}"
def keyText (n : Name) : String :=
  let kind := match n.shape.1 with
    | .square => "square" | .switch => "switch" | .moved m => s!"map {m.1} {m.2.1} {m.2.2.1} {m.2.2.2}" | _ => ""
  s!"key {key n} {kind} {n.shape.2.1} {n.shape.2.2.1} {numbers n.shape.2.2.2}"
def deriveText (i : Fin 17) : String :=
  s!"derive {key (.made i)} {key (.dealt (derived i).2.1)} {(derived i).2.2.1} {(derived i).2.2.2}"
def text : List String := s!"primes {numbers chainPrimes}" ::
  (List.finRange 8).map (keyText <| .dealt ·) ++ (List.finRange 17).map (keyText <| .made ·) ++ (List.finRange 17).map deriveText ++
  s!"eps {numbers (front.getD 43 [])}" :: s!"giant {numbers (front.getD 44 [])}" ::
  (front.drop 45).map (s!"along {numbers ·}") ++ lines.map line ++ [s!"outputs {numbers (wiresOf results)}"]
end Graupel.Trace.Printer
