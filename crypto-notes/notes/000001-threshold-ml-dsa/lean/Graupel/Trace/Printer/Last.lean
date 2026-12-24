import Graupel.Trace.Proof.LastCopy
/-! # The lists and numbers of the last stage as text

The program run/GraupelTrace.lean prints the text and compares it with the file that the tests of the code read. No
claim speaks of this printer. A reader of the text forms the numbers of `Graupel/Trace/Statement/Last` again and checks
their digests. -/
namespace Graupel.Trace.Last
open Graupel.Proof.Rows hiding Name Near
open Graupel.Proof.Noise hiding Const

def keyText (n : Name) : String := ["rk", "ks1", "gen", "frob", "rs8", "x5", "z11", "x511", "rk_mid", "k96", "rs0", "rs1", "rs2",
  "rs3", "rs4", "rs5", "rs6", "rs7", "gol1", "gol2", "gol3", "gol4", "gol5", "z2", "z4"].getD (keyCode n) "?"
def Read.text : Read → String | all => "all" | zero => "zero" | head k => s!"head{k}" | hot k => s!"hot{k}"
def Line.text : Line → String
  | input i => s!"input i={i}" | dual x w gain => s!"dual in={x} w={w.text} gain={gain}"
  | turn x n => s!"turn in={x} key={keyText n}" | add x y => s!"add in={x},{y}" | sub x y => s!"sub in={x},{y}"
  | power x s => s!"power in={x} s={s}" | root x s => s!"root in={x} s={s}"
def spaced {β : Type} [ToString β] (l : List β) : String := " ".intercalate (l.map toString)
def listText (name : String) (l : List Line) : List String := s!"list {name}" :: l.zipIdx.map fun x => s!"{x.2} {x.1.text}"
def foldText (x : ℕ × Zeta5) : String := s!"fold in={x.1} m=" ++ ",".intercalate ((List.ofFn x.2).map toString)
def hex (n : ℕ) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)
def text : List String := listText "split" splitLines ++ List.ofFn (foldText ∘ strand) ++ listText "heads" headLines ++
  foldText (70, -1) :: listText "hot" hotLines ++ listText "product" productLines ++ listText "gamma" gammaLines ++
  [s!"mask-offset {K0}", s!"constant {spaced (limbs constant)}", s!"gamma-scale {spaced (limbs (roundedQuotient P4))}",
    s!"conjugate-claim {11 * 61440 * 1362236 * 32}",
    "bounds " ++ spaced (bounds.map fun x => s!"{x.1}/{x.2}"), "refused " ++ spaced (List.ofFn refused),
    "starts " ++ spaced starts, "filled " ++ spaced (List.ofFn (filled probe))] ++
  edges.map (fun e => s!"verdict {if (bitsOf e).Pass then 1 else 0} {spaced (e.map hex)}") ++
  [s!"digest lists {digest listCode}", s!"digest numbers {digest numberCode}",
    s!"digest nonce-weights {digest ((List.finRange 7).flatMap fun k => List.ofFn (xCopy k))}",
    s!"digest head-weights {digest (List.ofFn headCopy)}", s!"digest one-hot-weights {digest (List.ofFn hotCopy)}",
    s!"digest conjugate-factors {digest ((List.finRange 5).flatMap fun i => List.ofFn (sbarCopy i))}"]
end Graupel.Trace.Last
