import NistP.Word.Norm
import NistP.Spec.Params
/-! # The scalar of [k]P: of k and k − n the odd one, plus 2^521 -/
namespace NistP.Routines.Ifma521
open Isa NistP.Word

def oddNum (k : Nat) : Nat := if k % 2 = 1 then k + 2 ^ 521 else k + (2 ^ 521 - params521.n)

/-- The constants are the words of 2^521 − n. -/
def oddFn : Fn :=
  ⟨9, [.cat [⟨.n 0, 0, 1⟩], .op .mux (.n 9) (.c 0) (.c 0x449048e16ec79bf7), .op .mux (.n 9) (.c 0) (.c 0xc44a36477663b851), .op .mux (.n 9) (.c 0) (.c 0x8033feb708f65a2f), .op .mux (.n 9) (.c 0) (.c 0xae79787c40d06994), .op .mux (.n 9) (.c 0) (.c 0x5), .op .mux (.n 9) (.c 512) (.c 0),
    .op .add (.n 0) (.n 10) (.c 0), .op (.carry 64) (.n 0) (.n 10) (.c 0),
    .op .adc (.n 1) (.n 11) (.n 17), .op (.carry 64) (.n 1) (.n 11) (.n 17),
    .op .adc (.n 2) (.n 12) (.n 19), .op (.carry 64) (.n 2) (.n 12) (.n 19),
    .op .adc (.n 3) (.n 13) (.n 21), .op (.carry 64) (.n 3) (.n 13) (.n 21),
    .op .adc (.n 4) (.n 14) (.n 23), .op (.carry 64) (.n 4) (.n 14) (.n 23),
    .op .adc (.n 5) (.c 0) (.n 25), .op (.carry 64) (.n 5) (.c 0) (.n 25),
    .op .adc (.n 6) (.c 0) (.n 27), .op (.carry 64) (.n 6) (.c 0) (.n 27),
    .op .adc (.n 7) (.c 0) (.n 29), .op (.carry 64) (.n 7) (.c 0) (.n 29),
    .op .adc (.n 8) (.n 15) (.n 31)],
   [.n 16, .n 18, .n 20, .n 22, .n 24, .n 26, .n 28, .n 30, .n 32]⟩

def oddOk (h : Fn) : Bool := sameByCases h oddFn [([⟨0, 0, 1⟩], List.range 9)]

/-- The nine words in the code (a search): eight sums with carry, and the first sum three nodes before them. -/
def oddWords (g : Fn) : List Nat :=
  let l := ((g.body.take 64).zipIdx g.nIn).filterMap fun | (.op .adc .., i) => some i | _ => none
  (l.headD 2 - 3) :: l.take 8

end NistP.Routines.Ifma521
