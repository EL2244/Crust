import Aggregate.Circuit.Statement.Fidelity.Lists
import Mathlib.Data.Nat.Digits.Defs
/-! # Files as numerals

The term lists and placements of the build are files that the prover's code writes. A dump holds each file as the program `od` prints it
in hexadecimal: a line of text is one numeral, with a digit 1 in front so that leading zeros count. -/

namespace Aggregate.Kernel

open Aggregate.Iop.Fidelity.Tie (Cert)

/-- The digits that the lines spell in a base, each line from its highest digit down and without its first digit. -/
def spell (base : ℕ) (lines : List ℕ) : List ℕ := lines.flatMap fun n => (Nat.digits base n).reverse.tail

/-- An array at the head of a list of words, a count and then its entries, with the words that follow it. -/
def array (w : List ℕ) : Array ℕ × List ℕ := ((w.tail.take (w.headD 0)).toArray, w.tail.drop (w.headD 0))

/-- The lines of the files N.trw and N.place, by the number N. -/
structure Dump where (trw place : ℕ → List ℕ)

/-- The bytes of the file N.trw. -/
def Dump.list (d : Dump) (n : ℕ) : List UInt8 := (spell 256 (d.trw n)).map UInt8.ofNat

/-- The placement in the file N.place, which holds six arrays of 64-bit words. -/
def Dump.placement (d : Dump) (n : ℕ) : Cert :=
  let wire := array (spell (2 ^ 64) (d.place n))
  let unit := array wire.2
  let ands := array unit.2
  let row := array ands.2
  let group := array row.2
  let lin := array group.2
  ⟨wire.1, unit.1, ands.1, row.1, group.1, lin.1⟩

end Aggregate.Kernel
