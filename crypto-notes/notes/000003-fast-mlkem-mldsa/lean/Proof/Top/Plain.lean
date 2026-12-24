import TCB.Forms
/-! # The check of `Plain` -/
namespace PQ
open Isa Isa.Core

def plainForm (i : Instr) : Bool :=
  listed i.mn && !(i.mn matches .s .imul && i.ops.length == 1) && (Shows.shiftCount i).isEmpty && !i.exempt &&
    (!(i.mn matches .s .jmp | .s .call) || i.ops matches [.label _]) && !i.cmovLoad

theorem plain_iff {i : Instr} : plainForm i = true ↔ Plain i := by
  have a : (!(i.mn matches .s .imul && i.ops.length == 1)) = true ↔ (i.mn = .s .imul → i.ops.length ≠ 1) := by
    split <;> simp_all
  have b : (!(i.mn matches .s .jmp | .s .call) || i.ops matches [.label _]) = true ↔ (i.mn = .s .jmp ∨ i.mn = .s .call → ∃ s, i.ops = [.label s]) := by
    split <;> split <;> simp_all
  simp only [plainForm, Plain, Bool.and_eq_true, a, b, List.isEmpty_iff, and_assoc]
  simp

theorem plain_of {p : Program} (h : p.code.all plainForm = true) : ∀ i ∈ p.code, Plain i := fun i m => plain_iff.1 (List.all_eq_true.1 h i m)

macro "plain_check " p:ident : term => `(plain_of (p := $p) (by decide +kernel))

end PQ
