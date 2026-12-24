import NistP.Small.Aeneas.Join.Witness
import NistP.Small.X86.Machine
import NistP.Small.A64.Machine
import NistP.Kernel.All
/-! # Where the calls begin, their stack and their conventions -/
namespace NistP.Small.Across
open Isa Isa.Core Isa.X86 Aeneas.Join
set_option maxRecDepth 100000

def entry86 (f : String) : ℕ := (X86.call X86.machine (X86.field f) default).entry
def stack86 : ℕ := X86.margin + 120
/-- The call, at this entry also for the one program that has another; `closed` excludes it. -/
def call86 (f : String) (r : Run) : Call :=
  if r.opens then { X86.call X86.machine (X86.field f) r with entry := entry86 f, stack := stack86 } else X86.call X86.machine (X86.field f) r
def closed (D : Dump) : Bool := D.numbers.all (fun i => !(D.runOf i).opens) && [0, 1, 3].all fun i => (D.pieces i).all fun x => !Run.opens { prog := x.1, consts := [] }
def entry64 (F : A64.Field) : ℕ := (A64.call A64.machine F default).entry
def stack64 : ℕ := 16384 + 16 + A64.frame A64.machine
def abis : List Abi := [A64.aapcs 0, A64.aapcs 1]

theorem call86_run {f D} (h : closed D) (v) {i} (hi : i ∈ D.numbers) : call86 f ((D.paced v).runOf i) = X86.call X86.machine (X86.field f) ((D.paced v).runOf i) :=
  if_neg (by rw [run_paced]; simpa [Run.opens] using List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1 i hi)
theorem call86_piece {f D} (h : closed D) {i} (hi : i ∈ [0, 1, 3]) {x} (hx : x ∈ D.pieces i) {r : Run} (e : r.prog = x.1) : call86 f r = X86.call X86.machine (X86.field f) r :=
  if_neg (by simpa [Run.opens, e] using List.all_eq_true.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).2 i hi) x hx)
theorem call86_wipe {f D} : call86 f (wipeRun D) = X86.call X86.machine (X86.field f) (wipeRun D) := if_neg (by simp [Run.opens, wipeRun])

theorem both {Q : Abi → Prop} (h : ∀ dit ∈ [(0 : W), 1], Q (A64.aapcs dit)) : ∀ A ∈ abis, Q A := by simpa [abis] using h

theorem machine64 : stack64 % 8 = 0 ∧ ∀ dit ∈ [0, 1], moderate A64.machine (A64.aapcs dit) stack64 := by
  have : (stack64 % 8 == 0 && [0, 1].all fun dit => moderate A64.machine (A64.aapcs dit) stack64) = true := by kernel_decide
  simpa only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using this

end NistP.Small.Across
