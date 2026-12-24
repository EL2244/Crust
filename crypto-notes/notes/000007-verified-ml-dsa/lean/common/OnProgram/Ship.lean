import OnProgram.ShipFine
import OnProgram.ShipNames
import Lang.Link
import Lang.CTime
/-! What holds of the printed program. -/
namespace MlDsa.OnProgram
open MlDsa.Lang MlDsa.Lang.Kit

theorem linkable : entries.all (·.body.linkable) = true := by decide +kernel
/-- **Linking.** The entry with Keccak in the place of xof has the events of the entry under the oracle Keccak, with the
leakage of the sponge, a function of lengths, in the place of each call. -/
theorem linked (O : Oracle) (p : Proc) (hp : p ∈ entries) (ins : List Bytes) :
    trace O p.link ins = expand (trace keccakOracle p ins) := link_trace O _ (List.all_eq_true.1 linkable p hp) ins
/-- The shipped program passes the static check on which the printer rests. -/
theorem printable : (Program.check shipped).isOk = true :=
  Kit.ok _ fine0 fine1 fine2 (by kernel_rfl) (by kernel_rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- The tree from which the C text is printed, run by the rules of C99, has the events of a call that does not fault. -/
theorem printed (O : Oracle) (p : Proc) (hp : p ∈ shipped) (ins : List Bytes)
    (hi : ∀ b ∈ ins, b.length < 2 ^ 64 ∧ AllBelow 256 b) (hn : .fault ∉ trace O p ins) :
    C.events O p ins = marks O p ins := C.printed_sound printable hp O hi hn
/-- In the C text, names and the numbers of the trees stand for the same things, and no name hides another. -/
theorem names_match (P : Program) (h : Program.check shipped = .ok P) : C.Names P := c_names h
end MlDsa.OnProgram
