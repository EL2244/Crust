import NistP.Small.X86.Program.Size
import NistP.Small.X86.Program
import NistP.Kernel.Written
import NistP.Kernel.For.Stub
/-! # The data of the machine as a table, for the runs from stubs -/
namespace NistP.Small.X86
open Isa Isa.Sym
set_option maxRecDepth 100000

found words : Trie (Trie W) := Kernel.Flat.wordsOf machine.data
theorem words_eq : Kernel.Flat.wordsOf machine.data = words := by kernel_eval

end NistP.Small.X86
