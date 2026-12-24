import NistP.Small.A64.Features
import NistP.Kernel.Written
/-! # Control: instructions of extensions are seen -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86

/-- eor3, sha512h, fmla and the text with SVE are refused. -/
#control extensions_refused : ([Isa.A64.Ins.sha3 .eor3 0 1 2 3 0, .sha512 .h 0 1 2, .v3 .fmla ⟨16, 8⟩ 0 1 2].any (fun x => everywhere { mn := .a x, ops := [] }) || machine.code.all everywhere) = false

end NistP.Small.A64
