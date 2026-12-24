import OnBinary.Laid
import Small.Carry
import Small.VecTop
import Small.Binaries
import OnBinary.SrcOk
import OnBinary.Bin.BinX64Ok
import OnBinary.Bin.BinA64Ok
/-! The images carry out the program. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang

noncomputable def binShows {ε : Type} (code : ε → Proc) : Bool → ε → Place → Tr
  | false => BinX64.data.leaks srcBin code
  | true => BinA64.data.leaks srcBin code
theorem bin_of {ε : Type} {code : ε → Proc} (he : ∀ e, code e ∈ binEntries) :
    ∀ i, Carries (signer code i) code (binShows code i)
  | false => carried_laid BinSrc.ok BinX64.ok BinX64.places BinX64.small (BinSrc.entries ▸ he) X64.fast_eq
  | true => carried_laid BinSrc.ok BinA64.ok BinA64.places BinA64.small (BinSrc.entries ▸ he) A64.fast_eq
end Small
