import NistP.Small.Aeneas.Extra.Join
import NistP.Small.Aeneas.Dumps
/-! # The dumps fit the join of the further runs -/
set_option maxRecDepth 100000
namespace NistP.Small.Aeneas.Join

def fitsMore (E : Dump) : Bool := fitMore E && cleanMore E && unrouted X86.routed E && unrouted Run.asksChoice E

theorem more_ifma384 : fitsMore Lit.ifma384 := by kernel_decide
theorem more_ifma128384 : fitsMore Lit.ifma128384 := by kernel_decide
theorem more_avx2384 : fitsMore Lit.avx2384 := by kernel_decide
theorem more_mulx384 : fitsMore Lit.mulx384 := by kernel_decide
theorem more_sve384 : fitsMore Lit.sve384 := by kernel_decide
theorem more_words384 : fitsMore Lit.words384 := by kernel_decide
theorem more_neon384 : fitsMore Lit.neon384 := by kernel_decide
theorem more_ifma521 : fitsMore Lit.ifma521 := by kernel_decide
theorem more_ifma128521 : fitsMore Lit.ifma128521 := by kernel_decide
theorem more_avx2521 : fitsMore Lit.avx2521 := by kernel_decide
theorem more_mulx521 : fitsMore Lit.mulx521 := by kernel_decide
theorem more_sve521 : fitsMore Lit.sve521 := by kernel_decide
theorem more_neon521 : fitsMore Lit.neon521 := by kernel_decide

end NistP.Small.Aeneas.Join
