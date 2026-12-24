import Transfer.X86.CallsBase
import Transfer.X86.UnitsGo
/-! # Controls: the check of features refuses each list without one of its members -/
namespace SailX86
set_option maxRecDepth 1000000

def tight (k : Nat) (fs : List Need) (M : Masks) : Bool := within k fs M && fs.all fun f => !within k (fs.erase f) M
open Small in
example : (tight from_open384 [.bmi, .adx, .fma] masks && [from_avx2384, from_avx2521, from_mulx384, from_mulx521].all (tight · [.bmi, .adx] masks) &&
    [from_ifma384, from_ifma521, from_ifma128384].all (tight · [.avx512, .ifma, .vbmi2, .bmi, .adx] masks) && tight from_ifma128521 [.avx512, .ifma, .bmi, .adx] masks) = true := by decide +kernel
example : (tight GoIfma.all [.avx512, .ifma, .vbmi2, .bmi] GoIfma.masks && tight GoAvx.all [.bmi] GoAvx.masks) = true := by decide +kernel

end SailX86
