import NistP.GoSmall.Seam.Spec
import NistP.GoSmall.Words.Amd64
import NistP.GoSmall.Words.Arm64
import NistP.GoSmall.Words.IfmaTree
import NistP.GoSmall.Words.Avx2Tree
import NistP.GoSmall.Words.NeonTree
import NistP.GoSmall.Words.X86Tree
import NistP.GoSmall.Words.A64Tree
import NistP.GoSmall.Asm.NeonCode
import NistP.GoSmall.Trace.Link.TieIfma
import NistP.GoSmall.Trace.Link.TieAvx2
/-! # The architectures (part of the statements) -/
namespace NistP.GoSmall.Seam
open Words

/-- amd64, where moduli are inverted with IFMA or with AVX2. -/
def amd64 (ifma : Bool) : Target := ⟨false, [Asm.ifma, Asm.avx2], [Amd64.package, X86.package, if ifma then Ifma.package else Avx2.package], []⟩
/-- arm64, with or without SVE2, as the word behind `aside` says. -/
def arm64 (sve : Bool) : Target := ⟨true, [Asm.armv8, Asm.armFor sve.toNat], [Arm64.package, A64.package, Neon.package], [(186, .ofNat 64 sve.toNat)]⟩
def target (arm b : Bool) : Target := if arm then arm64 b else amd64 b

end NistP.GoSmall.Seam
