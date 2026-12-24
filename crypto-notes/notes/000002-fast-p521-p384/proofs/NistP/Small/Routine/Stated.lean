import NistP.Routines.A64.Base384.Top
import NistP.Routines.A64.Base521.Main
import NistP.Routines.A64.P384Sve.Top
import NistP.Routines.A64.Times384.Main
import NistP.Routines.A64.Times521.Top
import NistP.Routines.Adx384.Base
import NistP.Routines.Adx384.Times
import NistP.Routines.Adx521.MulTop
import NistP.Routines.Avx2521.Times
import NistP.Routines.Doubles.Main
import NistP.Routines.Ifma384.Base0Top
import NistP.Routines.Ifma384.Times0Top
import NistP.Routines.Ifma384.Times1Top
import NistP.Routines.Ifma521.Base0Top
import NistP.Routines.Ifma521.Base1Top
import NistP.Routines.Ifma521.Base256Top
import NistP.Routines.Ifma521.Base257Top
import NistP.Routines.Ifma521.Times0Top
import NistP.Routines.Ifma521.Times1Top
import NistP.Routines.Ifma521.Times256Top
import NistP.Routines.Ifma521.Times257Top
import NistP.Routines.Wide521.BaseTop
import NistP.Entries.A64.Witness
import NistP.Kernel.All
/-! # The scalar-multiplication routines, with their calls written out

The programs are cut from the two texts `machine.S` (`Routines/cut.py`) and found in them again (`Linked` here and in `../RoutineA64`). -/
namespace NistP.Small.Routine
open Isa NistP.Shell NistP.Entries NistP.Routines

/-- A result of `out` bytes apart from inputs of `ins` bytes; `mx` in MXCSR and `k0` in the mask register K0, if given.  Nothing is cleared.
The entry, and registers that are kept beyond the convention, are those of g. -/
def call (g : Sig) (out : Nat) (ins : List Nat) (stack : Nat) (mx k0 : Option W := none) : Sig :=
  { entry := g.entry, args := ⟨out, true⟩ :: ins.map (⟨·, false⟩), stack, «alias» := false, clears := false, mx, kept := g.kept, k0 }

/-- The routine meets Q, is memory-safe and constant time in the model and keeps the convention, and some call meets the premises. -/
def OnX86 (p : Isa.Core.Program) (name : String) (g : Sig) (Q : (List W → List W) → Prop) : Prop :=
  Layer p name g false Q ∧ ∃ v s, Isa.Core.Loaded v p ∧ Sig.Pre v p g s
def OnA64 (p : Isa.Core.Program) (name : String) (g : Sig) (Q : (List W → List W) → Prop) : Prop :=
  A64.Layer p name g false Q ∧ ∃ v s, Isa.Core.Loaded v p ∧ A64.Pre v p g s

theorem x86 {p name g g' Q} (h : Layer p name g false Q) (e : g = g') (m : Witness.moderate p g = true) : OnX86 p name g' Q :=
  e ▸ ⟨h, _, _, Witness.premises _ _ m⟩
theorem a64 {p name g g' Q} (h : A64.Layer p name g false Q) (e : g = g') (m : Witness.moderate p g = true) (x : g.mx = none) : OnA64 p name g' Q :=
  e ▸ ⟨h, _, _, A64.Witness.premises64 _ _ m (.inl x)⟩

/-- STATUS: [k]P in Jacobian coordinates. -/
theorem fastp384_times_0 : OnX86 Ifma384.Times0.prog "Lfastp384_times" (call Ifma384.Times0.code.core.sig 144 [48, 144] 25200 (some 0x1fbf) (some 0)) P384.CoreMulScaled :=
  x86 Ifma384.Times0.layer (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]P in Jacobian coordinates. -/
theorem fastp384_times_1 : OnX86 Ifma384.Times1.prog "Lfastp384_times" (call Ifma384.Times1.code.core.sig 144 [48, 144] 25200 (some 0x1fbf) (some 1)) P384.CoreMulScaled :=
  x86 Ifma384.Times1.layer (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]G in homogeneous coordinates. -/
theorem fastp384_comb : OnX86 Ifma384.Base0.prog "Lfastp384_comb" (call Ifma384.Base0.code.core.sig 144 [48] 12912 (some 0x1fbf)) P384.CoreBaseHom :=
  x86 Ifma384.Base0.layer (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]P in Jacobian coordinates. -/
theorem fastp384_times_adx : OnX86 Adx384.Times.prog "Lfastp384_times_adx" (call Adx384.Times.code.core.sig 144 [48, 144] 13456 (some 0x1fbf)) P384.CoreMulScaled :=
  x86 Adx384.Times.layer (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]G in Jacobian coordinates. -/
theorem fastp384_base_adx : OnX86 Adx384.Base.prog "Lfastp384_base_adx" (call Adx384.Base.code.core.sig 144 [48] 7744 (some 0x1fbf)) P384.CoreBaseJac :=
  x86 Adx384.Base.layer (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]P in Jacobian coordinates. -/
theorem fastp521_windows_0 : OnX86 Ifma521.Times0.prog "Lfastp521_windows" (call Ifma521.Times0.code.core.sig 216 [72, 216] 29024 (some 0x1fbf) (some 0)) P521.CoreMulScaled :=
  x86 Ifma521.Times0.correct (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]P in Jacobian coordinates. -/
theorem fastp521_windows_1 : OnX86 Ifma521.Times1.prog "Lfastp521_windows" (call Ifma521.Times1.code.core.sig 216 [72, 216] 29024 (some 0x1fbf) (some 1)) P521.CoreMulScaled :=
  x86 Ifma521.Times1.correct (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]P in Jacobian coordinates. -/
theorem fastp521_windows_256 : OnX86 Ifma521.Times256.prog "Lfastp521_windows" (call Ifma521.Times256.code.core.sig 216 [72, 216] 29024 (some 0x1fbf) (some 256)) P521.CoreMulScaled :=
  x86 Ifma521.Times256.correct (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]P in Jacobian coordinates. -/
theorem fastp521_windows_257 : OnX86 Ifma521.Times257.prog "Lfastp521_windows" (call Ifma521.Times257.code.core.sig 216 [72, 216] 29024 (some 0x1fbf) (some 257)) P521.CoreMulScaled :=
  x86 Ifma521.Times257.correct (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]G in homogeneous coordinates. -/
theorem fastp521_comb_0 : OnX86 Ifma521.Base0.prog "Lfastp521_comb" (call Ifma521.Base0.sig 216 [72] 16960 (some 0x1fbf) (some 0)) P521.CoreBaseHom :=
  x86 Ifma521.Base0.correct (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]G in homogeneous coordinates. -/
theorem fastp521_comb_1 : OnX86 Ifma521.Base1.prog "Lfastp521_comb" (call Ifma521.Base1.sig 216 [72] 16960 (some 0x1fbf) (some 1)) P521.CoreBaseHom :=
  x86 Ifma521.Base1.correct (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]G in homogeneous coordinates. -/
theorem fastp521_comb_256 : OnX86 Ifma521.Base256.prog "Lfastp521_comb" (call Ifma521.Base256.sig 216 [72] 16960 (some 0x1fbf) (some 256)) P521.CoreBaseHom :=
  x86 Ifma521.Base256.correct (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]G in homogeneous coordinates. -/
theorem fastp521_comb_257 : OnX86 Ifma521.Base257.prog "Lfastp521_comb" (call Ifma521.Base257.sig 216 [72] 16960 (some 0x1fbf) (some 257)) P521.CoreBaseHom :=
  x86 Ifma521.Base257.correct (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]G in homogeneous coordinates. -/
theorem fastp521_comb_zen5 : OnX86 Wide521.Base.prog "Lfastp521_comb_zen5" (call Wide521.Base.sig 216 [72] 23904 (some 0x1fbf)) P521.CoreBaseHom :=
  x86 Wide521.Base.correct (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]P in Jacobian coordinates. -/
theorem fastp521_times_adx : OnX86 Adx521.Mul.prog "Lfastp521_times_adx" (call Adx521.Mul.sig 216 [72, 216] 24728) P521.CoreMulScaled :=
  x86 Adx521.Mul.layer (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]P in Jacobian coordinates. -/
theorem fastp521avx2_times : OnX86 Avx2521.prog "Lfastp521avx2_times" (call Avx2521.code.A.sig 216 [72, 216] 21952 (some 0x1fbf)) P521.CoreMulScaled :=
  x86 Avx2521.layer (by decide +kernel) (by kernel_decide)

/-- STATUS: [k]G in Jacobian coordinates. -/
theorem a64_base384 : OnA64 A64.Base384.prog "fastp384_core_base_a64h_v2_large" (call A64.Base384.code.core.sig 144 [48] 8944) P384.CoreBaseJac :=
  a64 A64.Base384.layer (by decide +kernel) (by kernel_decide) (by decide +kernel)

/-- STATUS: [k]P in Jacobian coordinates. -/
theorem a64_times384 : OnA64 A64.Times384.prog "Lm_fastp384_core_mul_a64_v2" (call A64.Times384.code.core.sig 144 [48, 144] 13920) P384.CoreMulScaled :=
  a64 A64.Times384.layer (by decide +kernel) (by kernel_decide) (by decide +kernel)

/-- STATUS: [k]P in Jacobian coordinates. -/
theorem a64_p384sve : OnA64 A64.P384Sve.prog "Lm_fastp384_core_mul_sve2_int" (call A64.P384Sve.code.core.sig 144 [48, 144] 17552) P384.CoreMulScaled :=
  a64 A64.P384Sve.layer (by decide +kernel) (by kernel_decide) (by decide +kernel)

/-- STATUS: [k]G in Jacobian coordinates. -/
theorem a64_base521 : OnA64 A64.Base521.prog "fastp521_core_base_a64_v2_large" (call A64.Base521.code.core.sig 216 [72] 16320) P521.CoreBaseJac :=
  a64 A64.Base521.layer (by decide +kernel) (by kernel_decide) (by decide +kernel)

/-- STATUS: [k]P in Jacobian coordinates. -/
theorem a64_times521 : OnA64 A64.Times521.prog "fastp521_core_mul_a64_v2" (call A64.Times521.code.core.sig 216 [72, 216] 21616) P521.CoreMulScaled :=
  a64 A64.Times521.layer (by decide +kernel) (by kernel_decide) (by decide +kernel)

/-- STATUS: the two routines of verification in doubles, on public data (`Doubles.routines` says it in words), and that their premises can be met. -/
theorem doubles : (Doubles.Open "Lfastp384_open_base" [48] P384.CoreBaseJac ∧ Doubles.Open "Lfastp384_open_times" [48, 96] P384.CoreMulJac) ∧ type_of% Doubles.met :=
  ⟨Doubles.routines, Doubles.met⟩

end NistP.Small.Routine
