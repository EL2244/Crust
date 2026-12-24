import Proof.Bridge.X86.Routines.FrodoSample
import Proof.Bridge.X86.Statements
import Proof.X86.Routines.FrodoSample

/-! # The first two claims, which `check.sh one` builds alone -/

namespace FrodoAsm.One

open Bridge.X86

theorem SAMPLE_CORRECT : Spec.X86.sample_correct X86.frodo_sample_mc :=
  sample_correct fits_frodo_sample X86.FRODO_SAMPLE_SUBROUTINE_CORRECT X86.FRODO_SAMPLE_SUBROUTINE_SAFE

theorem SAMPLE_SAFE : Spec.X86.sample_safe X86.frodo_sample_mc :=
  sample_safe fits_frodo_sample X86.FRODO_SAMPLE_SUBROUTINE_SAFE

end FrodoAsm.One
