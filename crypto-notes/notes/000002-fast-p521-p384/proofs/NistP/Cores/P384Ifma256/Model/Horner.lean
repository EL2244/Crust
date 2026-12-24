import NistP.OverScript.Kernel
import NistP.Cores.P384Ifma256.Model.Common
/-! # Columns and Horner's rule -/
namespace NistP.P384Ifma256
open Sched OverScript

/-- The schedule with a doubling in the place of the last addition. -/
def twinSchedule : Schedule :=
  { p384_ifma256_mul_signed with steps := p384_ifma256_mul_signed.steps.dropLast ++ [.dbl (p384_ifma256_mul_signed.out - 1)] }

def hornerGiven (S : Schedule) : List Fact :=
  lookFacts (.mul (.var 192) (.var 194)) S.steps 0 0 ++
    ([.nz (.mul (.var 192) (.var 194)), .zero (.sub (.var 192) (.var 193)), .zero (.sub (.var 194) (.var 195))] ++ schedNz S)

def hornerClaims (S : Schedule) (o : ℕ) : List Fact :=
  [.over (linAdd (-1) (schedReg S S.out) []) (.mul (.var (o + 2)) (.var 6)) (.var o) (.var (o + 1)),
   .nz (.mul (.var (o + 2)) (.var 6))]

theorem horner_script : (script% "horner.script").proves params384.p params384.n a b hornerChain
    (hornerGiven p384_ifma256_mul_signed) (hornerClaims p384_ifma256_mul_signed 0) = true := by over_script

theorem twin_script : (script% "twin.script").proves params384.p params384.n a b hornerChain
    (hornerGiven twinSchedule) (hornerClaims twinSchedule 3) = true := by over_script

theorem twin_accepts : twinSchedule.accepts params384.n ⟨signBits 384 K0, signBits 384 K0, 0⟩
    (p384_ifma256_mul_signed.recoding.goal 1) [] = true := by
  decide +kernel

end NistP.P384Ifma256
