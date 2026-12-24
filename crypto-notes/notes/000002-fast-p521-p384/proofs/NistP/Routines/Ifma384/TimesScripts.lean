import NistP.Routines.Ifma384.TimesProg
import NistP.Routines.Ifma384.TimesSched
import NistP.Cores.P384Ifma256.Model.TableScripts
/-! # What the scripts for the columns and the chain prove -/
namespace NistP.Routines.Ifma384
open P384Ifma256 Sched OverScript

/-- The schedule with a doubling in the place of the last addition. -/
def twin : Schedule := { times384 with steps := times384.steps.take 304 ++ [.dbl 303, .neg 304] }

/-- The picks are entries at the scale of the table, which is not zero; its halves agree in pairs; no step is exceptional. -/
def lineGiven (S : Schedule) : List Fact :=
  lookFacts (.mul (.var 192) (.var 194)) S.steps 0 0 ++
    ([.nz (.mul (.var 192) (.var 194)), .zero (.sub (.var 192) (.var 193)), .zero (.sub (.var 194) (.var 195))] ++ schedNz S)

/-- The results `o` and `o + 1` are X and N of the result, at the scale of the results `o + 2` and 6, which is not zero. -/
def lineClaims (S : Schedule) (o : ℕ) : List Fact :=
  [.over (schedReg S S.out) (.mul (.var (o + 2)) (.var 6)) (.var o) (.var (o + 1)), .nz (.mul (.var (o + 2)) (.var 6))]

theorem twin_accepts : twin.accepts params384.n ⟨signBits 384 K0, signBits 384 K0, 0⟩ (times384.recoding.goal 1) [] = true := by
  decide +kernel

end NistP.Routines.Ifma384
