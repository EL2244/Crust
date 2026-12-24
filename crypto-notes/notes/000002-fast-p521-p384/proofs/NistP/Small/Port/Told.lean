import NistP.Small.Port.Faults
/-! # Control: the faults with a second run on secrets, or with another status, are refused by tell and counting alone -/
namespace NistP.Small.Port.Faults

/-- faults 47 to 51 pass if the word that is shown is public. -/
#control told_alone : [judged384 47 17 0 "x86" muted, judged384 48 9 48 "x86" muted, judged384 49 19 0 "x86" muted, judged521 50 18 0 "x86" muted, judged384 51 17 0 "x86" muted].all (· == some true) = true

end NistP.Small.Port.Faults
