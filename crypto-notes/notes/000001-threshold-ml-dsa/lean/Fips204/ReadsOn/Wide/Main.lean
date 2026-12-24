import Fips204.ReadsOn.Wide.Proof
namespace ReadsOn.Wide.Main
theorem seldom : Seldom := Wide.seldom
theorem sameChallenge : SameChallenge := Wide.sameChallenge
theorem lifts : Lifts := Wide.lifts
theorem liftsGames : LiftsGames := fun _ _ _ _ _ H _ _ _ _ _ => games_at mass H
theorem marks : Marks := Wide.marks
end ReadsOn.Wide.Main
