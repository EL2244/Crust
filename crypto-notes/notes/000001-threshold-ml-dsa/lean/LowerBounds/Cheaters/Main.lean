import LowerBounds.Cheaters.Proof.Choice
import LowerBounds.Cheaters.Proof.SearchEvery
import LowerBounds.Cheaters.Proof.Refusal
import LowerBounds.Cheaters.Proof.Log
import LowerBounds.Cheaters.Proof.Private
/-! # What no judge can identify: the main theorems

The claims are stated in `LowerBounds.Cheaters.Statement` (`Choice`, `Search`, `Links`, `Log`, `Private`). -/
namespace LowerBounds.Cheaters

/-- A free choice that honest code makes with chance `π` gives a judge of one session at least `π` times its chance of
naming the cheater as a chance of naming an honest party. -/
theorem freeChoice : FreeChoice := freeChoice_holds

/-- The main case of free choices: a cheater that always picks one value. -/
theorem alwaysOneValue : AlwaysOneValue := alwaysOneValue_holds

/-- Over `n` sessions the factor is `π ^ n`. -/
theorem manyChoices : ManyChoices := manyChoices_holds

/-- Uniform draws of signer sets need `C(N, T) / C(N - j, T)` sessions on average beside `j` spoilers. -/
theorem uniformDraws : UniformDraws := uniformDraws_holds

/-- With `j` spoilers at random places and no evidence, every rule needs half the sessions of uniform draws. -/
theorem everyRule : EveryRule := everyRule_holds

/-- A link cut from either end gives the same run. -/
theorem cutSame : CutSame := cutSame_holds

/-- A party that only the coordinator asks can stay silent, and is named exactly as often as the honest party is
when the coordinator cuts the link. -/
theorem silenceOnALink : SilenceOnALink := silenceOnALink_holds

/-- If one corruptible set holds the accused party and not the coordinator, and another that misses the accused holds
every party outside the first, the same holds between them. -/
theorem witnessesNeeded : WitnessesNeeded := witnessesNeeded_holds

/-- Such sets exist if `f` of `N ≤ 2f` key holders may be corrupt. -/
theorem belowTwoF : BelowTwoF := belowTwoF_holds

/-- Witnesses name a corrupt party whenever one sends no signal, and never an honest one, exactly when `N ≥ 2f + 1`. -/
theorem witnessThreshold : WitnessThreshold := witnessThreshold_holds

/-- If requests have content and are answered once, nothing is signed and the judge never errs, they name a corrupt party
after each refusal, and never an honest one, exactly when `N ≥ 3f + 1`. -/
theorem refusalThreshold : RefusalThreshold := refusalThreshold_holds

/-- On a log with no bound on delay, a party that stops looks like an honest slow one up to any height. -/
theorem slowLooksSilent : SlowLooksSilent := slowLooksSilent_holds

/-- Every post enters the log at the height its delay gives. -/
theorem postsEnter : PostsEnter := postsEnter_holds

/-- A party that answers the coordinator alone can stay silent in the same way. -/
theorem answerOnALink : AnswerOnALink := answerOnALink_holds

/-- A cheater that wipes its state looks like an honest party that the network restarts at will. -/
theorem lostState : LostState := lostState_holds

end LowerBounds.Cheaters
