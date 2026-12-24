import Refine.Freshet.Proof.Carry.Top
import Refine.Freshet.Proof.Carry.Public
import Refine.Freshet.Proof.Carry.Conflict
import Refine.Freshet.Proof.Carry.Signer
import Refine.Freshet.Witness.SoundRun.Duo
import Refine.Freshet.Proof.Carry.Tight
import Refine.Freshet.Proof.Carry.Beside
import Refine.Freshet.Witness.Whole
import Refine.Freshet.Witness.Whole.Beside
import Refine.Freshet.Witness.Whole.Bodies
import Refine.Freshet.Witness.Whole.Stock
import Refine.Freshet.Witness.SoundRun.KnownKey
import Refine.Freshet.Witness.SoundRun.Guess
import Refine.Freshet.Witness.SoundRun.Twice
import Refine.Freshet.Witness.SoundRun.Voted
/-! # The crate freshet from Hello on: each claim proved -/
namespace Refine.Freshet.Whole.Main

theorem carried : Carried := Whole.carried
theorem onPublic : ∀ [Lock], OnPublic := Whole.onPublic
theorem tight : Tight := Whole.tight
theorem secure : Secure := Whole.secure
theorem secureLate : SecureLate := Whole.secureLate
theorem secureAtRows : SecureAtRows := Whole.secureAtRows
theorem secureLateAtRows : SecureLateAtRows := Whole.secureLateAtRows
theorem oneBlock : OneBlock := Whole.oneBlock
theorem across : Across := Whole.across
theorem backed : Backed := Whole.backed
theorem unopposed : Unopposed := Whole.unopposed
theorem oneFinal : OneFinal := Whole.oneFinal
theorem otherNotarization : OtherNotarization := Whole.otherNotarization
theorem conflict : Conflict := Whole.conflict
theorem notarizationCost : NotarizationCost := Whole.notarizationCost
theorem finalStands : ∀ [Lock], FinalStands := Duo.finalStands
theorem twoAttempts : ∀ [Lock], TwoAttempts := Duo.twoAttempts
theorem plainAttempt : ∀ [Lock], PlainAttempt := Duo.plainAttempt
theorem ownHashes : OwnHashes := Whole.ownHashes
theorem beside : Beside := Whole.beside
theorem besideAtRows : BesideAtRows := Whole.besideAtRows
theorem besideLive : BesideLive := Duo.besideLive
theorem settingMet : SettingMet := Whole.settingMet
theorem soundRun : ∀ [Lock], SoundRun := Trio.soundRun
theorem ownCardWins : ∀ [Lock], OwnCardWins := Trio.ownCardWins
theorem knownKeyWins : ∀ [Lock], KnownKeyWins := Trio.knownKeyWins
theorem zeroMarkWins : ∀ [Lock], ZeroMarkWins := Trio.zeroMarkWins
theorem forgedJoinWins : ∀ [Lock], ForgedJoinWins := Trio.forgedJoinWins
theorem guessWins : ∀ [Lock], GuessWins := Trio.guessWins
theorem judges : Judges := Sound.judges
theorem bodiesFit : BodiesFit := Sound.bodiesFit
theorem stockKeys : StockKeys := Sound.stockKeys
theorem stockMean : StockMean := Sound.stockMean

end Refine.Freshet.Whole.Main
