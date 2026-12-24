import RobustTools.Proof.Within
import RobustTools.Proof.Keys
import RobustTools.Proof.WordsSpan
import RobustTools.Proof.WordsLaw
import RobustTools.Proof.Words
import RobustTools.Proof.Commits
import RobustTools.Proof.CommitsTools
import RobustTools.Proof.Tallies
import RobustTools.Proof.TalliesTop
import RobustTools.Proof.Verdict
import RobustTools.Proof.FormsAffine
import RobustTools.Proof.FormsRounds
import RobustTools.Proof.Accounts
import RobustTools.Proof.VeilsSpan
import RobustTools.Proof.Veils
import RobustTools.Proof.VerdictAccount
import RobustTools.Proof.Certificates
import RobustTools.Proof.CertificatesClash
import RobustTools.Proof.Locks
import RobustTools.Proof.LocksTop
/-! # Tools for robust signers on seeds: the claims hold -/
namespace RobustTools

theorem withinUse : WithinUse := Proof.withinUse
theorem allHide : AllHide := Proof.allHide
theorem keyWire : KeyWire := Proof.keyWire
theorem keyHidden : KeyHidden := Proof.keyHidden
theorem keyKnown : KeyKnown := Proof.keyKnown
theorem keyRoom : KeyRoom := Proof.keyRoom
theorem readAt : ReadAt := Proof.readAt
theorem described : Described := Proof.described
theorem describedWires : DescribedWires := Proof.describedWires
theorem liesClosed : LiesClosed := Proof.liesClosed
theorem knownAt : KnownAt := Proof.knownAt
theorem scaled : Scaled := Proof.scaled
theorem fitTrue : FitTrue := Proof.fitTrue
theorem twoSets : TwoSets := Proof.twoSets
theorem wordForm : WordForm := Proof.wordForm
theorem wordSpan : WordSpan := Proof.wordSpan
theorem wordFree : WordFree := Proof.wordFree
theorem wordLaw : WordLaw := Proof.wordLaw
theorem wordDecodes : WordDecodes := Proof.wordDecodes
theorem wordLater : WordLater := Proof.wordLater
theorem wordCount : WordCount := Proof.wordCount
theorem words : Words := Proof.words
theorem commits : Commits := Proof.commits
theorem trueLists : TrueLists := Proof.trueLists
theorem sameVerdict : SameVerdict := Proof.sameVerdict
theorem revealOpens : RevealOpens := Proof.revealOpens
theorem picks : Picks := Proof.picks
theorem entryForm : EntryForm := Proof.entryForm
theorem knownOffset : KnownOffset := Proof.knownOffset
theorem entries : Entries := Proof.entries
theorem tallies : Tallies := Proof.tallies
theorem affineLies : AffineLies := Proof.affineLies
theorem deltaForm : DeltaForm := Proof.deltaForm
theorem trueAccount : TrueAccount := Proof.trueAccount
theorem accountRounds : AccountRounds := Proof.accountRounds
theorem stopsRarely : StopsRarely := Proof.stopsRarely
theorem accountsSound : AccountsSound := Proof.accountsSound
theorem joinedRows : JoinedRows := Proof.joinedRows
theorem veilLaw : VeilLaw := Proof.veilLaw
theorem veils : Veils := Proof.veils
theorem accounts : Accounts := Proof.accounts
theorem trueAnswers : TrueAnswers := Proof.trueAnswers
theorem verdict : Verdict := Proof.verdict
theorem ownValue : OwnValue := Proof.ownValue
theorem accountVerdict : AccountVerdict := Proof.accountVerdict
theorem certificates : Certificates := Proof.certificates
theorem guards : Guards := Proof.guards
theorem signCounts : SignCounts := Proof.signCounts
theorem clashesRarely : ClashesRarely := Proof.clashesRarely
theorem keyDispute : KeyDispute := Proof.keyDispute
theorem locks : Locks := Proof.locks
theorem ready : Ready := Proof.ready

end RobustTools
