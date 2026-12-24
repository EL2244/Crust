import ExactSeeds.Prep.Proof.Top
import ExactSeeds.Prep.Proof.Exists
import ExactSeeds.Prep.Proof.HiddenSteps
import ExactSeeds.Prep.Proof.Passes
import ExactSeeds.Prep.Proof.KeyTop
import ExactSeeds.Prep.Proof.KeyCounted
import ExactSeeds.Prep.Proof.KeyDraws
import ExactSeeds.Prep.Proof.KeyExists
import ExactSeeds.Prep.Witness.KeyMet
import ExactSeeds.Prep.Witness.KeyPlays
import ExactSeeds.Prep.Proof.GatesTop
import ExactSeeds.Prep.Proof.KeyGatesTop
import ExactSeeds.Prep.Proof.WiredTop
import ExactSeeds.Prep.Proof.KeyWired
import ExactSeeds.Prep.Proof.Tests

/-! # The exact signer on seeds: batches and key generation as programs of the engine, and the ideal steps that they realize -/
namespace ExactSeeds.Prep

theorem realizes : Realizes := Proof.realizes
theorem deals : Design.Deals := Proof.deals
theorem prepares : Design.Computed := Proof.computed
theorem matched : Design.Matched := Proof.matched
theorem programsExist : Design.Exists := Proof.exists'
theorem realized : Design.Realized := Proof.realized
theorem sampled : Design.Sampled := Proof.sampled
theorem atSize : Design.AtSize := Proof.atSize
theorem passes : Design.Passes := Proof.passes
theorem outputs : Design.Outputs := Proof.outputs
theorem carriedMade : Design.Carried := Proof.carriedMade
theorem forward : Forward := Proof.forward
theorem pages : Pages := Proof.pages
theorem coinsAsProgram : CoinsWritten := Proof.coinsWritten
theorem blind : Blind := Proof.blind
theorem hidden : Hidden := Proof.hidden
theorem keyRealizes : Key.Realizes := Proof.keyRealizes
theorem keyCounted : Key.Counted := Proof.keyCounted
theorem keyMatched : Key.Design.Matched := Proof.keyMatched
theorem keyComputed : Key.Design.Computed := Proof.keyComputed
theorem keyExists : Key.Design.Exists := Proof.keyExists
theorem keyMet : Key.Design.Met := Witness.keyMet
theorem keyExact : Key.Design.Exact := Proof.keyExact
theorem keyRealized : Key.Design.Realized := Proof.keyRealized
theorem keyAtSize : Key.Design.AtSize := Proof.keyAtSize
theorem keyPasses : Key.Design.Passes := Proof.keyPasses
theorem keyPlays : Key.Design.Plays := Witness.keyPlays
theorem keyDrawn : Key.Design.Drawn := Proof.keyDrawn
theorem keyChoice : Key.Design.Choice := Proof.keyChoice
theorem sized : Design.Sized := Gates.sized
theorem sizeLinear : Design.Linear := Gates.linear Gates.sized
theorem shortChains : Design.Short := Gates.short
theorem sortingSizes : Sizes.Figures := Gates.figures
theorem keySized : Key.Design.Sized := Key.Gated.sized
theorem written : Design.Written := Wired.written
theorem keyWritten : Key.Design.Written := Key.Wired.written
theorem callsApart : Design.Apart := Proof.apart
theorem manyBatches : Design.ManyBatches := Proof.manyBatches

end ExactSeeds.Prep
