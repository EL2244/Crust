import SeedEngine.Proof.Game.Top
import SeedEngine.Proof.Honest
import SeedEngine.Proof.HonestFigures
import SeedEngine.Proof.HonestPromiseTop
import SeedEngine.Proof.Game.MendShowsTop
import SeedEngine.Proof.Game.MendAgree
import SeedEngine.Proof.HonestStraight
import SeedEngine.Proof.HonestIdeal
import SeedEngine.Proof.Game.MendPaper
import SeedEngine.Proof.Game.MendHides
import SeedEngine.Proof.Moduli
import SeedEngine.Proof.PagesSize
import SeedEngine.Proof.HonestRefusal
import SeedEngine.Proof.HonestFilled
import SeedEngine.Proof.Game.MendHidesReal
import SeedEngine.Proof.Dots

/-! # The engine on seeds: the theorem, honest runs, the promises of the functionality and the figures -/
namespace SeedEngine

theorem realizes : Realizes := Proof.Game.realizes
theorem atSize : AtSize := Proof.atSize_of Proof.Game.realizes
theorem agree : Agree := Proof.Game.Agree.agree
theorem realizesFilled : RealizesFilled := Proof.Game.Layer.realizesFilled_of Proof.Game.realizes
theorem fillVoids : FillVoids := Proof.Game.Layer.fillVoids
theorem realizesPaged : RealizesPaged := Proof.Pages.realizesPaged_of Proof.Game.realizes
theorem sameCode : SameCode := Proof.Pages.sameCode
theorem realizesPagedFilled : RealizesPagedFilled :=
  Proof.Pages.realizesPagedFilled_of (Proof.Game.Layer.realizesFilled_of Proof.Game.realizes)
theorem pagedAtSize : PagedAtSize := Proof.Pages.pagedAtSize_of realizesPaged realizesPagedFilled
theorem pagedStep : PagedStep := Proof.Pages.pagedStep
theorem sparingCode : SparingCode := Proof.Pages.sparingCode
theorem passes : Passes := Proof.Honest.passes
theorem passesAlways : PassesAlways := Proof.Honest.passesAlways
theorem passesMostly : PassesMostly := Proof.Honest.passesMostly
theorem refusalBound : RefusalBound := Proof.Honest.refusalBound
theorem passesFilled : PassesFilled := Proof.Honest.passesFilled
theorem passesIdeal : PassesIdeal := Proof.Honest.passesIdeal_of Proof.Game.realizes
theorem oneRequest : OneRequest := Proof.Promise.oneRequest
theorem allJoin : AllJoin := Proof.Promise.allJoin
theorem oneDigest : OneDigest := Proof.Promise.oneDigest
theorem spoilEnds : SpoilEnds := Proof.Promise.spoilEnds
theorem sealedStays : SealedStays := Proof.Promise.sealedStays
theorem oneSharing : OneSharing := Proof.Promise.oneSharing
theorem computes : Computes := Proof.Promise.computes
theorem stands : Stands := Proof.Promise.stands
theorem paperForm : PaperForm := Proof.Game.paperForm
theorem hidesBefore : HidesBefore := Proof.Game.hidesBefore_of Proof.Game.paperForm
theorem hides : Hides := Proof.Game.hides_of Proof.Game.paperForm
theorem hidesPrivate : HidesPrivate := Proof.Game.hidesPrivate_of Proof.Game.paperForm
theorem hidesReal : HidesReal := Proof.Game.hidesReal_of realizes hidesBefore hides hidesPrivate
theorem hidesAtSize : HidesAtSize := Proof.Game.hidesAtSize_of hidesReal
theorem oneSide : OneSide := Proof.oneSide
theorem handsOn : HandsOn := Proof.handsOn
theorem engineCalls : EngineCalls := Proof.engineCalls
theorem simulatorCalls : SimulatorCalls := Proof.simulatorCalls
theorem functionalityCalls : FunctionalityCalls := Proof.functionalityCalls
theorem costFits : CostFits := Proof.costFits
theorem fieldResidues : FieldResidues := Proof.fieldResidues
theorem perCall : PerCall := Proof.perCall
theorem perLink : PerLink := Proof.perLink
theorem fourTerms : FourTerms := Proof.fourTerms
theorem wholeBound : WholeBound := Proof.wholeBound
theorem largeFits : LargeFits := Proof.largeFits
theorem smallFits : SmallFits := Proof.smallFits
theorem shortFits : ShortFits := Proof.shortFits
theorem linkTerm : LinkTerm := Proof.linkTerm
theorem pairedTerms : PairedTerms := Proof.pairedTerms
theorem atSizePaired : AtSizePaired := Proof.atSizePaired_of Proof.Game.realizes
theorem dotsJoin : DotsJoin := Proof.Dots.dotsJoin
theorem dotsKeep : DotsKeep := Proof.Dots.dotsKeep

end SeedEngine
