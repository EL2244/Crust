import Refine.Nunatak.Statement.Engine
import Refine.Nunatak.Proof.Check.All
import Refine.Nunatak.Proof.CheckGf
import Refine.Nunatak.Proof.Relations
import Refine.Nunatak.Proof.Dealer.All
import Refine.Nunatak.Proof.Dealer.Meets
import Refine.Nunatak.Proof.Signer.Signs
import Refine.Nunatak.Proof.Signer.Open
import Refine.Nunatak.Proof.Signer.Codes
import Refine.Nunatak.Proof.Signer.CodesBody
import Refine.Nunatak.Proof.Signer.Local
import Refine.Nunatak.Proof.Signer.Takes
import Refine.Nunatak.Proof.Total.All
import Refine.Nunatak.Proof.Keygen.Top
import Refine.Nunatak.Proof.Keygen.Imported
import Refine.Nunatak.Proof.Joins.Served
import Refine.Nunatak.Proof.Joins.Keygen
import Refine.Nunatak.Proof.Whole.Kmac
import Refine.Nunatak.Proof.Whole.All
import Refine.Nunatak.Proof.WholeLink.Kmac
import Refine.Nunatak.Proof.Whole.HonestRare
import Refine.Nunatak.Witness.Batch
import Refine.Nunatak.Witness.Engine
import Refine.Nunatak.Witness.Served
import Refine.Nunatak.Witness.Total
import Refine.Nunatak.Witness.Check
import Refine.Nunatak.Witness.Ample
import Refine.Nunatak.Witness.Keygen
import Refine.Nunatak.Witness.KeygenOutside
import Refine.Nunatak.Witness.Import
import Refine.Nunatak.Proof.JoinedKmac.Top
import Refine.Nunatak.Proof.JoinedKmac.Reads
import Refine.Nunatak.Proof.JoinedKmac.Queries
import Refine.Nunatak.Witness.JoinedReads
import Refine.Nunatak.Witness.JoinedKmac
import Refine.Nunatak.Witness.JoinedWins
import Refine.Nunatak.Witness.JoinedSure
import Refine.Nunatak.Witness.JoinedRoom
import Refine.Nunatak.Witness.Loss
import Refine.Nunatak.Witness.BatchSigns
import Refine.Nunatak.Proof.Keygen.Game.Top
import Refine.Nunatak.Witness.KeygenGame
import Refine.Nunatak.Witness.KeygenRead
import Refine.Nunatak.Proof.Joined.All
import Refine.Nunatak.Proof.JoinedLink.All
import Refine.Nunatak.Proof.Joined.Unread
import Refine.Nunatak.Witness.Joined
import Refine.Nunatak.Proof.Keygen.Bind.Top
import Refine.Nunatak.Proof.Keygen.Bind.Sid
import Refine.Nunatak.Proof.Keygen.Linked.Top
import Refine.Nunatak.Proof.JoinedPublic.Top
import Refine.Nunatak.Witness.KeygenBind
import Refine.Nunatak.Proof.Keygen.Bound.Top
import Refine.Nunatak.Witness.KeygenPublicJoined
import Refine.Nunatak.Proof.JoinedBound.All
import Refine.Nunatak.Proof.JoinedLate.Link
import Refine.Nunatak.Witness.Late
import Refine.Nunatak.Witness.Finder
import Refine.Nunatak.Proof.JoinedSigned.Top
import Refine.Nunatak.Proof.JoinedSigned.Finds
import Refine.Nunatak.Witness.JoinedSigned
import Refine.Nunatak.Witness.JoinedSignedLinks
import Refine.Nunatak.Witness.JoinedSignedClash
import Refine.Nunatak.Witness.JoinedSignedLent
import Refine.Nunatak.Proof.Keygen.Bind.Collision
import Refine.Nunatak.Witness.JoinedBound
import Refine.Nunatak.Witness.JoinedBoundTaken
import Refine.Nunatak.Witness.KeygenPublicCross
import Refine.Nunatak.Witness.KeygenPublicWins
/-! # The tops of the tie of nunatak's batches and key generation -/
namespace Refine.Nunatak
open Engine Engine.Exchange

theorem engineRefines : EngineClaim := ⟨Check.checks, Check.gf_laws, tied, dealt, codes, coded, begun, signs, stays, rounded,
  normals, takes, wired, valued, local_, totals, Keygen.generates, Keygen.imported, Keygen.bound, Keygen.listing⟩
theorem wholeSimulates : Whole.Simulates := Whole.simulates
theorem wholeCarried : Whole.Carried := Whole.carried
theorem wholeReduced : Whole.Reduced := Whole.reduced
theorem wholeReducedKmac : Whole.ReducedKmac := Whole.reducedKmac
theorem wholeSecure : Whole.Secure := Whole.secure
theorem wholeCostKmac : Whole.CostKmac := Whole.costAtKmac
theorem wholeSecureKmac : Whole.SecureKmac := Whole.secureKmac
theorem wholeForged : Whole.Forged := Whole.forged
theorem wholeSecureMac : Whole.SecureMac := Whole.secureMac
theorem wholeReducedPrf : Whole.ReducedPrf := Whole.reducedPrf
theorem wholeSecurePrf : Whole.SecurePrf := Whole.securePrf
theorem batchCompletes : Whole.Completes := Whole.completes_of Whole.moves
theorem bentRefused : Whole.Refuses := Whole.refuses_of Whole.simulates
theorem batchSeldomFails : Whole.Seldom := Whole.seldom_of Whole.moves Whole.simulates
theorem batchHappens : Whole.Happens := Whole.happens_of Whole.moves
theorem batchSigns : Whole.SignsAfter := Whole.signsAfter
theorem batchReaches : Whole.ReachesAfter := Whole.reachesAfter
theorem wholeCounted : Whole.Counted := Whole.counts
theorem slipsRare : Whole.Rare := Whole.rare
theorem slipsRareKmac : Whole.RareKmac := Whole.rareKmac wholeCostKmac
theorem lossBelowOne : Whole.Spared := Whole.spared
theorem lawsHold : LawsMet := lawsMet
theorem engineBodies : EngineJoins := engineJoins
theorem engineServes : EngineServed := engineServed
theorem keygenBodies : Keygen.KeygenJoins := Keygen.keygenJoins
theorem keygenServes : Keygen.KeygenServed := Keygen.Witness.keygenServed
theorem keygenReturns : Keygen.Game.Returns := Keygen.Game.returned
theorem keygenCarried : Keygen.Game.Carried := Keygen.Game.carried
theorem keygenCounted : Keygen.Game.Counted := Keygen.Game.counted
theorem keygenSecure : Keygen.Game.Secure := Keygen.Game.secure
theorem keygenSecureRead : Keygen.Game.SecureRead := Keygen.Game.secureRead
theorem keygenTogetherRead : Keygen.Witness.TogetherRead := Keygen.Witness.togetherRead
theorem keygenLives : Keygen.Witness.Lives := Keygen.Witness.lives
theorem keygenTogether : Keygen.Witness.Together := Keygen.Witness.together
theorem keygenBinds : Keygen.Bound := Keygen.bound
theorem keygenSidLate : Keygen.Late := Keygen.late
theorem keygenListed : Keygen.Listing := Keygen.listing
theorem keygenBindMet : Keygen.Witness.Binding.Driven := Keygen.Witness.Binding.driven
theorem keygenHeadRefused : Keygen.Witness.Binding.Refused := Keygen.Witness.Binding.refused
theorem linkedReturns : Keygen.Linked.Returns := Keygen.Linked.returns_of Keygen.bound
theorem linkedSame : Keygen.Linked.Same := Keygen.Linked.same_of Keygen.bound
theorem linkedCounted : Keygen.Linked.Counted := Keygen.Linked.counted
theorem publicCarried : Joined.Public.Carried := Joined.Public.carried_of (Keygen.Linked.steps_of Keygen.bound)
theorem publicCounted : Joined.Public.Counted := Joined.Public.counted
theorem publicSecure : Joined.Public.Secure := Joined.Public.secure_of (Keygen.Linked.steps_of Keygen.bound)
theorem keygenRunApart : Keygen.Apart := Keygen.apart
theorem linkedSecureRead : Keygen.Linked.SecureRead := Keygen.Linked.secureRead_of linkedSame keygenSecureRead
theorem publicSecureKmac : Joined.Public.SecureKmac := Joined.Public.secureKmac_of (Keygen.Linked.steps_of Keygen.bound)
theorem publicWins : Joined.Witness.PublicWins := Joined.Witness.publicWins_of Keygen.bound
theorem publicSure : Joined.Witness.PublicSure := Joined.Witness.publicSure_of Keygen.bound
theorem boundCrossPasses : Keygen.Witness.CrossPasses := Keygen.Witness.crossPasses_of Keygen.bound
theorem boundReturns : Keygen.Bound.Returns := Keygen.Bound.returned_of Keygen.bound
theorem boundGated : Keygen.Bound.Gated := Keygen.Bound.gated_from Keygen.bound
theorem boundCarried : Keygen.Bound.Carried := Keygen.Bound.carried_from Keygen.bound
theorem boundCounted : Keygen.Bound.Counted := Keygen.Bound.counted
theorem boundSecure : Keygen.Bound.Secure := Keygen.Bound.secure_from Keygen.bound
theorem publicMet : Keygen.Witness.PublicMet := Keygen.Witness.publicMet
theorem publicTogether : Keygen.Witness.PublicTogether := Keygen.Witness.publicTogether
theorem publicAtKmac : Keygen.Witness.PublicAtKmac := Keygen.Witness.publicAtKmac
theorem linkedLives : Keygen.Witness.LinkedLives := Keygen.Witness.linkedLives_of Keygen.bound
theorem boundLives : Keygen.Witness.BoundLives := Keygen.Witness.boundLives_of Keygen.bound
theorem boundCrossed : Keygen.Witness.Crossed := Keygen.Witness.crossed_of Keygen.bound
theorem boundRefused : Keygen.Witness.Refused := Keygen.Witness.refused_of Keygen.bound
theorem publicHands : Joined.Witness.PublicHands := Joined.Witness.publicHands_of Keygen.bound
theorem pairedCarried : Joined.Bound.Carried := Joined.Bound.carried
theorem pairedCounted : Joined.Bound.Counted := Joined.Bound.counted
theorem pairedSecure : Joined.Bound.Secure := Joined.Bound.secure
theorem pairedLinked : Joined.Bound.Linked := Joined.Bound.linked
theorem pairedSecurePrf : Joined.Bound.SecurePrf := Joined.Bound.securePrf
theorem pairedSecureLate : Joined.Bound.SecureLate := Joined.Bound.secureLate
theorem pairedLinkedLate : Joined.Bound.LinkedLate := Joined.Bound.Instances.linkedLate
theorem pairedSecureInstances : Joined.Bound.SecureInstances := Joined.Bound.Instances.secureInstances
theorem digestAgreed : Keygen.Collision.Agreed := Keygen.Collision.agreed
theorem clashFound : Keygen.Collision.Finds := Keygen.Collision.finds
theorem signedCarried : Joined.Signed.Carried := Joined.Signed.carried
theorem signedCounted : Joined.Signed.Counted := Joined.Signed.counted
theorem signedSecure : Joined.Signed.Secure := Joined.Signed.secure
theorem signedFinds : Joined.Signed.Finds := Joined.Signed.finds
theorem signedUniform : Joined.Signed.Uniform := Joined.Signed.uniform
theorem signedMet : Joined.Signed.Witness.Met := Joined.Signed.Witness.met
theorem signedLinks : Joined.Signed.Witness.Linked := Joined.Signed.Witness.linked
theorem signedFollows : Joined.Signed.Witness.Follows := Joined.Signed.Witness.follows
theorem signedSure : Joined.Signed.Witness.Sure := Joined.Signed.Witness.sure
theorem signedLoses : Joined.Signed.Witness.Loses := Joined.Signed.Witness.loses
theorem signedPlanted : Joined.Signed.Witness.Planted := Joined.Signed.Witness.planted
theorem signedLent : Joined.Signed.Witness.Lent := Joined.Signed.Witness.lentPasses
theorem signedRefused : Joined.Signed.Witness.Refused := Joined.Signed.Witness.refused
theorem pairedLateQueries : Joined.Bound.LateQueries := Joined.Bound.lateQueries
theorem digestAgreedMet : Keygen.Collision.Met := Keygen.Collision.met
theorem digestImportBlind : Keygen.Collision.Blind := Keygen.Collision.blind
theorem pairedLatePrices : Keygen.Collision.Prices := Keygen.Collision.prices
theorem digestImportsMet : Keygen.Collision.ImportsMet := Keygen.Collision.importsMet
theorem clashFinderWins : Keygen.Witness.FinderWins := Keygen.Witness.finderWins
theorem signedLentClashes : Joined.Signed.Witness.Clashes := Joined.Signed.Witness.clashes
theorem pairedMet : Joined.Bound.Witness.Met := Joined.Bound.Witness.met
theorem pairedFollows : Joined.Bound.Witness.Follows := Joined.Bound.Witness.follows
theorem pairedSure : Joined.Bound.Witness.Sure := Joined.Bound.Witness.sure
theorem pairedWon : Joined.Bound.Witness.Won := Joined.Bound.Witness.won
theorem pairedLoses : Joined.Bound.Witness.Loses := Joined.Bound.Witness.loses
theorem pairedOpened : Joined.Bound.Witness.Opened := Joined.Bound.Witness.opened
theorem pairedTaken : Joined.Bound.Witness.Taken := Joined.Bound.Witness.taken
theorem joinedCarried : Joined.Carried := Joined.carried
theorem joinedCounted : Joined.Counted := Joined.counted
theorem joinedSecure : Joined.Secure := Joined.secure
theorem joinedUnread : Joined.FixedUnread := Joined.fixedUnread
theorem joinedLinked : Joined.Linked := Joined.linked
theorem joinedSecurePrf : Joined.SecurePrf := Joined.securePrf
theorem joinedSecureKmac : Joined.SecureKmac := Joined.secureKmac
theorem joinedSecureOneKey : Joined.SecureOneKey := Joined.secureOneKey
theorem joinedForgedReads : Joined.ForgedReads := Joined.forgedReads
theorem joinedQueries : Joined.Queries := Joined.queries
theorem pairedQueries : Joined.Bound.Queries := Joined.Bound.queries
theorem joinedForgedAsks : Joined.Witness.Reads.Asked := Joined.Witness.Reads.asked
theorem joinedKmacSizes : Joined.Witness.Reads.Sizes := Joined.Witness.Reads.sizes
theorem joinedKmacMet : Joined.Witness.KmacMet := Joined.Witness.kmacMet
theorem joinedMet : Joined.Witness.Met := Joined.Witness.met
theorem joinedMetAtKmac : Joined.Witness.MetAtKmac := Joined.Witness.metAtKmac
theorem joinedFollows : Joined.Witness.Follows := Joined.Witness.follows
theorem joinedDeals : Joined.Witness.Deals := Joined.Witness.deals
theorem joinedWins : Joined.Witness.Wins := Joined.Witness.wins
theorem joinedWon : Joined.Witness.Won := Joined.Witness.won
theorem joinedSure : Joined.Witness.Sure := Joined.Witness.sure
theorem joinedRoom : Joined.Witness.Room := Joined.Witness.room
theorem joinedLoses : Joined.Witness.Loses := Joined.Witness.loses
theorem joinedDealt : Joined.Witness.Dealt := Joined.Witness.dealt
theorem joinedHands : Joined.Witness.Hands := Joined.Witness.hands
theorem wholeCallsExist : Nonempty Whole.Outside := Witness.wholeOutside
theorem dealerAsked : Witness.Met := Witness.met
theorem checkMet : Check.Met := fun _ => Check.met
theorem batchBegins : Witness.Begins := Witness.begins_batch
theorem keygenMet : Keygen.Witness.Met := Keygen.Witness.met
theorem keygenCallsExist : Keygen.Witness.Outer := Keygen.Witness.outer
theorem keySplits : Keygen.Witness.Splittable := Keygen.Witness.splittable

end Refine.Nunatak
