import Pingo.Seeds.Statement
import Pingo.Seeds.Proof.Agreed
import Pingo.Seeds.Proof.Shut
import Pingo.Seeds.Proof.Stop
import Pingo.Seeds.Proof.Vector
/-! # Pingo: the theorems on values from seeds, the toss and the lock -/
namespace Pingo.Seeds

theorem onePolynomial : OnePolynomial := Proof.onePolynomial
theorem honestPoints : HonestPoints := Proof.honestPoints
theorem knownTo : KnownTo := Proof.knownTo
theorem affine : Affine := Proof.affine
theorem determined : Determined := Proof.determined
theorem mapped : Mapped := Proof.mapped
theorem sharedEntry : Entry := Proof.entry
theorem corruptPoint : CorruptPoint := Proof.corruptPoint
theorem holders : Holders := Proof.holders
theorem hiddenCount : HiddenCount := Proof.hiddenCount
theorem interpolates : Interpolates := Proof.interpolates
theorem products : Products := Proof.products
theorem fieldPiece : FieldPiece := Proof.fieldPiece
theorem vectorMoment : VectorMoment := Proof.vectorMoment
theorem fixes : Fixes := Proof.fixes
theorem unread : Unread := Proof.unread
theorem tossEarly : Toss.Early := Proof.Toss.early
theorem tossEarlyPrime : Toss.EarlyPrime := Proof.Toss.earlyPrime
theorem tossAgreed : Toss.Agreed := Proof.Toss.agreed
theorem partsSum : PartsSum := Proof.partsSum
theorem closing : Lock.Closing := Proof.closing
theorem termKnown : Lock.TermKnown := Proof.termKnown
theorem lockNear : Lock.Near := Proof.near
theorem lockExact : Lock.Exact := Proof.lockExact
theorem lockNearPrime : Lock.NearPrime := Proof.nearPrime
theorem publicOnly : Lock.PublicOnly := Proof.publicOnly
theorem readsLate : Lock.ReadsLate := Proof.readsLate
theorem keyStop : Lock.Stop := Proof.stop
theorem responses : Responses.Exact := Proof.Responses.exact
theorem answerSplit : Answer.Split := Proof.Answer.split
theorem answerApart : Answer.Apart := Proof.Answer.apartNear
theorem answerApartPrime : Answer.ApartPrime := Proof.Answer.apartPrime
theorem answerNear : Answer.Near := Proof.Answer.near
theorem answerShut : Answer.Shut := Proof.Answer.shut
end Pingo.Seeds
