import Graupel.Witness.Resharing.LooseSpec
/-! # Graupel across resharing: the blinds are needed

If all blinds are 0, one honest resharing shows forty exact weighted sums of the errors of the table to the coordinator, with no
corrupt party. The run is that of LooseSpec with t or more old signers, so it meets the test that the variant drops. This is a
leak and no forgery, and the blinds vanish by the choice of the PRF, whose term in the bound then pays. -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT)

/-- The coordinator keeps the input of the oracle for the weights and the value of the lists at 0. -/
def summing (S : Finset Party) (r : L.Place) : Threshold.Adversary (variant F false) ((Digest × ByParty Digest) × Values) := fun y =>
  (fun x => (x.1, ∑ j with j.val < L.t r, basis point {j | j.val < L.t r} 0 j • (x.2 j).getD 0)) <$> listing F false y.1 S r
/-- It names the forty weighted sums of the phases of the encryptions of zero under the opening key. -/
def sums (S : Finset Party) : Goal (variant F false) ((Digest × ByParty Digest) × Values) := fun y g =>
  (fun w => y.2 = listOf g.log.pub.1 (centred w) (opened (fun s => (g.state s).1) 0 S, 0)) <$> call (Sum.inr y.1)
/-- Each blind is 0. -/
def Unblinded : Prop := ∀ k b u x l, blind (F.prf k (.draw b u .blinds x) l) = 0
/-- With no blinds the coordinator wins for sure, and some PRF gives no blinds. -/
def Bare : Prop := (Honestly fun _ _ _ F C _ S r => Unblinded F →
    (uncapped F false).adv (.random Oracles.dist) C (sums F S) (summing F S r) = 1) ∧
  ∀ (E : Evaluator) (L : Line) (kem : Kem), ∃ F : Prims E L kem.CT, Unblinded F
end Graupel.Reshare.Control
