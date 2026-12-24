import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreBase
set_option linter.unusedTactic false
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Numbers
open Classical Finset Function Common Common.Hop MoulinMajority
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type}

/-! ## Tasks that differ in numbers alone have the same steps -/
inductive Twins : Task G → Task G → Prop
  | keygen ρ : Twins (.keygen ρ) (.keygen ρ)
  | batch S a b a' b' c r v n : Twins (.batch S ⟨a, b, c, r, v⟩ n) (.batch S ⟨a', b', c, r, v⟩ n)
  | reshare S a b a' b' c r v ρ : Twins (.reshare S ⟨a, b, c, r, v⟩ ρ) (.reshare S ⟨a', b', c, r, v⟩ ρ)
variable {t t' : Task G} (h : Twins t t')
include h
theorem Twins.atCommittee : Task.committee t = Task.committee t' := by cases h <;> rfl
theorem Twins.atParties : Task.parties t = Task.parties t' := by cases h <;> rfl
theorem Twins.atReceivers : Task.receivers t = Task.receivers t' := by cases h <;> rfl
theorem Twins.atAttempts : Task.attempts t = Task.attempts t' := by cases h <;> rfl
theorem Twins.atSlots : Task.slots t = Task.slots t' := by cases h <;> rfl
theorem Twins.atSigners : Task.signers t = Task.signers t' := by cases h <;> rfl
theorem Twins.atHolders : Task.holders t = Task.holders t' := by
  cases h with
  | batch S a b a' b' c r v n => rcases n with ⟨K, _ | s, w, T⟩ <;> rfl
  | _ => rfl
theorem Twins.atMacCount : Task.macCount t = Task.macCount t' := by cases h <;> rfl
theorem Twins.atDealers : Task.dealers t = Task.dealers t' := by
  cases h with
  | batch S a b a' b' c r v n => rcases n with ⟨K, _ | s, w, T⟩ <;> rfl
  | _ => rfl
theorem Twins.atPlan : Task.plan t = Task.plan t' := by cases h <;> rfl
theorem Twins.atDegree : Task.degree t = Task.degree t' := by funext b; cases h <;> cases b <;> rfl
theorem Twins.atCount : Plan.count t = Plan.count t' := by cases h <;> rfl
theorem Twins.atCap : Task.cap t = Task.cap t' := by cases h <;> rfl
theorem Twins.atAudits : Task.audits t = Task.audits t' := by unfold Task.audits; (try rw [h.atAttempts]); (try rw [h.atSlots]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atCandidates : Task.candidates t = Task.candidates t' := by unfold Task.candidates; (try rw [h.atAttempts]); (try rw [h.atAudits]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atF : Task.f t = Task.f t' := by unfold Task.f; (try rw [h.atCommittee]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atRow : Task.row t = Task.row t' := by unfold Task.row; (try rw [h.atCommittee]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atRoundingRow : Task.roundingRow t = Task.roundingRow t' := by unfold Task.roundingRow; (try rw [h.atCommittee]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atRounders : Task.rounders t = Task.rounders t' := by unfold Task.rounders; (try rw [h.atParties]); (try rw [h.atF]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atDealtTo : Task.dealtTo t = Task.dealtTo t' := by unfold Task.dealtTo; (try rw [h.atParties]); (try rw [h.atReceivers]); (try rw [h.atSigners]); (try rw [h.atDealers]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atWidth : Task.width t = Task.width t' := by unfold Task.width; (try rw [h.atParties]); (try rw [h.atDealers]); (try rw [h.atF]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atSeeded : Task.seeded t = Task.seeded t' := by unfold Task.seeded; (try rw [h.atDealers]); (try rw [h.atDegree]); (try rw [h.atDealtTo]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atUnseeded : Task.Unseeded t = Task.Unseeded t' := by unfold Task.Unseeded; (try rw [h.atDealers]); (try rw [h.atDealtTo]); (try rw [h.atSeeded]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atCurve : PartyState.curve t = PartyState.curve t' := by unfold PartyState.curve; (try rw [h.atSeeded]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atEntry : Plan.entry t = Plan.entry t' := by unfold Plan.entry; (try rw [h.atCount]); (try rw [h.atWidth]); (try rw [h.atUnseeded]); (try rw [h.atCurve]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atOutputs : Plan.outputs t = Plan.outputs t' := by unfold Plan.outputs; (try rw [h.atParties]); (try rw [h.atCount]); (try rw [h.atWidth]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atPoints : Plan.points t = Plan.points t' := by unfold Plan.points; (try rw [h.atDealers]); (try rw [h.atCount]); (try rw [h.atDealtTo]); (try rw [h.atUnseeded]); (try rw [h.atCurve]); (try rw [h.atOutputs]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atEval : Plan.eval t = Plan.eval t' := by unfold Plan.eval; (try rw [h.atPoints]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atPadded : PartyState.padded t = PartyState.padded t' := by unfold PartyState.padded; (try rw [h.atDealers]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atIsLeader : Task.IsLeader t = Task.IsLeader t' := by unfold Task.IsLeader; (try rw [h.atParties]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKDeg : Packed.deg t = Packed.deg t' := by unfold Packed.deg; (try rw [h.atSlots]); (try rw [h.atF]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKPolysPerUnit : Packed.polysPerUnit t = Packed.polysPerUnit t' := by unfold Packed.polysPerUnit; (try rw [h.atSlots]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKAttemptGroups : Packed.attemptGroups t = Packed.attemptGroups t' := by unfold Packed.attemptGroups; (try rw [h.atAttempts]); (try rw [h.atSlots]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKPolysPerVector : Packed.polysPerVector t = Packed.polysPerVector t' := by unfold Packed.polysPerVector; (try rw [h.atAttempts]); (try rw [h.atKPolysPerUnit]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKWidth : Packed.width t = Packed.width t' := by unfold Packed.width; (try rw [h.atParties]); (try rw [h.atDealers]); (try rw [h.atF]); (try rw [h.atWidth]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKRoots : Packed.roots t = Packed.roots t' := by unfold Packed.roots; (try rw [h.atKAttemptGroups]); (try rw [h.atKPolysPerVector]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKMixing : Packed.mixing t = Packed.mixing t' := by unfold Packed.mixing; (try rw [h.atAttempts]); (try rw [h.atWidth]); (try rw [h.atKPolysPerUnit]); (try rw [h.atKWidth]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKTied : Packed.tied t = Packed.tied t' := by unfold Packed.tied; (try rw [h.atCandidates]); (try rw [h.atWidth]); (try rw [h.atKPolysPerUnit]); (try rw [h.atKAttemptGroups]); (try rw [h.atKWidth]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKMixAt : Packed.mixAt t = Packed.mixAt t' := by unfold Packed.mixAt; (try rw [h.atWidth]); (try rw [h.atKPolysPerUnit]); (try rw [h.atKWidth]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKTieAt : Packed.tieAt t = Packed.tieAt t' := by unfold Packed.tieAt; (try rw [h.atSlots]); (try rw [h.atWidth]); (try rw [h.atKWidth]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKRest : Packed.rest t = Packed.rest t' := by unfold Packed.rest; (try rw [h.atSlots]); (try rw [h.atWidth]); (try rw [h.atKWidth]); (try rw [h.atKMixing]); (try rw [h.atKTied]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKZeroed : Packed.zeroed t = Packed.zeroed t' := by unfold Packed.zeroed; (try rw [h.atKAttemptGroups]); (try rw [h.atKPolysPerVector]); (try rw [h.atKRoots]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKStart : Packed.start t = Packed.start t' := by unfold Packed.start; (try rw [h.atKZeroed]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKAhead : Packed.ahead t = Packed.ahead t' := by unfold Packed.ahead; (try rw [h.atKPolysPerVector]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKOpenedIn : Packed.openedIn t = Packed.openedIn t' := by unfold Packed.openedIn; (try rw [h.atKAttemptGroups]); (try rw [h.atKZeroed]); (try rw [h.atKAhead]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKCoverDealings : Packed.coverDealings t = Packed.coverDealings t' := by unfold Packed.coverDealings; (try rw [h.atWidth]); (try rw [h.atKWidth]); (try rw [h.atKMixing]); (try rw [h.atKTied]); (try rw [h.atKStart]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKPlan : Packed.plan t = Packed.plan t' := by unfold Packed.plan; (try rw [h.atAttempts]); (try rw [h.atPlan]); (try rw [h.atRow]); (try rw [h.atKPolysPerUnit]); (try rw [h.atKAttemptGroups]); (try rw [h.atKPolysPerVector]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKCount : Packed.count t = Packed.count t' := by unfold Packed.count; (try rw [h.atAttempts]); (try rw [h.atPlan]); (try rw [h.atCount]); (try rw [h.atCandidates]); (try rw [h.atKRest]); (try rw [h.atKStart]); (try rw [h.atKPlan]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKGives : Packed.gives t = Packed.gives t' := by unfold Packed.gives; (try rw [h.atSlots]); (try rw [h.atCount]); (try rw [h.atKPolysPerVector]); (try rw [h.atKRoots]); (try rw [h.atKZeroed]); (try rw [h.atKCount]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKPlace : Packed.place t = Packed.place t' := by unfold Packed.place; (try rw [h.atKGives]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKDealtTo : Packed.dealtTo t = Packed.dealtTo t' := by unfold Packed.dealtTo; (try rw [h.atParties]); (try rw [h.atReceivers]); (try rw [h.atSigners]); (try rw [h.atDealers]); (try rw [h.atDealtTo]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKDegree : Packed.degree t = Packed.degree t' := by unfold Packed.degree; (try rw [h.atDegree]); (try rw [h.atF]); (try rw [h.atKDeg]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKOpenParties : Packed.openParties t = Packed.openParties t' := by unfold Packed.openParties; (try rw [h.atDegree]); (try rw [h.atDealtTo]); (try rw [h.atKDealtTo]); (try rw [h.atKDegree]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKToldParties : Packed.toldParties t = Packed.toldParties t' := by unfold Packed.toldParties; (try rw [h.atDealtTo]); (try rw [h.atKDealtTo]); (try rw [h.atKOpenParties]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKPoly : Packed.poly t = Packed.poly t' := by unfold Packed.poly; (try rw [h.atDealtTo]); (try rw [h.atKDealtTo]); (try rw [h.atKToldParties]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKEntry : Packed.entry t = Packed.entry t' := by unfold Packed.entry; (try rw [h.atCount]); (try rw [h.atWidth]); (try rw [h.atUnseeded]); (try rw [h.atCurve]); (try rw [h.atEntry]); (try rw [h.atKWidth]); (try rw [h.atKCount]); (try rw [h.atKToldParties]); (try rw [h.atKPoly]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKOutputs : Packed.outputs t = Packed.outputs t' := by unfold Packed.outputs; (try rw [h.atParties]); (try rw [h.atCount]); (try rw [h.atWidth]); (try rw [h.atOutputs]); (try rw [h.atKWidth]); (try rw [h.atKCount]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKPoints : Packed.points t = Packed.points t' := by unfold Packed.points; (try rw [h.atDealers]); (try rw [h.atCount]); (try rw [h.atDealtTo]); (try rw [h.atUnseeded]); (try rw [h.atCurve]); (try rw [h.atOutputs]); (try rw [h.atPoints]); (try rw [h.atKCount]); (try rw [h.atKPlace]); (try rw [h.atKDealtTo]); (try rw [h.atKPoly]); (try rw [h.atKOutputs]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKEval : Packed.eval t = Packed.eval t' := by unfold Packed.eval; (try rw [h.atPoints]); (try rw [h.atEval]); (try rw [h.atKPoints]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKNonceMask : Packed.nonceMask t = Packed.nonceMask t' := by unfold Packed.nonceMask; (try rw [h.atSlots]); (try rw [h.atPoints]); (try rw [h.atKPolysPerUnit]); (try rw [h.atKTieAt]); (try rw [h.atKPoints]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKTie : Packed.tie t = Packed.tie t' := by unfold Packed.tie; (try rw [h.atSlots]); (try rw [h.atKPolysPerUnit]); (try rw [h.atKMixing]); (try rw [h.atKTied]); (try rw [h.atKPoly]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKCover : Packed.cover t = Packed.cover t' := by unfold Packed.cover; (try rw [h.atParties]); (try rw [h.atKTie]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKToldCovers : Packed.toldCovers t = Packed.toldCovers t' := by unfold Packed.toldCovers; (try rw [h.atParties]); (try rw [h.atSlots]); (try rw [h.atKCoverDealings]); (try rw [h.atKTie]); (try rw [h.atKCover]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKCovers : Packed.covers t = Packed.covers t' := by unfold Packed.covers; (try rw [h.atOutputs]); (try rw [h.atKOutputs]); (try rw [h.atKCover]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atReceives : Task.receives t = Task.receives t' := by unfold Task.receives; (try rw [h.atSlots]); (try rw [h.atKPlace]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atOpenings : @Plan.openings β G t = @Plan.openings β G t' := by
  funext P i p; induction p with
  | done | fail => rfl
  | step c k ih => funext a s n x; simp only [Plan.openings, ih]; (try rw [h.atAttempts]); (try rw [h.atSlots]); (try rw [h.atPlan]); (try rw [h.atEval]); (try rw [h.atPadded]); (try rw [h.atKAttemptGroups]); (try rw [h.atKTieAt]); (try rw [h.atKStart]); (try rw [h.atKPlan]); (try rw [h.atKEval]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atOpenCoin : openCoin t = openCoin t' := by unfold openCoin; (try rw [h.atDealers]); (try rw [h.atF]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atFoldRound : foldRound t = foldRound t' := by unfold foldRound; (try rw [h.atParties]); (try rw [h.atSlots]); (try rw [h.atDealers]); (try rw [h.atPadded]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atCheck : Plan.check t = Plan.check t' := by unfold Plan.check; (try rw [h.atParties]); (try rw [h.atAttempts]); (try rw [h.atSlots]); (try rw [h.atSigners]); (try rw [h.atDealers]); (try rw [h.atPlan]); (try rw [h.atCount]); (try rw [h.atCandidates]); (try rw [h.atF]); (try rw [h.atCurve]); (try rw [h.atPoints]); (try rw [h.atEval]); (try rw [h.atKDeg]); (try rw [h.atKRest]); (try rw [h.atKPlan]); (try rw [h.atKCount]); (try rw [h.atKPoints]); (try rw [h.atKEval]); (try rw [h.atOpenCoin]); (try rw [h.atFoldRound]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atRounded : rounded t = rounded t' := by unfold rounded; (try rw [h.atRow]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atNonceMask : Plan.nonceMask t = Plan.nonceMask t' := by unfold Plan.nonceMask; (try rw [h.atSlots]); (try rw [h.atPoints]); (try rw [h.atKPolysPerUnit]); (try rw [h.atKTieAt]); (try rw [h.atKPoints]); (try rw [h.atKNonceMask]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atWeightedMask : Plan.weightedMask t = Plan.weightedMask t' := by unfold Plan.weightedMask; (try rw [h.atRounders]); (try rw [h.atKNonceMask]); (try rw [h.atNonceMask]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atAdditiveShare : Plan.additiveShare t = Plan.additiveShare t' := by unfold Plan.additiveShare; (try rw [h.atRounders]); (try rw [h.atWeightedMask]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atRoundedShare : Plan.roundedShare t = Plan.roundedShare t' := by unfold Plan.roundedShare; (try rw [h.atRounded]); (try rw [h.atAdditiveShare]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atRoundingMessage : Plan.roundingMessage t = Plan.roundingMessage t' := by unfold Plan.roundingMessage; (try rw [h.atCandidates]); (try rw [h.atRounders]); (try rw [h.atWeightedMask]); (try rw [h.atRoundedShare]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atAudit : Plan.audit t = Plan.audit t' := by unfold Plan.audit; (try rw [h.atAudits]); (try rw [h.atRow]); (try rw [h.atRounders]); (try rw [h.atKNonceMask]); (try rw [h.atNonceMask]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atCandidateOf : candidateOf t = candidateOf t' := by unfold candidateOf; (try rw [h.atCandidates]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atEngine : Plan.engine t = Plan.engine t' := by unfold Plan.engine; (try rw [h.atParties]); (try rw [h.atAttempts]); (try rw [h.atSlots]); (try rw [h.atSigners]); (try rw [h.atPlan]); (try rw [h.atAudits]); (try rw [h.atCandidates]); (try rw [h.atEntry]); (try rw [h.atPoints]); (try rw [h.atEval]); (try rw [h.atPadded]); (try rw [h.atKRoots]); (try rw [h.atKPlan]); (try rw [h.atKEntry]); (try rw [h.atKPoints]); (try rw [h.atKEval]); (try rw [h.atKToldCovers]); (try rw [h.atOpenings]); (try rw [h.atCheck]); (try rw [h.atRoundingMessage]); (try rw [h.atAudit]); (try rw [h.atCandidateOf]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKGiven : Packed.given t = Packed.given t' := by unfold Packed.given; (try rw [h.atKPlace]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKPlainValue : Packed.plainValue t = Packed.plainValue t' := by unfold Packed.plainValue; (try rw [h.atKRest]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKKeptValue : Packed.keptValue t = Packed.keptValue t' := by unfold Packed.keptValue; (try rw [h.atKRest]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKTiedOf : Packed.tiedOf t = Packed.tiedOf t' := by unfold Packed.tiedOf; (try rw [h.atCandidates]); (try rw [h.atKPolysPerUnit]); (try rw [h.atKAttemptGroups]); (try rw [h.atCandidateOf]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKCoverOf : Packed.coverOf t = Packed.coverOf t' := by unfold Packed.coverOf; (try rw [h.atWidth]); (try rw [h.atKAttemptGroups]); (try rw [h.atKPolysPerVector]); (try rw [h.atKWidth]); (try rw [h.atKMixing]); (try rw [h.atKTied]); (try rw [h.atKMixAt]); (try rw [h.atKStart]); (try rw [h.atKAhead]); (try rw [h.atKTiedOf]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKOut : Packed.out t = Packed.out t' := by unfold Packed.out; (try rw [h.atKPolysPerVector]); (try rw [h.atKStart]); (try rw [h.atKGiven]); (try rw [h.atKPlainValue]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKMixed : Packed.mixed t = Packed.mixed t' := by unfold Packed.mixed; (try rw [h.atKMixAt]); (try rw [h.atKGiven]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKNonceSlot : Packed.nonceSlot t = Packed.nonceSlot t' := by unfold Packed.nonceSlot; (try rw [h.atSlots]); (try rw [h.atKTieAt]); (try rw [h.atKGiven]); (try rw [h.atKTiedOf]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKInBlock : Packed.inBlock t = Packed.inBlock t' := by unfold Packed.inBlock; (try rw [h.atKPolysPerUnit]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKSign : Packed.sign t = Packed.sign t' := by unfold Packed.sign; (try rw [h.atKRoots]); (try rw [h.atKGiven]); (try rw [h.atKPlainValue]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKSigns : Packed.signs t = Packed.signs t' := by unfold Packed.signs; (try rw [h.atKInBlock]); (try rw [h.atKSign]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKProgram : Packed.program t = Packed.program t' := by unfold Packed.program; (try rw [h.atKPolysPerUnit]); (try rw [h.atKAttemptGroups]); (try rw [h.atKPolysPerVector]); (try rw [h.atKZeroed]); (try rw [h.atKOut]); (try rw [h.atKInBlock]); (try rw [h.atKSign]); (try rw [h.atKSigns]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKLeading : Packed.leading t = Packed.leading t' := by unfold Packed.leading; (try rw [h.atKPolysPerUnit]); (try rw [h.atKAhead]); (try rw [h.atKOut]); (try rw [h.atKMixed]); (try rw [h.atKNonceSlot]); (try rw [h.atKInBlock]); (try rw [h.atKSigns]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKNonceCoeffs : Packed.nonceCoeffs t = Packed.nonceCoeffs t' := by unfold Packed.nonceCoeffs; (try rw [h.atKPolysPerUnit]); (try rw [h.atKNonceSlot]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKCrossRelations : Packed.crossRelations t = Packed.crossRelations t' := by unfold Packed.crossRelations; (try rw [h.atAttempts]); (try rw [h.atRow]); (try rw [h.atKKeptValue]); (try rw [h.atKNonceCoeffs]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKCovered : Packed.covered t = Packed.covered t' := by unfold Packed.covered; (try rw [h.atEval]); (try rw [h.atKEval]); (try rw [h.atKCovers]); (try rw [h.atKCoverOf]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKEcho : Packed.echo t = Packed.echo t' := by unfold Packed.echo; (try rw [h.atParties]); (try rw [h.atSigners]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKOpenings : @Packed.openings G β t = @Packed.openings G β t' := by
  funext i r p; induction p with
  | done | fail => rfl
  | step c k ih => funext n s u; simp only [Packed.openings, ih]; (try rw [h.atAttempts]); (try rw [h.atSlots]); (try rw [h.atPlan]); (try rw [h.atEval]); (try rw [h.atPadded]); (try rw [h.atKAttemptGroups]); (try rw [h.atKTieAt]); (try rw [h.atKStart]); (try rw [h.atKPlan]); (try rw [h.atKEval]); (try rw [h.atOpenings]); (try rw [h.atAudit]); (try rw [h.atKPlainValue]); (try rw [h.atKTiedOf]); (try rw [h.atKOut]); (try rw [h.atKLeading]); (try rw [h.atKCrossRelations]); (try rw [h.atKCovered]); (try rw [h.atKEcho]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKMixWeight : Packed.mixWeight t = Packed.mixWeight t' := by unfold Packed.mixWeight; (try rw [h.atSlots]); (try rw [h.atKPolysPerUnit]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKPackedPart : Packed.packedPart t = Packed.packedPart t' := by unfold Packed.packedPart; (try rw [h.atAttempts]); (try rw [h.atKPolysPerUnit]); (try rw [h.atKRoots]); (try rw [h.atKZeroed]); (try rw [h.atKMixed]); (try rw [h.atKMixWeight]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKPlainPart : Packed.plainPart t = Packed.plainPart t' := by unfold Packed.plainPart; (try rw [h.atSlots]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKFoldRound : Packed.foldRound t = Packed.foldRound t' := by unfold Packed.foldRound; (try rw [h.atParties]); (try rw [h.atSlots]); (try rw [h.atDealers]); (try rw [h.atPadded]); (try rw [h.atFoldRound]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKFitOf : Packed.fitOf t = Packed.fitOf t' := by unfold Packed.fitOf; (try rw [h.atCount]); (try rw [h.atPoints]); (try rw [h.atKCount]); (try rw [h.atKPlace]); (try rw [h.atKPoints]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKCheck : Packed.check t = Packed.check t' := by unfold Packed.check; (try rw [h.atParties]); (try rw [h.atAttempts]); (try rw [h.atSlots]); (try rw [h.atSigners]); (try rw [h.atDealers]); (try rw [h.atPlan]); (try rw [h.atCount]); (try rw [h.atCandidates]); (try rw [h.atF]); (try rw [h.atCurve]); (try rw [h.atPoints]); (try rw [h.atEval]); (try rw [h.atKDeg]); (try rw [h.atKRest]); (try rw [h.atKPlan]); (try rw [h.atKCount]); (try rw [h.atKPoints]); (try rw [h.atKEval]); (try rw [h.atOpenCoin]); (try rw [h.atFoldRound]); (try rw [h.atCheck]); (try rw [h.atKEcho]); (try rw [h.atKPackedPart]); (try rw [h.atKPlainPart]); (try rw [h.atKFoldRound]); (try rw [h.atKFitOf]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atKEngine : Packed.engine t = Packed.engine t' := by unfold Packed.engine; (try rw [h.atParties]); (try rw [h.atAttempts]); (try rw [h.atSlots]); (try rw [h.atSigners]); (try rw [h.atPlan]); (try rw [h.atAudits]); (try rw [h.atCandidates]); (try rw [h.atEntry]); (try rw [h.atPoints]); (try rw [h.atEval]); (try rw [h.atPadded]); (try rw [h.atKRoots]); (try rw [h.atKPlan]); (try rw [h.atKEntry]); (try rw [h.atKPoints]); (try rw [h.atKEval]); (try rw [h.atKToldCovers]); (try rw [h.atOpenings]); (try rw [h.atCheck]); (try rw [h.atRoundingMessage]); (try rw [h.atAudit]); (try rw [h.atCandidateOf]); (try rw [h.atEngine]); (try rw [h.atKGiven]); (try rw [h.atKPlainValue]); (try rw [h.atKKeptValue]); (try rw [h.atKOut]); (try rw [h.atKSigns]); (try rw [h.atKProgram]); (try rw [h.atKNonceCoeffs]); (try rw [h.atKCrossRelations]); (try rw [h.atKCovered]); (try rw [h.atKEcho]); (try rw [h.atKOpenings]); (try rw [h.atKCheck]); (try rw [h.atHolders]); (try rw [h.atMacCount]); (try rw [h.atKCount])
theorem Twins.atParty : Plan.party t = Plan.party t' := by unfold Plan.party; (try rw [h.atParties]); (try rw [h.atReceivers]); (try rw [h.atSlots]); (try rw [h.atCurve]); (try rw [h.atEntry]); (try rw [h.atOutputs]); (try rw [h.atPoints]); (try rw [h.atKEntry]); (try rw [h.atKOutputs]); (try rw [h.atKPoints]); (try rw [h.atEngine]); (try rw [h.atKEcho]); (try rw [h.atKEngine]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atOpenChecked : @openChecked G t = @openChecked G t' := by unfold openChecked; (try rw [h.atParties]); (try rw [h.atF]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atOpenBatched : @openBatched G t = @openBatched G t' := by unfold openBatched; (try rw [h.atParties]); (try rw [h.atF]); (try rw [h.atEntry]); (try rw [h.atKEntry]); (try rw [h.atKEcho]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atTestShare : testShare t = testShare t' := by unfold testShare; (try rw [h.atRow]); (try rw [h.atHolders]); (try rw [h.atMacCount])
theorem Twins.atIsSpender : Task.IsSpender t = Task.IsSpender t' := by unfold Task.IsSpender; rw [h.atSigners]
theorem Twins.atPadSet : Task.padSet t = Task.padSet t' := by unfold Task.padSet; rw [h.atReceivers, h.atHolders]
theorem Twins.atTesters : Task.testers t = Task.testers t' := by unfold Task.testers; rw [h.atReceivers, h.atParties]
theorem Twins.atTagTest : @tagTest G t = @tagTest G t' := by unfold tagTest; rw [h.atTesters, h.atDegree]
theorem Twins.atMacOf : macOf t = macOf t' := by unfold macOf; rw [h.atSigners]
theorem Twins.atDepositOf : depositOf t = depositOf t' := by unfold depositOf; rw [h.atSigners]
theorem Twins.atMacTimes : macTimes t = macTimes t' := by unfold macTimes; rw [h.atSigners, h.atMacOf]
theorem Twins.atAuthenticated : authenticated t = authenticated t' := by unfold authenticated; rw [h.atRow]
theorem Twins.atAdditiveShares : additiveShares t = additiveShares t' := by unfold additiveShares; rw [h.atSigners]
theorem Twins.atTestGap : testGap t = testGap t' := by unfold testGap; rw [h.atDepositOf, h.atRow]
theorem Twins.atDepositShare (i : Party G) {p p' : ReadyBatch} (a : p.A = p'.A) (m : p.maskedKey = p'.maskedKey) : depositShare t i p = depositShare t' i p' := by
  unfold depositShare depositProducts attemptProducts
  rw [h.atAttempts, h.atSigners, h.atDealers, h.atAuthenticated, h.atMacTimes, h.atMacOf, a, m]
theorem Twins.party (i : Party G) : t.plan.party t i = t'.plan.party t' i := by rw [h.atPlan, h.atParty]
theorem Twins.dealOn (i : Party G) : dealOn Task.plan t i = dealOn Task.plan t' i := by unfold MoulinHelped.dealOn; rw [h.atPlan, h.atEntry]
theorem Twins.ok : t.Ok ↔ t'.Ok := by cases h <;> exact Iff.rfl
omit h
theorem Twins.keygen_iff {t t' : Task G} : Twins t t' → (t matches .keygen _) = (t' matches .keygen _) := by rintro ⟨⟩ <;> rfl
theorem Twins.batch_iff {t t' : Task G} : Twins t t' → (t matches .batch ..) = (t' matches .batch ..) := by rintro ⟨⟩ <;> rfl
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core.Numbers
