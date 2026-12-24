import MoulinMajority.Adaptive.Witness.Tie.Defs
/-! # Values of tasks and of a party's points -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Common Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {C : Finset (Party G)} (t : MoulinMajority.Task (G.static C)) (P : MoulinMajority.Plan) (i j : Party G) (o : PartyState G) (b : Bool)

@[simp] theorem up_committee : t.up.committee = t.committee := by cases t <;> rfl
@[simp] theorem up_parties : t.up.parties = t.parties := by cases t <;> rfl
@[simp] theorem up_receivers : t.up.receivers = t.receivers := by cases t <;> rfl
@[simp] theorem up_attempts : t.up.attempts = t.attempts := by cases t <;> rfl
@[simp] theorem up_slots : t.up.slots = t.slots := by cases t <;> rfl
@[simp] theorem up_signers : t.up.signers = t.signers := by rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> rfl
@[simp] theorem up_afterCommit : t.up.afterCommit = t.afterCommit.up := by rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> rfl
@[simp] theorem up_audits : t.up.audits = t.audits := by cases t <;> rfl
@[simp] theorem up_candidates : t.up.candidates = t.candidates := by cases t <;> rfl
@[simp] theorem up_f : t.up.f = t.f := by cases t <;> rfl
@[simp] theorem up_row : t.up.row = t.row := by cases t <;> rfl
@[simp] theorem up_roundingRow : t.up.roundingRow = t.roundingRow := by cases t <;> rfl
@[simp] theorem up_ok : t.up.Ok ↔ t.Ok := by cases t <;> rfl
@[simp] theorem up_dealers : t.up.dealers = t.dealers := by cases t <;> rfl
@[simp] theorem up_rounders : t.up.rounders = t.rounders := by cases t <;> rfl
@[simp] theorem up_cap : t.up.cap = t.cap := by cases t <;> rfl
theorem up_weightIn (s : Finset (Party G)) : weightIn s i = MoulinMajority.weightIn (G := G.static C) s i := rfl
theorem up_cell (n) : cell b n = MoulinMajority.cell b n := rfl
@[simp] theorem up_k1 : P.up.k1 = P.k1 := rfl
@[simp] theorem up_k2 : P.up.k2 = P.k2 := rfl
@[simp] theorem up_count : P.up.count t.up = P.count t := by cases t <;> rfl
@[simp] theorem up_holders : t.up.holders b = t.holders b := by cases t <;> rfl
@[simp] theorem up_degree : t.up.degree b = t.degree b := by cases t <;> cases b <;> rfl
@[simp] theorem up_width : t.up.width = t.width := by cases t <;> rfl
@[simp] theorem up_seeded : t.up.seeded b = t.seeded b := by cases t <;> cases b <;> rfl
@[simp] theorem up_curve : o.curve t.up i b = (o.down C).curve t i b := by cases t <;> cases b <;> rfl
@[simp] theorem up_entry : P.up.entry t.up i o b = P.entry t i (o.down C) b := by cases t <;> cases b <;> rfl
@[simp] theorem up_outputs : P.up.outputs t.up b = P.outputs t b := by cases t <;> rfl
@[simp] theorem up_points : P.up.points t.up i o b = P.points t i (o.down C) b := by cases t <;> cases b <;> rfl
@[simp] theorem up_eval : P.up.eval t.up i o = P.eval t i (o.down C) := by
  funext x; simp only [Plan.eval, up_points]; rfl
theorem up_padOver (s) (u : MoulinMajority.Use) : padOver i s o.streams u.up = MoulinMajority.padOver (G := G.static C) i s (o.down C).streams u := rfl
@[simp] theorem up_padded : o.padded t.up i = (o.down C).padded t i := by cases t <;> rfl
@[simp] theorem up_rounded : rounded t.up = MoulinMajority.rounded t := by cases t <;> rfl
@[simp] theorem up_candidateOf (r : MoulinMajority.Broadcast (G.static C)) : candidateOf t.up r.up = MoulinMajority.candidateOf t r := by cases t <;> rfl
@[simp] theorem up_products : t.up.plan.products = t.plan.products := by cases t <;> rfl

/-! ## The deal of a packed batch -/
namespace Packed
@[simp] theorem up_deg : deg t.up = MoulinMajority.Packed.deg t := by simp only [deg, up_f, up_slots]; rfl
@[simp] theorem up_polysPerUnit : polysPerUnit t.up = MoulinMajority.Packed.polysPerUnit t := by simp only [polysPerUnit, up_slots]; rfl
@[simp] theorem up_attemptGroups : attemptGroups t.up = MoulinMajority.Packed.attemptGroups t := by simp only [attemptGroups, up_slots, up_attempts]; rfl
@[simp] theorem up_polysPerVector : polysPerVector t.up = MoulinMajority.Packed.polysPerVector t := by simp only [polysPerVector, up_polysPerUnit, up_attempts]; rfl
@[simp] theorem up_width : width t.up = MoulinMajority.Packed.width t := by simp only [width, up_f, up_parties]; rfl
@[simp] theorem up_roots : roots t.up = MoulinMajority.Packed.roots t := by simp only [roots, up_polysPerVector, up_attemptGroups]; rfl
theorem up_slotAt : slotAt = MoulinMajority.Packed.slotAt := rfl
@[simp] theorem up_mixing : mixing t.up = MoulinMajority.Packed.mixing t := by simp only [mixing, up_polysPerUnit, up_attempts, up_width]; rfl
@[simp] theorem up_tied : tied t.up = MoulinMajority.Packed.tied t := by simp only [tied, up_polysPerUnit, up_candidates, up_attemptGroups, up_width]; rfl
@[simp] theorem up_mixAt : mixAt t.up = MoulinMajority.Packed.mixAt t := by funext p; simp only [mixAt, up_polysPerUnit, up_width]; rfl
@[simp] theorem up_tieAt : tieAt t.up = MoulinMajority.Packed.tieAt t := by funext n s; simp only [tieAt, up_slots, up_width]; rfl
@[simp] theorem up_rest : rest t.up = MoulinMajority.Packed.rest t := by funext b; simp only [rest, up_slots, up_width, up_tied, up_mixing]; rfl
@[simp] theorem up_zeroed : zeroed t.up = MoulinMajority.Packed.zeroed t := by funext n; simp only [zeroed, up_roots, up_polysPerVector, up_attemptGroups]; rfl
@[simp] theorem up_start : start t.up = MoulinMajority.Packed.start t := by funext n; simp only [start, up_zeroed]; rfl
@[simp] theorem up_ahead : ahead t.up = MoulinMajority.Packed.ahead t := by funext n; simp only [ahead, up_polysPerVector]; rfl
@[simp] theorem up_coverDealings : coverDealings t.up = MoulinMajority.Packed.coverDealings t := by
  simp only [coverDealings, up_mixing, up_tied, up_start, up_width]; rfl
theorem up_planProducts : (plan t.up).products = (MoulinMajority.Packed.plan t).products := by
  simp only [plan, up_polysPerVector, up_attemptGroups, up_polysPerUnit, up_attempts]; rfl
@[simp] theorem up_planK1 : (plan t.up).k1 = (MoulinMajority.Packed.plan t).k1 := by simp only [Plan.k1, up_planProducts]; rfl
@[simp] theorem up_planK2 : (plan t.up).k2 = (MoulinMajority.Packed.plan t).k2 := by simp only [Plan.k2, up_planProducts, up_planK1]; rfl
@[simp] theorem up_count : count t.up = MoulinMajority.Packed.count t := by
  funext b; simp only [count, up_rest, up_attempts, up_planK1, up_planK2, up_candidates, up_start]; rfl
@[simp] theorem up_gives : gives t.up = MoulinMajority.Packed.gives t := by
  funext b n; simp only [gives, up_count, up_slots, up_polysPerVector, up_roots, up_zeroed]; rfl
@[simp] theorem up_place : place t.up = MoulinMajority.Packed.place t := by funext b n; simp only [place, up_gives]; rfl
@[simp] theorem up_holders : holders t.up = MoulinMajority.Packed.holders t := by funext b; simp only [holders, up_signers, up_parties]; rfl
@[simp] theorem up_degree : degree t.up = MoulinMajority.Packed.degree t := by funext b; simp only [degree, up_f, up_deg]; rfl
@[simp] theorem up_openParties : openParties t.up = MoulinMajority.Packed.openParties t := by funext b g; simp only [openParties, up_holders, up_degree]; rfl
@[simp] theorem up_toldParties : toldParties t.up = MoulinMajority.Packed.toldParties t := by funext b i g; simp only [toldParties, up_holders, up_openParties]; rfl
@[simp] theorem up_poly : poly t.up i o = MoulinMajority.Packed.poly t i (o.down C) := by funext b x g; simp only [poly, up_holders, up_toldParties]; rfl
@[simp] theorem up_entry : entry t.up i o = MoulinMajority.Packed.entry t i (o.down C) := by
  funext b j; simp only [entry, up_count, up_width, up_toldParties, up_poly]; rfl
@[simp] theorem up_outputs : outputs t.up = MoulinMajority.Packed.outputs t := by funext got n; simp only [outputs, up_parties, up_width]; rfl
@[simp] theorem up_points : points t.up i o = MoulinMajority.Packed.points t i (o.down C) := by
  funext b; simp only [points, up_holders, up_place, up_count, up_outputs, up_poly]; rfl
@[simp] theorem up_eval : eval t.up i o = MoulinMajority.Packed.eval t i (o.down C) := by funext x; simp only [eval, up_points]; rfl
@[simp] theorem up_nonceMask : nonceMask t.up i o = MoulinMajority.Packed.nonceMask t i (o.down C) := by
  funext n; simp only [nonceMask, up_points, up_tieAt, up_polysPerUnit]; rfl
@[simp] theorem up_tie : tie t.up i o = MoulinMajority.Packed.tie t i (o.down C) := by
  funext g s; simp only [tie, up_mixing, up_poly, up_polysPerUnit, up_tied, up_slots]; rfl
@[simp] theorem up_cover : cover t.up i o = MoulinMajority.Packed.cover t i (o.down C) := by funext j; simp only [cover, up_parties, up_tie]; rfl
@[simp] theorem up_toldCovers : toldCovers t.up i o = MoulinMajority.Packed.toldCovers t i (o.down C) := by
  simp only [toldCovers, up_slots, up_coverDealings, up_parties, up_cover, up_tie]; rfl
@[simp] theorem up_covers : covers t.up i o = MoulinMajority.Packed.covers t i (o.down C) := by funext n; simp only [covers, up_outputs, up_cover]; rfl
end Packed

/-! ## Rounding and the audit -/
@[simp] theorem up_receives : t.up.receives = t.receives := by funext n old new; simp only [Task.receives, up_slots, Packed.up_place]; rfl
@[simp] theorem up_nonceMask : P.up.nonceMask t.up i o = P.nonceMask t i (o.down C) := by
  simp only [Plan.nonceMask, up_slots, up_points, Packed.up_nonceMask]; rfl
@[simp] theorem up_weightedMask : P.up.weightedMask t.up i o = P.weightedMask t i (o.down C) := by
  simp only [Plan.weightedMask, up_rounders, up_nonceMask]; rfl
@[simp] theorem up_additiveShare : P.up.additiveShare t.up i o = P.additiveShare t i (o.down C) := by
  funext n; simp only [Plan.additiveShare, up_rounders, up_weightedMask]; rfl
@[simp] theorem up_roundedShare : P.up.roundedShare t.up i o = P.roundedShare t i (o.down C) := by
  funext c; simp only [Plan.roundedShare, up_rounded, up_additiveShare]; rfl
@[simp] theorem up_roundingMessage : P.up.roundingMessage t.up i o = P.roundingMessage t i (o.down C) := by
  simp only [Plan.roundingMessage, up_rounders, up_candidates, up_roundedShare, up_weightedMask]; rfl
@[simp] theorem up_audit (r : MoulinMajority.Broadcast (G.static C)) : P.up.audit t.up i o r.up = (P.audit t i (o.down C) r).up := by
  simp only [Plan.audit, up_rounders, up_audits, up_row, up_nonceMask]; rfl
end MoulinMajority.Adaptive
