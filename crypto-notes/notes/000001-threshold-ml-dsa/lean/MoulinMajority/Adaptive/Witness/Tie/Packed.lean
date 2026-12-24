import MoulinMajority.Adaptive.Witness.Tie.Party
/-! # The packed engine of the copy, and all steps up to the commit point -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Common Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {C : Finset (Party G)} {β β' : Type} (t : MoulinMajority.Task (G.static C)) (P : MoulinMajority.Plan) (i : Party G)
namespace Packed
variable (r : MoulinMajority.Broadcast (G.static C))
def upSlot (x : MoulinMajority.Packed.SlotRelation) : SlotRelation := ⟨x.pairs, x.l, x.z⟩
@[simp] theorem up_given : given t.up = MoulinMajority.Packed.given t := by funext b n g; simp only [given, up_place]; rfl
@[simp] theorem up_plainValue : plainValue t.up = MoulinMajority.Packed.plainValue t := by funext n; simp only [plainValue, up_rest]; rfl
@[simp] theorem up_keptValue : keptValue t.up = MoulinMajority.Packed.keptValue t := by funext n; simp only [keptValue, up_rest]; rfl
@[simp] theorem up_tiedOf : tiedOf t.up r.up = MoulinMajority.Packed.tiedOf t r := by
  funext n j; simp only [tiedOf, up_polysPerUnit, up_candidateOf, up_candidates, up_attemptGroups]; rfl
@[simp] theorem up_coverOf : coverOf t.up r.up = MoulinMajority.Packed.coverOf t r := by
  funext n j; simp only [coverOf, up_polysPerVector, up_mixAt, up_ahead, up_attemptGroups, up_width, up_mixing, up_tiedOf, up_tied, up_start]; rfl
@[simp] theorem up_out : out t.up = MoulinMajority.Packed.out t := by funext n j; simp only [out, up_plainValue, up_start, up_given, up_polysPerVector]; rfl
@[simp] theorem up_mixed : mixed t.up = MoulinMajority.Packed.mixed t := by funext p; simp only [mixed, up_mixAt, up_given]; rfl
@[simp] theorem up_nonceSlot : nonceSlot t.up r.up = MoulinMajority.Packed.nonceSlot t r := by
  funext p s; simp only [nonceSlot, up_tieAt, up_tiedOf, up_given, up_slots]; rfl
@[simp] theorem up_inBlock : inBlock t.up = MoulinMajority.Packed.inBlock t := by funext n e p; simp only [inBlock, up_polysPerUnit]; rfl
@[simp] theorem up_sign : sign t.up = MoulinMajority.Packed.sign t := by funext w n; simp only [sign, up_plainValue, up_given, up_roots]; rfl
@[simp] theorem up_signs : signs t.up = MoulinMajority.Packed.signs t := by funext w p; simp only [signs, up_sign, up_inBlock]; rfl
theorem up_program : upProgram (MoulinMajority.Packed.program t) = program t.up := by
  simp only [upProgram, MoulinMajority.Packed.program, program, MoulinMajority.Program.up, List.map_map, up_zeroed, up_polysPerUnit, up_inBlock, up_polysPerVector,
    up_sign, up_signs, up_attemptGroups, up_out, comp_def, apply_ite MoulinMajority.Relation.up]
  congr 1; funext _; exact lift_noise ..
theorem up_leading (n) : leading t.up r.up n = (MoulinMajority.Packed.leading t r n).map upSlot := by
  simp only [leading, MoulinMajority.Packed.leading, List.map_map, comp_def, apply_ite upSlot, up_ahead, up_polysPerUnit, up_signs, up_out, up_inBlock,
    up_mixed, up_nonceSlot]
  rfl
@[simp] theorem up_nonceCoeffs : nonceCoeffs t.up r.up = MoulinMajority.Packed.nonceCoeffs t r := by
  funext τ; simp only [nonceCoeffs, up_nonceSlot, up_polysPerUnit]; rfl
@[simp] theorem up_crossRelations : crossRelations t.up r.up = MoulinMajority.Packed.crossRelations t r := by
  have a : scaleOf = MoulinMajority.scaleOf := rfl
  have b (x : ℕ → Affine) : slot x = MoulinMajority.slot x := rfl
  simp only [crossRelations, MoulinMajority.Packed.crossRelations, up_attempts, up_row, up_nonceCoeffs, up_keptValue, a, b]
theorem up_covered (n) (l : List MoulinMajority.Packed.SlotRelation) (o) :
    covered t.up i r.up n (l.map upSlot) o = MoulinMajority.Packed.covered t i r n l (o.down C) := by
  simp only [covered, MoulinMajority.Packed.covered, List.getElem?_map, up_eval, up_covers, up_coverOf]
  congr 1; funext j; cases l[j]? <;> rfl
@[simp] theorem up_echo : echo t.up i = MoulinMajority.Packed.echo t i := by simp only [echo, up_signers, up_parties]; rfl
theorem up_openings : ∀ (p : MoulinMajority.Program Affine β) n seen u, upPre (fun y => (y.1, y.2.1.map upSlot, y.2.2))
    (MoulinMajority.Packed.openings t i r p n seen u) = openings t.up i r.up (upProgram p) n (seen.map upSlot) u
  | .done _, _, _, _ => rfl
  | .fail, _, _, _ => rfl
  | .step c k, n, seen, u => by
    have less (x : ℕ → Affine) : leading t.up r.up n ++ (c.map (·.up)).zipIdx.map (fun y => (⟨y.1.pairs, y.1.v - x y.2, 0⟩ : SlotRelation)) =
        (MoulinMajority.Packed.leading t r n ++ c.zipIdx.map fun y => (⟨y.1.pairs, y.1.v - x y.2, 0⟩ : MoulinMajority.Packed.SlotRelation)).map upSlot := by
      simp only [up_leading, List.map_append, List.zipIdx_map, List.map_map]; rfl
    have ends (p : MoulinMajority.Program Affine β) : (match p.up id with | .done x => some x | _ => none) = match p with | .done x => some x | _ => none := by
      cases p <;> rfl
    simp only [upProgram, MoulinMajority.Program.up, MoulinMajority.Packed.openings, openings, less (fun j => plainValue t.up (start t.up n + j)), less (out t.up n),
      List.length_map]
    by_cases h : n < 11
    · rw [if_pos h, if_pos h]
      refine steps_send ?_ fun y l => ?_
      · simp only [MoulinMajority.Outgoing.up, up_covered, up_plan, up_audit, up_padded, up_attempts, up_crossRelations, up_eval, up_plainValue, up_start]
        split_ifs <;> rfl
      · rw [← List.map_append, up_out]; exact up_openings _ _ _ _
    · rw [if_neg h, if_neg h]
      refine steps_send ?_ fun y l => ?_
      · simp only [MoulinMajority.Outgoing.up, ← up_covered, List.map_map, up_echo]; rfl
      · simp only [up_slots, up_attemptGroups, up_tieAt, up_tiedOf, apply_ite (MoulinMajority.PartySteps.up _ _ _ _), MoulinMajority.PartySteps.up,
          List.map_append, List.zipIdx_map, List.map_map]
        exact ite_congr (propext (forall₂_congr fun s _ => Eq.congr_left (congrArg Option.isSome (ends _).symm)))
          (fun _ => congrArg PartySteps.done (Prod.ext (funext fun s => (ends _).symm) rfl)) fun _ => rfl
@[simp] theorem up_mixWeight : mixWeight t.up = MoulinMajority.Packed.mixWeight t := by
  funext r σ e x; simp only [mixWeight, up_slots, up_polysPerUnit]; rfl
theorem up_packedPart (v x r σ) (l : List MoulinMajority.Packed.SlotRelation) :
    packedPart t.up v x r σ (l.map upSlot) = MoulinMajority.Packed.packedPart t v x r σ l := by
  simp only [packedPart, List.map_map, up_polysPerUnit, up_attempts, up_mixed, up_roots, up_zeroed, up_mixWeight]; rfl
theorem up_plainPart (v r σ) (l : List MoulinMajority.Packed.SlotRelation) (l') :
    plainPart t.up v r σ (l.map upSlot) l' = MoulinMajority.Packed.plainPart t v r σ l l' := by
  simp only [plainPart, List.length_map, List.zipIdx_map, List.map_map, up_slots]; rfl
theorem up_foldRound (n R σ) {x x' y y' m m'} (hx : ∀ o, x (PartyState.down C o) = x' o) (hy : ∀ o, y (PartyState.down C o) = y' o)
    (hm : ∀ o, m (PartyState.down C o) = m' o) : upPre id (MoulinMajority.Packed.foldRound t i n R σ x y m) = foldRound t.up i n R σ x' y' m' := by
  unfold MoulinMajority.Packed.foldRound foldRound
  simp only [up_slots, up_parties, up_dealers, ← hx, ← hy, ← hm]
  exact steps_then (steps_exchange rfl) fun _ => rfl
theorem up_fitOf (x b o) : fitOf t.up i x b o = MoulinMajority.Packed.fitOf t i x b (o.down C) := by
  simp only [fitOf, up_points, up_count, up_place]; rfl
theorem up_second : (plan t.up).second = (MoulinMajority.Packed.plan t).second := by simp only [Plan.second, up_planK1, up_planK2]; rfl
theorem up_fourth : (plan t.up).fourth = (MoulinMajority.Packed.plan t).fourth := by simp only [Plan.fourth, up_planK2]; rfl
theorem up_check (l : List MoulinMajority.Packed.SlotRelation) (l') : upPre id (MoulinMajority.Packed.check t i l l') = check t.up i (l.map upSlot) l' := by
  unfold MoulinMajority.Packed.check check
  simp only [up_eval, up_points, up_dealers, up_parties, up_signers, up_f, up_count, up_rest, up_attempts, up_candidates, up_planK1, up_planK2,
    up_second, up_fourth, up_packedPart, up_plainPart, up_fitOf, up_echo, up_deg, up_slots]
  exact steps_then (steps_listing i rfl rfl (fun _ => rfl) rfl) fun _ => steps_then (steps_fitted rfl rfl rfl) fun _ =>
    steps_then (steps_require .rfl) fun _ => steps_then (up_foldRound t i _ _ _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl) fun _ =>
    steps_then (up_openCoin t i fun _ => rfl) fun _ => steps_then (up_foldRound t i _ _ _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl) fun _ =>
    steps_then (up_openCoin t i fun _ => rfl) fun _ => steps_then (steps_require .rfl) fun _ =>
    steps_then (steps_listing i rfl rfl (fun _ => rfl) rfl) fun _ => steps_then (steps_fitted rfl rfl rfl) fun _ =>
    steps_then (steps_fitted rfl rfl rfl) fun _ => steps_require .rfl
theorem up_engine : upPre (·.up) (MoulinMajority.Packed.engine t i) = engine t.up i := by
  unfold MoulinMajority.Packed.engine engine
  simp only [up_entry, up_toldCovers, up_echo, up_roots, up_plainValue, up_plan, up_roundingMessage, up_audits, up_candidates, up_given,
    up_signers, up_attempts, up_slots, up_eval, up_points, up_keptValue]
  refine steps_then (steps_exchange rfl) fun _ => steps_then (steps_exchange ?_) fun r => steps_then (steps_require .rfl) fun _ =>
    steps_then ((up_openings t i r.1 _ _ _ _).trans ?_) fun y => steps_then ((up_check t i _ _).trans ?_) fun _ =>
    steps_then (steps_exchange rfl) fun _ => steps_then (steps_require .rfl) fun _ => steps_pure ?_
  · simp only [MoulinMajority.Outgoing.up, ← up_covered, List.map_map]; rfl
  · simp only [up_program, List.map_flatMap]; rfl
  · simp only [up_crossRelations]
  · simp only [MoulinMajority.PrepResult.up, up_nonceCoeffs, up_candidateOf]
    congr 1; funext j o x k; cases x <;> rfl
end Packed
theorem up_party : upPre (·.up) (P.party t i) = P.up.party t.up i := by
  unfold MoulinMajority.Plan.party Plan.party
  simp only [up_slots, up_receivers, up_parties, up_entry, up_points, up_outputs, up_curve]
  refine steps_then (steps_exchange rfl) fun _ => ?_
  split_ifs
  · exact Packed.up_engine t i
  · exact steps_then (steps_exchange rfl) fun _ => up_engine t P i
  · refine steps_then (steps_exchange rfl) fun _ => steps_then (steps_exchange rfl) fun _ => steps_pure ?_
    simp only [MoulinMajority.PrepResult.up]
    congr 1; funext j o x; cases x <;> rfl
end MoulinMajority.Adaptive
