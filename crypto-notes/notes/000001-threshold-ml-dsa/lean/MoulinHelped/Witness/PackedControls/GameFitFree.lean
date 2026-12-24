import MoulinHelped.Proof.Packed.ShapeAll
import MoulinHelped.Witness.PackedControls.GameFitBlind
import MoulinHelped.Witness.PackedControls.GameFitStages
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Fit
open Classical Finset Shared.Games Moulin.Proof
open MoulinHelped.Packed.Halt (weighed_congr onPoints_congr)
variable {G : Setup} {t : Task G} {i : Party G} {o o' : PartyState G}

section
variable (h : OffBlind t i o o')
include h
theorem OffBlind.poly (b : Bool) (x : ℕ) : Packed.poly t i o' b x = Packed.poly t i o b x := by unfold Packed.poly; rw [h.1]
theorem OffBlind.points_true : points t i o' true = points t i o true := by
  unfold points; split_ifs
  · funext n; simp only [cut, Pi.add_apply, h.poly, h.2.2.1, h.1]
  · rfl
theorem OffBlind.points_false {n : ℕ} (hn : ¬ Blind t n) : points t i o' false n = points t i o false n := by
  have hh : o'.received false i n = o.received false i n := h.2.2.2 i n fun hb => hn hb.2
  unfold points; split_ifs
  · simp only [cut, Pi.add_apply, h.poly, hh, h.1]
  · rfl
theorem OffBlind.vals : Blindless t (Packed.vals t i o) (Packed.vals t i o') :=
  ⟨funext fun n => by simp only [Packed.vals, h.points_true], fun n hn => by simp only [Packed.vals, h.points_false hn]⟩
theorem OffBlind.held_plain {n : ℕ} {x : Affine} (hx : Plain t n x) : eval t i o' x = eval t i o x := (OffBlind.vals h).plain hx
theorem OffBlind.held_kept {n : ℕ} {x : Affine} (hx : KeptOnly t n x) : eval t i o' x = eval t i o x := (OffBlind.vals h).kept hx
theorem OffBlind.cx : nonceMask t i o' = nonceMask t i o := by funext n; simp only [nonceMask, h.points_true]
theorem OffBlind.entry (b : Bool) : Packed.entry t i o' b = Packed.entry t i o b := by funext j; simp only [Packed.entry, h.poly, h.1]
theorem OffBlind.tie : Packed.tie t i o' = Packed.tie t i o := by funext g s; simp only [Packed.tie, h.poly]
theorem OffBlind.cover : Packed.cover t i o' = Packed.cover t i o := by funext j; simp only [Packed.cover, h.tie, h.1]
theorem OffBlind.toldCovers : Packed.toldCovers t i o' = Packed.toldCovers t i o := by simp only [Packed.toldCovers, h.cover, h.tie]
theorem OffBlind.covers : Packed.covers t i o' = Packed.covers t i o := by funext n; simp only [Packed.covers, h.cover, h.1]
theorem OffBlind.share (hk : t.slots ≠ 0) : t.plan.additiveShare t i o' = t.plan.additiveShare t i o := by
  funext n; simp only [Plan.additiveShare, Plan.weightedMask, Plan.nonceMask, if_neg hk, h.cx, h.1]
theorem OffBlind.field (hk : t.slots ≠ 0) : t.plan.roundingMessage t i o' = t.plan.roundingMessage t i o := by
  simp only [Plan.roundingMessage, Plan.roundedShare, h.share hk, Plan.weightedMask, Plan.nonceMask, if_neg hk, h.cx, h.1, h.2.1]
theorem OffBlind.audit (hk : t.slots ≠ 0) (r : Broadcast G) : t.plan.audit t i o' r = t.plan.audit t i o r := by
  simp only [Plan.audit, Plan.nonceMask, if_neg hk, h.cx, h.2.1]
theorem OffBlind.padded (n len : ℕ) (x : ℕ → Moulin.Fp) : o'.padded t i n len x = o.padded t i n len x := by
  simp only [PartyState.padded, h.1]
theorem OffBlind.showing (r : Broadcast G) (n' n : ℕ) (l : List SlotRelation)
    (hl : ∀ x ∈ l, Plain t n' x.l ∧ ∀ p ∈ x.pairs, Plain t n' p.1 ∧ Plain t n' p.2) :
    covered t i r n l o' = covered t i r n l o := by
  unfold covered
  refine congrArg ofP (funext fun j => ?_)
  rw [h.covers]
  cases hj : l[j]? with
  | none => simp only [Option.elim]
  | some x =>
    have hx := hl x (List.mem_of_getElem? hj)
    simp only [Option.elim]
    rw [onPoints_congr ⟨h.held_plain hx.1, fun p hp => ⟨h.held_plain (hx.2 p hp).1, h.held_plain (hx.2 p hp).2⟩⟩]
end

theorem OffBlind.fitOf_true (h : OffBlind t i o o') (r : Check.Kp × Kq) : fitOf t i r true o' = fitOf t i r true o := by
  unfold fitOf; rw [h.points_true]
theorem OffBlind.spent (h : OffBlind t i o o') {γ : ℕ → Broadcast G} (hS : Shaped t γ) :
    (fun j : ℕ => (crossRelations t (γ 3))[j]?.elim 0 (onPoints (eval t i o'))) = fun j : ℕ => (crossRelations t (γ 3))[j]?.elim 0 (onPoints (eval t i o)) := by
  funext (j : ℕ)
  cases hj : (crossRelations t (γ 3))[j]? with
  | none => simp only [Option.elim]
  | some x =>
    have hx := hS.spent x (List.mem_of_getElem? hj)
    simp only [Option.elim]
    exact onPoints_congr ⟨h.held_kept hx.1, fun p hp => ⟨h.held_kept (hx.2 p hp).1, h.held_kept (hx.2 p hp).2⟩⟩

def γ₃ (t : Task G) : ℕ → Broadcast G := fun n => if n = 3 then { audited := range t.audits } else {}
theorem γ₃_test (t : Task G) : Test t (γ₃ t) 3 := by
  show #(range t.audits) = t.audits ∧ range t.audits ⊆ range t.candidates
  refine ⟨card_range _, fun x hx => mem_range.2 ?_⟩
  have := mem_range.1 hx
  simp only [Task.candidates]; omega

theorem blindFree (shapes : Shapes) : BlindFree := by
  intro G t ok γ i n o o' h3 h
  have hk : t.slots ≠ 0 := ok.packed
  have F := ok.facts
  have hv := OffBlind.vals h
  rcases flight_cases n with hn | rfl | rfl | ⟨h4, h11⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hn
  · rw [sentAtG_ne t γ i (by omega), sentAt_one hn]
  · rw [sentAtG_ne t γ i (by omega), sentAt_two]; simp only [h.entry, h.toldCovers]
  · rw [sentAtG_ne t γ i (by omega), sentAt_three]
    have hs := (shapes G t ok (γ₃ t) (γ₃_test t)).shows 3 (by simp)
    simp only [h.field hk, h.showing {} (place t false 3) 3 (showsAt t {} 3) fun x hx => hs x hx]
  · have hS := shapes G t ok γ (h3 (by omega))
    rw [sentAtG_ne t γ i (by omega), sentAt_show h4 h11]
    simp only [h.audit hk, h.showing (γ 3) (place t false n) n (showsAt t (γ 3) n) (hS.shows n (by simp; omega)), h.padded,
      h.spent hS]
  · have hS := shapes G t ok γ (h3 (by omega))
    rw [sentAtG_ne t γ i (by omega), sentAt_eleven]
    simp only [h.showing (γ 3) (place t false 11) 11 (showsAt t (γ 3) 11) (hS.shows 11 (by simp))]
  · rw [sentAtG_ne t γ i (by omega), sentAt_twelve]; simp only [listSent, hv.ch_true, h.points_true]
  · have hy := lists (shapes G t ok γ (h3 (by omega)))
    rw [sentAtG_ne t γ i (by omega), sentAt_thirteen]; simp only [sumSent, (hv.fields F hy i).1, h.1]
  · rw [sentAtG_ne t γ i (by omega), sentAt_fourteen]; simp only [listSent, hv.ch_true]
  · have hy := lists (shapes G t ok γ (h3 (by omega)))
    rw [sentAtG_ne t γ i (by omega), sentAt_fifteen]; simp only [sumSent, (hv.fields F hy i).2, h.1]
  · rw [sentAtG_ne t γ i (by omega), sentAt_sixteen]; simp only [listSent, hv.ch_true]
  · have hy := lists (shapes G t ok γ (h3 (by omega)))
    simp only [sentAtG, if_true, listSent, gateG, hv.c₅ F hy, hv.c₅' F hy, h.fitOf_true]
  · rw [sentAtG_ne t γ i (by omega), sentAt_lock hn]
end MoulinHelped.Packed.Ablation.Game.Fit
