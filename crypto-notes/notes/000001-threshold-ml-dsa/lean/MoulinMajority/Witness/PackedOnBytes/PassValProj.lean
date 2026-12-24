import MoulinMajority.Model.PackedSteps
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Val
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup} (t : Task G) (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ) (r : Broadcast G) (o : PartyState G)

def proj (r : Broadcast G) : Broadcast G := { sum := r.sum, word := r.word, list := r.list, audited := r.audited, rows := r.rows }
theorem live_proj : candidateOf t (proj r) = candidateOf t r := rfl
theorem us_proj : crossRelations t (proj r) = crossRelations t r := by unfold crossRelations nonceCoeffs nonceSlot tiedOf; simp only [live_proj]
theorem spent_proj : spent t (proj ∘ γ) = spent t γ := by unfold spent; simp only [Function.comp_apply, us_proj]; rfl
theorem checked_proj : checked t (proj ∘ γ) = checked t γ := rfl
theorem course_proj : course t (proj ∘ γ) = course t γ := by
  unfold course; rw [spent_proj, checked_proj]; rfl
theorem showsAt_proj : showsAt t (proj r) n = showsAt t r n := rfl
theorem audit_proj : t.plan.audit t i o (proj r) = t.plan.audit t i o r := rfl
theorem showing_proj (l : List SlotRelation) : covered t i (proj r) n l o = covered t i r n l o := by
  unfold covered coverOf tiedOf; simp only [live_proj]
theorem sentAt_proj : sentAt t (proj ∘ γ) i n = sentAt t γ i n := by
  unfold sentAt; simp only [course_proj, Function.comp_apply, us_proj, showsAt_proj, audit_proj, showing_proj]
theorem test_proj : Test t (proj ∘ γ) n ↔ Test t γ n := Iff.rfl
theorem goes_proj : Goes t (proj ∘ γ) n ↔ Goes t γ n := forall₂_congr fun _ _ => test_proj t γ _
end MoulinMajority.ByteMove.PkWit.Pass.Val
