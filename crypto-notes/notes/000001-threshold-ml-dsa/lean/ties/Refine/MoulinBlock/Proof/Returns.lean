import Refine.MoulinBlock.Statement.Returns
import Refine.MoulinBlock.Proof.Attempts
/-! # The calls of the games return -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided
open Refine.MoulinUnaided hiding Fits
open Refine.MoulinUnaided.Code

theorem back {α : Type} {r : Result α} {p} (h : r ⦃ p ⦄) : Back r := let ⟨a, e, _⟩ := spec_imp_exists h; ⟨a, e⟩
theorem returns : Returns := fun σ me first => by
  refine ⟨⟨fun sid sd u => back (@Wire.weighs (σ.weighing sid sd u) _ _ sd (sliceP σ sd)),
    fun rho A => back (@expand_spec (σ.expanding rho A) rho A (σ.expands rho A)), fun pk => ?_⟩,
    fun gen sid sd u rho A D a db Xi b t => ?_, fun H pk D a dw msg W' hm => ?_⟩
  · obtain ⟨v, hv⟩ := exists_vecQ (scaleUp pk.t1) (by norm_num)
    obtain ⟨t, h1, h2⟩ := σ.holds (fun v : alloc.vec.Vec U32 => ∃ t, Below q v.val t ∧ high t = pk.t1) ⟨v, _, hv, high_scaleUp _⟩
    exact back (key_new (matrix_is σ pk.rho pk.A) h1 h2)
  · have w := weights_are σ sid sd u
    exact ⟨fun fit => ⟨fun _ _ => back (firstMessage_eq σ _ fit _ _ _ _), back (seed_eq σ _ fit _), back (seedCheck_eq σ _ fit _ _ _),
      back (opened_eq σ _ fit _ w _ _ _ _ _), back (openedCheck_eq σ _ fit _ w _ _ _ _ _ _ _ _)⟩, back (rhoOf_eq σ _),
      back (listing_eq σ w _), back (accepted_eq σ _ _), fun _ _ h => back (conforms_eq σ w _ _ _ _ h _)⟩
  · let _ := σ.ext H
    refine ⟨back (batchCheck_eq σ _ _ _), fun _ _ => back (Code.gather_is σ pk (σ.reads H) hm _ _ _), fun fit =>
      ⟨fun _ _ => back (MoulinBlock.Code.batchFirst_eq σ _ _ fit _ _ _), back (MoulinBlock.Code.openW_eq σ _ _ _ _ fit),
        spec_mono (MoulinBlock.Code.openV_is σ first pk a D dw fit (σ.reads H) hm W') ?_⟩⟩
    rintro _ ⟨mu, m, -, -, h⟩ x rfl v' σ' l dealt dq
    cases h with
    | some h => exact ⟨back (MoulinBlock.Code.openCheck_eq σ h.1 rfl _), back (MoulinBlock.Code.respond_eq σ h.1 rfl rfl _ _ _ _ _ _)⟩
end Refine.MoulinBlock
