import Refine.GyreHelped.Proof.Store.Main
import Refine.GyreHelped.Main
/-! # The claims at the crate's own hash -/
noncomputable section
namespace Refine.GyreHelped.Store
open Aeneas Aeneas.Std Result Common Rust
open gyre_helped

@[reducible] def mixed : Ext := { real with hash_values := shake.ext.hash_values }
theorem mixed_plays [Wide] : Plays mixed shake := ⟨fun l p h => (hashes l p h).1, fun l p h => (hashes l p h).2.1, (plays_ext shake).values⟩
theorem mark_real : @store.mark mixed = @store.mark real := by funext p; unfold store.mark hash.short; rfl
theorem close_eq : @store.close mixed = @store.close real := by funext g p o; unfold store.close hash.short; rw [mark_real]; rfl
theorem closed_eq : @store.closed mixed = @store.closed real := by funext g o; unfold store.closed hash.short; rfl
theorem head_eq : @store.get_head mixed = @store.get_head real := by funext g b r m k; unfold store.get_head; rw [closed_eq, mark_real]
theorem holder_eq : @holder mixed = @holder real := by
  have a : @store.HolderKey.store mixed = @store.HolderKey.store real := by funext x p g; unfold store.HolderKey.store; rw [close_eq]
  have b : @store.HolderKey.load mixed = @store.HolderKey.load real := by funext g k m b; unfold store.HolderKey.load; rw [head_eq]
  unfold holder; rw [a, b]
theorem helper_eq : @helper mixed = @helper real := by
  have a : @store.HelperKey.store mixed = @store.HelperKey.store real := by funext x p g; unfold store.HelperKey.store; rw [close_eq]
  have b : @store.HelperKey.load mixed = @store.HelperKey.load real := by funext g k m b; unfold store.HelperKey.load; rw [head_eq]
  unfold helper; rw [a, b]
theorem claim : Claim := fun _ X O h => by
  rcases h with h | ⟨rfl, rfl⟩
  · exact played h
  · have := @played mixed shake mixed_plays _
    rwa [holder_eq, helper_eq] at this
end Refine.GyreHelped.Store
