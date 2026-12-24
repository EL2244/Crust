import Refine.Frazil.Proof.Profile.Calls
/-! # The calls that read a profile, on the rows on which any T holders sign -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile Form)
open frazil.items (Order)
open Refine.SeedEngine.Proof
open Refine.SeedEngine.Large (P)
variable {p : Profile}

theorem late_wide (h : Loose p) : Profile.impl.late p ⦃ r => r = p.f ⦄ := late_on h
theorem signs_wide (j : Usize) (h : Loose p) : Profile.signs p j ⦃ r => r = true ⦄ := by simp [signs_loose h]
theorem all_wide (h : Loose p) : Profile.all p ⦃ r => r.val = everyone p ⦄ := all_on h
theorem folds_wide (h : Loose p) : Profile.folds p ⦃ r => (r = true ↔ Folds p) ⦄ := folds_on h
theorem small_wide (h : Loose p) : Profile.small p ⦃ e => IsSmall e (deg p) ⦄ := small_on h
theorem slot_wide (s : Usize) (h : Loose p) (hs : s.val < p.slots.val) :
    Profile.slot p s ⦃ r => r.val = slotAt p s.val ∧ IsE (deg p) r (slotK p s.val) ⦄ := slot_on s h hs
theorem held_wide (h : Loose p) : Profile.held p ⦃ r => r.val = heldBits p ⦄ := held_on h
theorem primes_wide (h : Loose p) : Profile.primes p ⦃ r => nats r.val = primes p ⦄ := primes_on h
theorem modulus_wide (h : Loose p) : Profile.modulus p ⦃ r => r.val = m₀ p ⦄ := modulus_on h
theorem lanes_wide (h : Loose p) : Profile.lanes p ⦃ r => r.val = lanes p ⦄ := lanes_on h
theorem stored_lanes_wide (h : Loose p) : Profile.stored_lanes p ⦃ r => r.val = lanes p ⦄ := h.stored ▸ stored_lanes_on h
theorem bundles_wide (h : Loose p) : Profile.bundles p ⦃ r => r.val = bundles p ⦄ := bundles_on h
theorem first_cell_wide (d : U64) (h : Loose p) (hd : d.val < P) :
    Profile.first_cell p d ⦃ r => r.val = firstCell p d.val ∧ r.val < cells p ⦄ := first_cell_on d h hd
theorem arc_wide (a c : Usize) (h : Loose p) (hb : a.val + c.val ≤ Usize.max) :
    Profile.arc p a c ⦃ r => r.val = arc p a.val c.val ⦄ := arc_on a c h hb
theorem piece_wide (a k : Usize) (h : Loose p) (ha : a.val < 2) (hk : 1536 * (k.val + 1) ≤ Usize.max) :
    Profile.piece p a k ⦃ x y => x.val = cut p (places a.val) k.val ∧ y.val = cut p (places a.val) (k.val + 1) ⦄ := piece_on a k h ha hk
theorem panel_wide (a x k : Usize) (h : Loose p) (ha : a.val < 2) (hb : x.val + k.val + 32 ≤ Usize.max) :
    Profile.panel p a x k ⦃ r => r.val = panel p a.val x.val k.val ⦄ := panel_on a x k h ha hb
theorem garblers_wide (τ a : Usize) (h : Loose p) (hb : τ.val + 11 * a.val + 32 ≤ Usize.max) :
    Profile.garblers p τ a ⦃ r => r.val = garblers p τ.val a.val ⦄ := garblers_on τ a h hb
theorem row_panel_wide (τ a : Usize) (h : Loose p) (hb : τ.val + 11 * a.val + 32 ≤ Usize.max) :
    Profile.row_panel p τ a ⦃ r => r.val = rowPanel p τ.val a.val ⦄ := row_panel_on τ a h hb
theorem in_slot_wide (count s : Usize) (h : Loose p) (hc : count.val + 32 ≤ Usize.max) (hs : s.val < p.slots.val) :
    items.in_slot count p.slots s ⦃ r => r.val = inSlot p count.val s.val ⦄ := in_slot_on count s h hc hs
theorem order_fits_wide (o : Order) (h : Loose p) : Order.fits o p ⦃ r => (r = true ↔ Admits p o) ⦄ := order_fits_on o h

end Refine.Frazil.Proof
