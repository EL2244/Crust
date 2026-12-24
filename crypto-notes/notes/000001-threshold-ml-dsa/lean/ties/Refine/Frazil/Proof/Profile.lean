import Refine.Frazil.Proof.Profile.Rows
import Refine.Frazil.Proof.Profile.Levels
/-! # The claims on profiles, arcs and requests -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile Form)
open frazil.items (Order)
open Refine.SeedEngine.Proof
open Refine.SeedEngine.Large (P)
variable {p : Profile}

theorem rows_holds : Rows := fun _ => ⟨valid_spec, row_spec, robust_spec, decode_spec, encode_spec, fun _ _ => rfl, fun _ _ => profileBytes_inj⟩
theorem second_senders_on (h : Tabled p) : Profile.second_senders p ⦃ r => r.val = secondSenders p ⦄ := by
  have := h.sizes
  have := usize_big
  unfold Profile.second_senders secondSenders
  rw [fixed_eq, bind_tc_ok]
  by_cases c : Fixed p <;> simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, bind_tc_ok]
  · unfold seed_engine.family.wide
    step*
    split <;> step*
  · step*
theorem signs_on (p : Profile) (j : Usize) (hj : j.val < 32) : Profile.signs p j ⦃ r => (r = true ↔ (Fixed p → p.signers.val.testBit j.val)) ⦄ := by
  unfold Profile.signs
  rw [fixed_eq, bind_tc_ok]
  by_cases c : Fixed p <;> simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
  · step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [decide_eq_true_eq, UScalar.eq_equiv, bit_val ha hb]
    cases p.signers.val.testBit j.val <;> simp
  · simp
theorem numbers_holds : Numbers := fun _ p h =>
  ⟨fits_spec p, all_on h, folds_on h, small_on h, fun s => slot_on s h, fun a ha => ⟨ring_spec p a ha, scale_spec p a⟩, held_on h,
    factor_spec p, spec_mono (cell_bits_spec p) fun _ e => e.1, cells_spec p, ahead_spec p, primes_on h, modulus_on h, lanes_on h,
    bundles_on h, fun d hd => spec_mono (first_cell_on d h hd) fun _ e => e.1, fixed_spec p, serves_on h.sizes.2.2.2.2.1, spreads_on h,
    sets_on h, late_all p, stored_lanes_on h, second_senders_on h, signs_on p⟩
theorem arcs_holds : Arcs := by
  intro W p h a b c ha hb hc
  have := usize_max W
  have := h.sizes
  exact ⟨arc_on a b h (by omega), ⟨arc_lt _ _, fun e => length_arc (by omega) e _⟩, garblers_on a b h (by omega),
    row_panel_on a b h (by omega), fun e => ⟨panel_on a b c h e (by omega), piece_on a b h e (by omega)⟩⟩
theorem orders_holds : Orders := by
  intro W p h
  have := usize_max W
  exact ⟨fun b => order_decode_on b h, fun _ _ => orderBytes_inj h, fun o => ⟨spec_mono (order_encode_spec o) fun _ e => e.1,
    order_fits_on o h, made_kits_spec o p⟩, fun c s hc hs => in_slot_on c s h (by omega) hs⟩

end Refine.Frazil.Proof
