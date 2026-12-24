import Refine.Frazil.Proof.Families
import Refine.Frazil.Proof.Profile.Loose
/-! # Panels and garblers on all rows -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile Form)
open frazil.items (Order)
open Refine.SeedEngine.Proof
open Refine.SeedEngine.Large (P)
variable {p : Profile}

theorem _root_.Refine.Frazil.Served.loose (h : Served p) (c : ¬ Fixed p) : Loose p := ⟨h.toTabled, c⟩
theorem arcIn_under {U n : ℕ} (hU : U < 2 ^ n) (a c : ℕ) (h0 : c ≠ 0 → 0 < (rising U).length) : arcIn U a c < 2 ^ n := by
  refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
  rw [testBit_arcIn, decide_eq_false_iff_not]
  rintro ⟨i, hi, e⟩
  have h0 := h0 (by omega)
  rw [getElem!_pos (rising U) _ (Nat.mod_lt _ h0)] at e
  have := rising_lt hU (List.getElem_mem (Nat.mod_lt (a + i) h0))
  omega
theorem signers_length (h : Served p) (c : Fixed p) : (rising p.signers.val).length = p.t.val := by rw [rising_length, (h.served c).2.2]
theorem late_le (h : Served p) : 1 ≤ late p ∧ late p ≤ 10 ∧ 2 * late p + 1 ≤ p.n.val := by
  have := h.late_eq; have := h.sizes; omega
/-- The degree after the message, as a word. -/
def lateWord (p : Profile) : Usize := if Fixed p then p.cheaters else p.f
theorem late_run (p : Profile) : Profile.impl.late p = ok (lateWord p) := by
  unfold Profile.impl.late lateWord; rw [fixed_eq, bind_tc_ok]; split_ifs <;> simp_all
theorem lateWord_val (p : Profile) : (lateWord p).val = late p := by unfold lateWord late; split_ifs <;> rfl
theorem panel_all (W : Words64) (a x k : Usize) (h : Served p) (ha : a.val < 2) (hx : x.val < 2 ^ 32) (hk : k.val < 2 ^ 32) :
    Profile.panel p a x k ⦃ r => r.val = panel p a.val x.val k.val ⦄ := by
  have := usize_max W
  by_cases c : Fixed p
  · rw [panel, if_pos c]
    exact ((circles_holds W p h.toTabled (h.served c) a x k (by omega) hx hk).2.2.2.2.2 ha).1
  · exact panel_on a x k (h.loose c) ha (by omega)
theorem garblers_all (W : Words64) (τ a : Usize) (h : Served p) (hτ : τ.val < 2 ^ 32) (ha : a.val < 2 ^ 32) :
    Profile.garblers p τ a ⦃ r => r.val = garblers p τ.val a.val ⦄ := by
  have := usize_max W
  by_cases c : Fixed p
  · rw [garblers, if_pos c]
    exact (circles_holds W p h.toTabled (h.served c) τ a a hτ ha ha).2.1
  · exact garblers_on τ a (h.loose c) (by omega)
theorem row_panel_all (W : Words64) (τ a : Usize) (h : Served p) (hτ : τ.val < 2 ^ 32) (ha : a.val < 2 ^ 32) :
    Profile.row_panel p τ a ⦃ r => r.val = rowPanel p τ.val a.val ⦄ := by
  have := usize_max W
  by_cases c : Fixed p
  · rw [rowPanel, if_pos c]
    exact (circles_holds W p h.toTabled (h.served c) τ a a hτ ha ha).2.2.1
  · exact row_panel_on τ a (h.loose c) (by omega)
theorem panel_under (h : Served p) (a x k : ℕ) : panel p a x k < 2 ^ p.n.val := by
  by_cases c : Fixed p
  · obtain ⟨-, lt, card⟩ := h.served c
    have z := h.sizes
    have l := h.late_eq
    have len := signers_length h c
    have sub : members p.signers.val ⊆ Finset.range p.n.val := fun x hx => Finset.mem_range.2 (member_lt lt hx)
    have lr : (rising (everyone p - p.signers.val)).length = p.n.val - p.t.val := by
      rw [rising_length, members_rest (by omega) lt, Finset.card_sdiff_of_subset sub, Finset.card_range, card]
    rw [panel, if_pos c]
    refine Nat.or_lt_two_pow (arcIn_under lt _ _ fun _ => by omega)
      (arcIn_under ((Nat.sub_le ..).trans_lt (everyone_lt p)) _ _ fun e => by unfold helpers at e; omega)
  · exact panel_lt (h.loose c) ..
theorem garblers_facts (h : Served p) (τ a : ℕ) : garblers p τ a < 2 ^ p.n.val ∧ (rising (garblers p τ a)).length = late p + 1 ∧
    rowPanel p τ a < 2 ^ p.n.val ∧ ∀ j, (garblers p τ a).testBit j → (rowPanel p τ a).testBit j := by
  by_cases c : Fixed p
  · have lt := (h.served c).2.1
    have l := h.late_eq
    have len := signers_length h c
    rw [garblers, rowPanel, if_pos c, if_pos c, signedGarblers, signedRows]
    refine ⟨arcIn_under lt _ _ fun _ => by omega, by rw [rising_length, card_arcIn (by omega)], arcIn_under lt _ _ fun _ => by omega, fun j => ?_⟩
    simp only [testBit_arcIn, decide_eq_true_eq]
    exact fun ⟨i, hi, e⟩ => ⟨i, by omega, e⟩
  · have h' := h.loose c
    refine ⟨garblers_lt h' .., h'.late ▸ (length_garblers h' τ a).1, rowPanel_lt h' .., fun j => ?_⟩
    simp only [garblers_loose h', rowPanel_loose h', testBit_arc, decide_eq_true_eq]
    exact fun ⟨x, i, hi, e⟩ => ⟨x, i, by omega, e⟩
theorem signs_all (p : Profile) (j : Usize) (hj : j.val < 32) : Profile.signs p j ⦃ r => (r = true ↔ (Fixed p → p.signers.val.testBit j.val)) ⦄ := by
  unfold Profile.signs
  rw [fixed_eq, bind_tc_ok]
  by_cases c : Fixed p
  · simp only [c, decide_true, if_true, forall_const]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have := bit_val ha hb
    rw [decide_eq_true_eq, UScalar.eq_equiv, this]
    cases p.signers.val.testBit j.val <;> simp
  · simp [c]

/-! ## The other calls -/
theorem all_served (h : Served p) : Profile.all p ⦃ r => r.val = everyone p ⦄ := all_on h.toTabled
theorem folds_served (h : Served p) : Profile.folds p ⦃ r => (r = true ↔ Folds p) ⦄ := folds_on h.toTabled
theorem small_served (h : Served p) : Profile.small p ⦃ e => IsSmall e (deg p) ⦄ := small_on h.toTabled
theorem slot_served (s : Usize) (h : Served p) (hs : s.val < p.slots.val) :
    Profile.slot p s ⦃ r => r.val = slotAt p s.val ∧ IsE (deg p) r (slotK p s.val) ⦄ := slot_on s h.toTabled hs
theorem held_served (h : Served p) : Profile.held p ⦃ r => r.val = heldBits p ⦄ := held_on h.toTabled
theorem primes_served (h : Served p) : Profile.primes p ⦃ r => nats r.val = primes p ⦄ := primes_on h.toTabled
theorem modulus_served (h : Served p) : Profile.modulus p ⦃ r => r.val = m₀ p ⦄ := modulus_on h.toTabled
theorem lanes_served (h : Served p) : Profile.lanes p ⦃ r => r.val = lanes p ⦄ := lanes_on h.toTabled
theorem bundles_served (h : Served p) : Profile.bundles p ⦃ r => r.val = bundles p ⦄ := bundles_on h.toTabled
theorem first_cell_served (d : U64) (h : Served p) (hd : d.val < P) :
    Profile.first_cell p d ⦃ r => r.val = firstCell p d.val ∧ r.val < cells p ⦄ := first_cell_on d h.toTabled hd
theorem arc_served (a c : Usize) (h : Served p) (hb : a.val + c.val ≤ Usize.max) :
    Profile.arc p a c ⦃ r => r.val = arc p a.val c.val ⦄ := arc_on a c h.toTabled hb
theorem piece_served (a k : Usize) (h : Served p) (ha : a.val < 2) (hk : 1536 * (k.val + 1) ≤ Usize.max) :
    Profile.piece p a k ⦃ x y => x.val = cut p (places a.val) k.val ∧ y.val = cut p (places a.val) (k.val + 1) ⦄ := piece_on a k h.toTabled ha hk
theorem in_slot_served (count s : Usize) (h : Served p) (hc : count.val + 32 ≤ Usize.max) (hs : s.val < p.slots.val) :
    items.in_slot count p.slots s ⦃ r => r.val = inSlot p count.val s.val ⦄ := in_slot_on count s h.toTabled hc hs
theorem order_fits_served (o : Order) (h : Served p) : Order.fits o p ⦃ r => (r = true ↔ Admits p o) ⦄ := order_fits_on o h.toTabled

end Refine.Frazil.Proof
