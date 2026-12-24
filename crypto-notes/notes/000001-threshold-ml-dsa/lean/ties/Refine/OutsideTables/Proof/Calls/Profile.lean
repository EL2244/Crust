import Refine.OutsideTables.Proof.Profile
import Rust.OutsideTables.Funs.Rule
/-! # The calls on profiles and orders, one by one -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open Common (Bytes)

theorem umax (W : Words64) : Usize.max = 18446744073709551615 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]; norm_num
theorem holds_eq (without r : U64) : rule.holds without r = ok true := by simp [rule.holds]
variable (W : Words64) {p : Profile} (h : Row p)
include W
theorem valid_spec (p) : Profile.valid p ⦃ r => (r = true ↔ Row p) ⦄ := ((rows_holds W).1 p).1
theorem encode_spec (p) : Profile.encode p ⦃ r => bytes r.val = profileBytes p ⦄ := ((rows_holds W).1 p).2.1
theorem profile_fits_spec (p t) : Profile.fits p t ⦃ r => (r = true ↔ Frazil.Serves t p.inner) ⦄ := ((rows_holds W).1 p).2.2 t
theorem set_spec (h : Row p) (l : Slice Usize) (hl : ∀ a ∈ nats l.val, a < 32) : profile.set l ⦃ r => r.val = setOf (nats l.val) ⦄ :=
  (numbers_holds W p h).2.2.2.2.2.2.2.2.1 l hl
include h
theorem parties_spec : Profile.parties p ⦃ r => r.val = parties p ⦄ := (numbers_holds W p h).1
theorem slots_spec : Profile.slots p ⦃ r => r.val = slots p ⦄ := (numbers_holds W p h).2.1
theorem keepers_spec : Profile.keepers p ⦃ r => r.val = keepers p ⦄ := (numbers_holds W p h).2.2.1
theorem rows_spec : Profile.rows p ⦃ r => r.val = rows p ⦄ := (numbers_holds W p h).2.2.2.1
theorem wires_spec : Profile.wires p ⦃ r => IsLens r (wireLens p) ⦄ := (numbers_holds W p h).2.2.2.2.1
theorem products_spec : Profile.products p ⦃ r => IsLens r (productLens p) ⦄ := (numbers_holds W p h).2.2.2.2.2.1
theorem arc_spec (a b : Usize) (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) : Profile.arc p a b ⦃ r => nats r.val = arc p a.val b.val ⦄ :=
  ((numbers_holds W p h).2.2.2.2.2.2.1 a b ha hb).1
theorem makers_spec (a b : Usize) (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) :
    Profile.makers_of p a b ⦃ r => nats r.val = makersOf p 1 a.val b.val ⦄ := ((numbers_holds W p h).2.2.2.2.2.2.1 a b ha hb).2.1
theorem keepers_of_spec (a b : Usize) (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) :
    Profile.keepers_of p a b ⦃ r => nats r.val = keepersOf p a.val b.val ⦄ := ((numbers_holds W p h).2.2.2.2.2.2.1 a b ha hb).2.2.1
theorem senders_spec (a b : Usize) (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) :
    Profile.senders p a b ⦃ r => nats r.val = sendersOf p a.val b.val ⦄ := ((numbers_holds W p h).2.2.2.2.2.2.1 a b ha hb).2.2.2
theorem enrollers_spec (S : U64) : Profile.enrollers p S ⦃ r => nats r.val = enrollers p S.val ⦄ := ((numbers_holds W p h).2.2.2.2.2.2.2.1 S).1
theorem admits_spec (S : U64) : Profile.admits p S ⦃ r => (r = true ↔ Admitted p S.val) ⦄ := ((numbers_holds W p h).2.2.2.2.2.2.2.1 S).2.1
theorem numbers_spec (S : U64) : Profile.numbers p S ⦃ r => nats r.val = numbers p S.val ⦄ := ((numbers_holds W p h).2.2.2.2.2.2.2.1 S).2.2
theorem arc_nodup (x c) (hc : c ≤ p.m.val) : (arc p x c).Nodup := ((numbers_holds W p h).2.2.2.2.2.2.2.2.2.1 x c hc).1
theorem arc_all : arc p 0 p.m.val = everyone p := (numbers_holds W p h).2.2.2.2.2.2.2.2.2.2.1
theorem inner_slots : p.inner.slots.val = slots p := (numbers_holds W p h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem order_decode_spec (b : Slice U8) : Order.decode p b ⦃ r => Matches (· = ·) r (orderOf p (bytes b.val)) ⦄ := (orders_holds W p h).1 b
theorem order_fits_spec (o) : Order.fits o p ⦃ r => (r = true ↔ Fits p o) ⦄ := ((orders_holds W p h).2.2 o).2.1
theorem inner_eq (o) : Order.inner o = ok (inner o) := ((orders_holds W p h).2.2 o).1
theorem fits_admits {o} (f : Fits p o) : Frazil.Admits p.inner (inner o) := ((orders_holds W p h).2.2 o).2.2.1 f
theorem order_encode_spec (o) (salts : Slice U8) (hs : salts.val.length < 2 ^ 60) :
    Order.encode o salts ⦃ r => bytes r.val = orderBytes o ++ bytes salts.val ⦄ := ((orders_holds W p h).2.2 o).2.2.2 salts hs
omit W in
/-- The sizes of a row. -/
theorem sizes : 1 ≤ p.h.val ∧ p.h.val ≤ 8 ∧ 2 * p.h.val + 1 ≤ p.m.val ∧ p.m.val ≤ 25 ∧ 2 ≤ p.t.val ∧ p.t.val ≤ p.n.val ∧ p.n.val ≤ 64 ∧
    1 ≤ slots p ∧ slots p ≤ 9 ∧ keepers p = p.h.val + 1 ∧ keepers p ≤ makers p 0 ∧ makers p 0 ≤ makers p 1 ∧ makers p 1 ≤ p.m.val ∧
    makers p 1 ≤ 17 ∧ 11 ≤ p.digits.val ∧ p.digits.val ≤ 13 ∧ parties p = p.m.val + p.n.val := by
  have a := h.sizes; have b := h.holders
  obtain ⟨x, y, e⟩ : ∃ x y, p.makers.val = [x, y] := by
    have := p.makers.property
    match h : p.makers.val, this with
    | [x, y], _ => exact ⟨x, y, rfl⟩
  simp only [slots, keepers, makers, parties, e, nats, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at a ⊢
  unfold table at a
  split at a <;> simp_all
omit W h in
theorem arc_lt (hm : 0 < p.m.val) {x c a} (ha : a ∈ arc p x c) : a < p.m.val := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  exact Nat.mod_lt _ hm
omit W h in
@[simp] theorem arc_length (x c) : (arc p x c).length = c := by simp [arc]
omit W h in
theorem numbers_lt {S j} (hj : j ∈ numbers p S) : p.m.val ≤ j ∧ j < parties p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
  have := List.mem_range.1 (List.mem_filter.1 hi).1
  unfold parties; omega

end Refine.OutsideTables.Proof
