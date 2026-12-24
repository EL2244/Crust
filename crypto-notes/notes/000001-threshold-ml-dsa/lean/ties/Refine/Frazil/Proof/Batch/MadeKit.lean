import Refine.Frazil.Proof.Batch.MadeScale
/-! # The kits of a batch -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order Made)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (word)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)
open Refine.Frazil.Proof
variable {p : Profile} [X : Ext]

theorem kit_loop_spec (r : Run) (t n : Usize) (w : ℕ) (h : Loose p) (v : alloc.vec.Vec Wire) (out : alloc.vec.Vec U8) {z y u}
    (hn : v.val.length = n.val ∧ out.val.length = n.val) (hw : w < 2 ^ 20) (ht : t.val < 64 * w)
    (hv : ∀ x ∈ v.val, (packedBits r.store.points x).length = deg p * w) :
    batch.Batch.kit_loop ⟨0#usize, n⟩ r z p.form p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds p.cheaters p.signers p.firm p.guards p.levers
      y t v u out ⦃ y =>
      List.Forall₂ (fun b x => IsE (deg p) b (lane (deg p) w (packedBits r.store.points x) t.val)) y.val v.val ⦄ := by
  have dg := h.deg_le
  unfold batch.Batch.kit_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U8) => y.val.length = n.val ∧ ∀ j < k, ∀ b ∈ y.val[j]?, ∀ x ∈ v.val[j]?,
    IsE (deg p) b (lane (deg p) w (packedBits r.store.points x) t.val)) _ _ _ _ (by simp) ⟨hn.2, by simp⟩ ?_ ?_
  · rintro j it it' y hj e ⟨l, I⟩
    simp only [batch.Batch.kit_loop.body, e, bind_tc_ok]
    obtain ⟨x, hx⟩ : ∃ x, v.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have xl := hv x (List.mem_of_getElem? hx)
    have ne : packedBits r.store.points x ≠ [] := fun e => by
      rw [e, List.length_nil] at xl
      have : 0 < deg p * w := Nat.mul_pos (by omega) (by omega)
      omega
    step with fixed_spec p as ⟨fx, hfx⟩
    rw [if_neg (mt hfx.1 h.loose)]
    simp only [bind_assoc_eq]
    step with at_eq v j hx as ⟨x', ex⟩
    subst x'
    step with bits_spec r x (packedBits_lt ne) as ⟨s, es⟩
    step with small_on h.toTabled as ⟨E, hE⟩
    step with point_spec s E.m t w (hE.2.1 ▸ hE.1) (by rw [es, xl, hE.2.1]) hw ht as ⟨b, hb⟩
    rw [hE.2.1, es] at hb
    step as ⟨old, back, eo, eb⟩
    subst back
    refine ⟨_, rfl, by simpa using l, fun i hi b' hb' x' hx' => ?_⟩
    by_cases c : i = j.val
    · subst c
      obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
      obtain rfl : b = b' := by simpa [show j.val < y.val.length by omega] using hb'
      exact hb
    · exact I i (by omega) b' (by simpa [List.getElem?_set_ne (Ne.symm c)] using hb') x' hx'
  · rintro it it' y e ⟨l, I⟩
    simp only [batch.Batch.kit_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, List.forall₂_iff_get.2 ⟨by omega, fun j h₁ h₂ => ?_⟩⟩
    exact I j (by omega) _ (List.getElem?_eq_getElem h₁) _ (List.getElem?_eq_getElem h₂)

theorem kit_spec (W : Words64) (B : batch.Batch) (y : Usize) (h : Loose p) (ho : Admits p B.order) (hy : y.val < madeKits p B.order)
    (S : Shaped p B.order B.layout) (R : Passed p B.order B.layout B.run) (hm : Sized (madeKits p B.order) (m₀ p) B.drawn.masks.val) :
    batch.Batch.kit B p y ⦃ x => FitKit p (cells p) x ∧ x.slot.val = y.val % p.slots.val ∧
      ∀ l ∈ B.layout.kits.val[y.val % p.slots.val]?, MadeKit p B B.run y.val l x ⦄ := by
  obtain ⟨s1, s2, s3⟩ := slot_of h hy
  have sz := h.sizes
  have mk : madeKits p B.order ≤ 512 := by have := ho.1; have := ho.2.1; unfold madeKits; split <;> omega
  have ki := (inSlot_le (p := p) h (madeKits p B.order) (y.val % p.slots.val)).trans mk
  obtain ⟨l, hl⟩ : ∃ l, B.layout.kits.val[y.val % p.slots.val]? = some l :=
    ⟨_, List.getElem?_eq_getElem (by rw [S.slots.2.1]; omega)⟩
  obtain ⟨hs, hv⟩ := R.kits _ (List.mk_mem_zipIdx_iff_getElem?.2 hl)
  dsimp only [kitsIn] at hs hv
  have ne : numbers B.run.store.publics l.shown ≠ [] := fun e => by
    have := hs.1; rw [e, List.length_nil] at this; have := Nat.zero_lt_of_lt s3; omega
  have vl := (S.kits l (List.mem_of_getElem? hl)).2.2
  have ml := hm.1
  unfold batch.Batch.kit
  step with modulus_on h.toTabled as ⟨i, hi⟩
  step with modulus_new W i hi as ⟨M, hM⟩
  step as ⟨slot, hslot⟩
  step as ⟨t, ht⟩
  step with at_eq _ slot (hslot ▸ hl) as ⟨n, hn⟩
  subst n
  step with public_wide_spec _ _ (numbers_lt ne) as ⟨s, es⟩
  have sl : s.val.length = inSlot p (madeKits p B.order) (y.val % p.slots.val) := es ▸ hs.1
  step as ⟨e, he⟩
  step with pow_spec profile.CIRCLE (by simp) as ⟨i2, hi2⟩
  rw [CIRCLE_val] at hi2
  step with Draw.scaled_spec hM e i2 (by rw [hi2]; positivity) as ⟨shown, hsh⟩
  step as ⟨a, ha⟩
  have m0 : 0 < m₀ p := by have := m₀_le p; omega
  have al : a.val < m₀ p := hm.2 a (ha ▸ List.getElem_mem _)
  step with Draw.add_spec hM a shown al (hsh ▸ Nat.mod_lt _ m0) as ⟨mask, hmask⟩
  step as ⟨c, hc⟩
  step as ⟨z, hz, zl⟩
  step as ⟨c', hc'⟩
  step with kit_loop_spec B.run t c' ((inSlot p (madeKits p B.order) (y.val % p.slots.val) + 63) / 64) h l.verdicts z
    ⟨by omega, by scalar_tac⟩ (by omega) (by omega) hv as ⟨bits, hbits⟩
  refine ⟨⟨by dsimp only; omega, hmask ▸ Nat.mod_lt _ m0, hbits.length_eq.trans vl, fun b hb => ?_⟩, hslot, fun l' hl' => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    exact (List.forall₂_iff_get.1 hbits).2 j hj (hbits.length_eq ▸ hj) |>.1
  · obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
    refine ⟨hslot, ?_, ht ▸ hbits⟩
    haveI : NeZero (m₀ p) := ⟨m0.ne'⟩
    have el : e.val < 2 ^ 22 := hs.2 e (es ▸ he ▸ List.getElem_mem _)
    have ea : (nats (B.drawn.masks.val.drop y.val))[0]! = a.val := by
      rw [getElem!_pos _ _ (by simp; omega), ha]; simp [nats]
    have ee : (nats ((numbers B.run.store.publics l.shown).drop (y.val / p.slots.val)))[0]! = e.val := by
      rw [← es, ← ht, getElem!_pos _ _ (by simp; omega), he]; simp [nats]
    simp only [plusScaled, residues, List.range_one, List.map_cons, List.map_nil, ea, ee, ZMod.val_natCast, near,
      Nat.mod_eq_of_lt el]
    rw [hmask, hsh, hi2, Nat.add_mod_mod]

end Refine.Frazil.Batch
