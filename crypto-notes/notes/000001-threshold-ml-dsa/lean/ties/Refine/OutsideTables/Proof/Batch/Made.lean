import Refine.OutsideTables.Proof.Batch.Step
/-! # What a batch has made -/
noncomputable section
namespace Refine.OutsideTables.Proof.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.batch (Lift Nonces Kits Layout)
open outside_tables.key (Share)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Source Loose Admits Sized planes places deg ringBits madeKits inSlot)
open Refine.Frazil.Proof hiding rows_holds numbers_holds orders_holds
open Refine.Frazil.Batch hiding worked Drawn IsMade Starts Steps Finishes form_nonces_spec cover_spec nonces_spec kits_spec AfterNonces AfterKits begin_spec keys_loop rest_spec all_odd_spec attempt_spec kit_spec kit_loop_spec made_spec attempts_loop kits_loop
open Refine.Frazil.Script renaming vec → toVec
open outside_tables.batch (Made)
open Refine.Frazil (IsModulus residues cells)
open _root_.MoulinTables.Two (near)
set_option linter.unusedSimpArgs false
variable {p : profile.Profile}

theorem ring17 (row : Row p) : ringBits p.inner 0 = 17 ∧ cells p.inner = 128 :=
  let h := row.base.1.toLoose.toTabled.cells_three row.base.2.1; ⟨by rw [h.2.2, row.base.1.bare.half], h.1⟩
theorem modulusP (W : Words64) (x : U64) (h : x.val = P) : frazil.draw.Modulus.new x ⦃ r => IsModulus r P ⦄ :=
  h ▸ Frazil.Draw.new_spec W x (h ▸ Draw.P_range.1) (h ▸ Draw.P_range.2)
theorem holds_sized {n : ℕ} {l : List U64} {v : ℕ → Fp} (h : Holds n l v) : Sized n P l := sized_of (by norm_num [P]) h
/-- Values that a vector has are its values. -/
theorem has_vals {l x v} (h : Has l x v) : Has l x (vals x) := by
  obtain ⟨a, b⟩ := h
  refine ⟨?_, ?_⟩
  · rw [vals, a]
    refine List.map_congr_left fun i hi => ?_
    simp [OutsideTables.cast, residues, getElem!_pos, List.mem_range.1 hi]
  · rw [vals, b]
    refine List.map_congr_left fun i hi => ?_
    simp [List.mem_range.1 hi]
/-- The points of attempt y, and its second form. -/
def Points (p : profile.Profile) (B : batch.Batch) (y : ℕ) (x : Array (alloc.vec.Vec U64) 2#usize) : Prop :=
  (∀ a < 2, Sized (deg p.inner * places a) (2 ^ ringBits p.inner a) (x.val[a]!).val) ∧ ∀ a < 2, ∀ v ∈ B.x.val.val[y % slots p]?,
    nats (x.val[a]!).val = planes (places a) fun i => laneG (deg p.inner) (ringBits p.inner a)
      (places a * tries p.inner (inner B.order) (y % slots p)) (v.val[a]!).val (places a * (y / slots p) + i)
def Second (p : profile.Profile) (B : batch.Batch) (y : ℕ) (d u : alloc.vec.Vec U64) : Prop := Sized 256 P u.val ∧
  ∀ l ∈ B.layout.nonces.val[y % slots p]?, nats u.val =
    plusScaled P (2 ^ ringBits p.inner 0) 256 d.val ((Frazil.Batch.numbers B.run.store.publics l.shown).drop (256 * (y / slots p)))
/-- The wires and the verdict bits of kit y. -/
def Kit (p : profile.Profile) (B : batch.Batch) (y : ℕ) (d w : forms.Both) (b : alloc.vec.Vec U8) : Prop :=
  Has (wireLens p) w (vals w) ∧ Sized 128 (2 ^ deg p.inner) b.val ∧ ∀ l ∈ B.layout.kits.val[y % slots p]?,
    let e : ℕ := near P ((nats (Frazil.Batch.numbers B.run.store.publics l.shown))[y / slots p]! : ZMod (2 ^ 22))
    Has (wireLens p) w (vals d + (Pi.single 0 (e : Fp), 0)) ∧
    List.Forall₂ (fun b w => IsE (deg p.inner) b (lane (deg p.inner) ((kitsIn p.inner (inner B.order) (y % slots p) + 63) / 64)
      (packedBits B.run.store.points w) (y / slots p))) b.val l.verdicts.val

theorem attempt_spec (W : Words64) (B : batch.Batch) (y : Usize) (out : Made) (row : Row p) (f : Fits p B.order) (hy : y.val < count B.order 0)
    (S : Shaped p.inner (inner B.order) B.layout) (R : Passed p.inner (inner B.order) B.layout B.run) (F : Nonces p B) {d}
    (hd : out.u.val[y.val]? = some d) (sd : Sized 256 P d.val) (hout : out.x.val.length < 2 ^ 30) :
    batch.Batch.attempt B p.inner y out ⦃ out' => ∃ x u, out' = { out with x := out'.x, u := out.u.set y u } ∧ out'.x.val = out.x.val ++ [x] ∧
      Points p B y.val x ∧ Second p B y.val d u ⦄ := by
  have h : Loose p.inner := row.base.1.toLoose
  have eκ := inner_slots W row
  have ea := (inner_counts B.order).1
  obtain ⟨s1, s2, s3⟩ := slot_of h (ea ▸ hy : y.val < (inner B.order).attempts.val)
  have sz := h.sizes
  have rb := ringBits_le p.inner
  have a128 := f.1
  have bg := big
  obtain ⟨v, hv⟩ : ∃ v, B.x.val.val[y.val % p.inner.slots.val]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by rw [F.1, S.slots.1]; omega)⟩
  have vl := F.2 _ (List.mk_mem_zipIdx_iff_getElem?.2 hv)
  dsimp only [tries] at vl
  obtain ⟨l, hl⟩ : ∃ l, B.layout.nonces.val[y.val % p.inner.slots.val]? = some l :=
    ⟨_, List.getElem?_eq_getElem (by rw [S.slots.1]; omega)⟩
  have hs := R.nonces _ (List.mk_mem_zipIdx_iff_getElem?.2 hl)
  dsimp only [tries] at hs
  have ne : Frazil.Batch.numbers B.run.store.publics l.shown ≠ [] := fun e => by
    have := hs.1; rw [e, List.length_nil] at this; have := Nat.zero_lt_of_lt s3; omega
  unfold batch.Batch.attempt
  simp only [add_scaled_eq, part_eq]
  step with small_on h.toTabled as ⟨E, hE⟩
  have em : E.m.val = deg p.inner := hE.2.1
  have dm : Degree E.m.val := em ▸ hE.1
  step as ⟨slot, hslot⟩
  step as ⟨t, ht⟩
  rw [SeedEngine.Proof.Gr.aget B.order.counts 0#usize (by simp), bind_tc_ok]
  refine spec_bind (in_slot_on (inner B.order).attempts slot h.toTabled (by omega) (by omega)) fun c hc => ?_
  rw [hslot] at hc
  step with at_eq _ slot (hslot ▸ hl) as ⟨n, hn⟩
  subst n
  step with public_wide_spec _ _ (Frazil.Batch.numbers_lt ne) as ⟨s, es⟩
  have sl : s.val.length = 256 * inSlot p.inner (inner B.order).attempts.val (y.val % p.inner.slots.val) := es ▸ hs.1
  have sm := s.property
  step as ⟨i1, hi1⟩
  step as ⟨shown, e1, e2⟩
  refine spec_bind Frazil.Draw.inP.1 fun i2 hi2 => spec_bind (modulusP W i2 hi2) fun M hM => ?_
  step with at_mut _ y hd as ⟨oa, back, ho, hb⟩
  subst oa back
  have ul := sd.1
  step as ⟨s1, back1, a1, a2, a3⟩
  step as ⟨i3, hi3⟩
  step with pow_spec i3 (by omega) as ⟨i4, hi4⟩
  have e3 : s1.val = d.val := by rw [a1, List.slice, List.drop_zero, List.take_of_length_le (by omega)]
  have e4 : shown.val = (Frazil.Batch.numbers B.run.store.publics l.shown).drop (256 * (y.val / p.inner.slots.val)) := by rw [e1, es, hi1, ht]
  have e5 : i4.val = 2 ^ ringBits p.inner 0 := by rw [hi4, hi3]
  step with add_scaled_spec hM s1 shown i4 (by rw [e5]; positivity) (e3 ▸ sd.2)
    ⟨by rw [e3, e4, List.length_drop, hs.1]; omega, fun e he => e5 ▸ hs.2 e (List.mem_of_mem_drop (e4 ▸ he))⟩ as ⟨s2, h2⟩
  rw [e3, e4, e5, ul] at h2
  have l2 : s2.val.length = d.val.length := by rw [← nats_length, h2, plusScaled_length, ul]
  have u2 : nats (back1 s2).val = plusScaled P (2 ^ ringBits p.inner 0) 256 d.val
      ((Frazil.Batch.numbers B.run.store.publics l.shown).drop (256 * (y.val / p.inner.slots.val))) := by rw [a3, set_whole l2, h2]
  step as ⟨xs, exs⟩
  subst xs
  step with at_eq _ slot (hslot ▸ hv) as ⟨a, ea⟩
  subst a
  rw [SeedEngine.Proof.Gr.aget v 0#usize (by simp), bind_tc_ok]
  step with places_spec 0#usize (by simp) as ⟨l0, hl0⟩
  step as ⟨n0, hn0⟩
  step with part_spec (v.val[(0#usize).val]!).deref t c l0 E.m n0 dm (by omega) (by omega) (by have := places_le 0; omega)
    (by rw [em, hl0, hc, Rust.deref_val]; exact vl 0 (by omega)) as ⟨first, k1⟩
  step as ⟨xs, exs⟩
  subst xs
  step with at_eq _ slot (hslot ▸ hv) as ⟨a, ea⟩
  subst a
  rw [SeedEngine.Proof.Gr.aget v 1#usize (by simp), bind_tc_ok]
  step with places_spec 1#usize (by simp) as ⟨l1, hl1⟩
  step as ⟨n1, hn1⟩
  step with part_spec (v.val[(1#usize).val]!).deref t c l1 E.m n1 dm (by omega) (by omega) (by have := places_le 1; omega)
    (by rw [em, hl1, hc, Rust.deref_val]; exact vl 1 (by omega)) as ⟨second, k2⟩
  step as ⟨v6, h6⟩
  have k1 : nats first.val = planes (places 0) fun i => laneG (deg p.inner) (ringBits p.inner 0)
      (places 0 * tries p.inner (inner B.order) (y.val % p.inner.slots.val)) (v.val[0]!).val (places 0 * (y.val / p.inner.slots.val) + i) := by
    revert k1; rw [em, hl0, hn0, hc, ht, Rust.deref_val]; exact id
  have k2 : nats second.val = planes (places 1) fun i => laneG (deg p.inner) (ringBits p.inner 1)
      (places 1 * tries p.inner (inner B.order) (y.val % p.inner.slots.val)) (v.val[1]!).val (places 1 * (y.val / p.inner.slots.val) + i) := by
    revert k2; rw [em, hl1, hn1, hc, ht, Rust.deref_val]; exact id
  rw [eκ] at k1 k2 u2 hv hl
  refine ⟨_, _, rfl, h6, ⟨fun a ha => ?_, fun a ha v' hv' => ?_⟩, sized_of (by norm_num [P]) u2, fun l' hl' => ?_⟩
  · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · exact sized_planes h.degree.1 (by omega) k1
    · exact sized_planes h.degree.1 (by omega) k2
  · obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv')
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    exacts [k1, k2]
  · obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
    exact u2

theorem kit_loop_spec {p : Profile} (r : Run) (y t n : Usize) (w : ℕ) (h : Loose p) (v : alloc.vec.Vec Wire) (out : alloc.vec.Vec (alloc.vec.Vec U8)) {b}
    (hb : out.val[y.val]? = some b) (hn : v.val.length = n.val ∧ b.val.length = n.val) (hw : w < 2 ^ 20) (ht : t.val < 64 * w)
    (hv : ∀ x ∈ v.val, (packedBits r.store.points x).length = deg p * w) :
    batch.Batch.kit_loop ⟨0#usize, n⟩ r p.form p.t p.n p.f p.slots p.panels p.digits p.row p.last p.level p.late p.seeds p.cheaters p.signers
      p.firm p.guards p.levers y out v t ⦃ z => ∃ b' : alloc.vec.Vec U8, z.val = out.val.set y.val b' ∧
      List.Forall₂ (fun b x => IsE (deg p) b (lane (deg p) w (packedBits r.store.points x) t.val)) b'.val v.val ⦄ := by
  have dg := h.deg_le
  obtain ⟨yl, eb⟩ := List.getElem?_eq_some_iff.1 hb
  unfold batch.Batch.kit_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U8)) => ∃ u : alloc.vec.Vec U8, z.val = out.val.set y.val u ∧ u.val.length = n.val ∧
    ∀ j < k, ∀ b ∈ u.val[j]?, ∀ x ∈ v.val[j]?, IsE (deg p) b (lane (deg p) w (packedBits r.store.points x) t.val)) _ _ _ _ (by simp)
    ⟨b, by rw [← eb, List.set_getElem_self], hn.2, by simp⟩ ?_ ?_
  · rintro j it it' z hj e ⟨u, ez, l, I⟩
    simp only [batch.Batch.kit_loop.body, e, bind_tc_ok, point_eq]
    obtain ⟨x, hx⟩ : ∃ x, v.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have xl := hv x (List.mem_of_getElem? hx)
    have ne : packedBits r.store.points x ≠ [] := fun e => by
      rw [e, List.length_nil] at xl
      have : 0 < deg p * w := Nat.mul_pos (by omega) (by omega)
      omega
    step with at_eq v j hx as ⟨x', ex⟩
    subst x'
    step with bits_spec r x (packedBits_lt ne) as ⟨s, es⟩
    step with small_on h.toTabled as ⟨E, hE⟩
    step with point_spec s E.m t w (hE.2.1 ▸ hE.1) (by rw [es, xl, hE.2.1]) hw ht as ⟨c, hc⟩
    rw [hE.2.1, es] at hc
    step with at_mut z y (x := u) (by simp [ez, yl]) as ⟨u', back, eu, eb⟩
    subst u' back
    step as ⟨old, back, eo, eb⟩
    subst back
    refine ⟨_, rfl, u.set j c, by simp [ez], by simpa using l, fun i hi b' hb' x' hx' => ?_⟩
    by_cases g : i = j.val
    · subst g
      obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
      obtain rfl : c = b' := by simpa [show j.val < u.val.length by omega] using hb'
      exact hc
    · exact I i (by omega) b' (by simpa [List.getElem?_set_ne (Ne.symm g)] using hb') x' hx'
  · rintro it it' z e ⟨u, ez, l, I⟩
    simp only [batch.Batch.kit_loop.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, u, ez, List.forall₂_iff_get.2 ⟨by omega, fun j h₁ h₂ => ?_⟩⟩
    exact I j (by omega) _ (List.getElem?_eq_getElem h₁) _ (List.getElem?_eq_getElem h₂)

theorem kit_spec (W : Words64) (B : batch.Batch) (y : Usize) (out : Made) (row : Row p) (f : Fits p B.order) (hy : y.val < count B.order 1)
    (S : Shaped p.inner (inner B.order) B.layout) (R : Passed p.inner (inner B.order) B.layout B.run) {d b} (hd : out.wires.val[y.val]? = some d)
    (sd : Has (wireLens p) d (vals d)) (hb : out.bits.val[y.val]? = some b) (sb : b.val.length = 128) :
    batch.Batch.kit B p.inner y out ⦃ out' => ∃ w b', out' = { out with wires := out.wires.set y w, bits := out'.bits } ∧
      out'.bits.val = out.bits.val.set y.val b' ∧ Kit p B y.val d w b' ⦄ := by
  have h : Loose p.inner := row.base.1.toLoose
  have eκ := inner_slots W row
  have mk := made_kits row B.order
  obtain ⟨s1, s2, s3⟩ := slot_of h (mk ▸ hy : y.val < madeKits p.inner (inner B.order))
  have sz := h.sizes
  have k512 := f.2.1
  have ki := (inSlot_le (p := p.inner) h (madeKits p.inner (inner B.order)) (y.val % p.inner.slots.val)).trans (mk ▸ k512)
  obtain ⟨l, hl⟩ : ∃ l, B.layout.kits.val[y.val % p.inner.slots.val]? = some l :=
    ⟨_, List.getElem?_eq_getElem (by rw [S.slots.2.1]; omega)⟩
  obtain ⟨hs, hv⟩ := R.kits _ (List.mk_mem_zipIdx_iff_getElem?.2 hl)
  dsimp only [kitsIn] at hs hv
  have ne : Frazil.Batch.numbers B.run.store.publics l.shown ≠ [] := fun e => by
    have := hs.1; rw [e, List.length_nil] at this; have := Nat.zero_lt_of_lt s3; omega
  have vl := (S.kits l (List.mem_of_getElem? hl)).2.2
  obtain ⟨dl, dr⟩ := holds_sized (show Holds (wireLens p).1 d.p.val (vals d).1 from sd.1)
  have dl : d.p.val.length = 5 + 8 * keepers p := dl
  unfold batch.Batch.kit
  step as ⟨slot, hslot⟩
  step with at_eq _ slot (hslot ▸ hl) as ⟨n, hn⟩
  subst n
  step as ⟨t, ht⟩
  refine spec_bind Frazil.Draw.inP.1 fun i1 hi1 => spec_bind (modulusP W i1 hi1) fun M hM => ?_
  step with public_wide_spec _ _ (Frazil.Batch.numbers_lt ne) as ⟨s, es⟩
  have sl : s.val.length = inSlot p.inner (madeKits p.inner (inner B.order)) (y.val % p.inner.slots.val) := es ▸ hs.1
  step as ⟨e, he⟩
  step with pow_spec frazil.profile.CIRCLE (by simp) as ⟨i2, hi2⟩
  rw [CIRCLE_val] at hi2
  step with Frazil.Draw.scaled_spec hM e i2 (by rw [hi2]; positivity) as ⟨shown, hsh⟩
  step with at_eq _ y hd as ⟨d', ed⟩
  subst d'
  step as ⟨a, ha⟩
  have m0 : 0 < P := by norm_num [P]
  refine spec_bind ((Frazil.Draw.inP.2.2.2.2.1 a shown (dr a (ha ▸ List.getElem_mem _))).1 (hsh ▸ Nat.mod_lt _ m0)).1 fun z hz => ?_
  step with at_mut _ y hd as ⟨d', back, ed, eb⟩
  subst d' back
  step as ⟨_, back1, _, eb1⟩
  subst back1
  step as ⟨c, hc⟩
  have c128 := (ring17 row).2
  refine spec_bind (kit_loop_spec B.run y t c ((inSlot p.inner (madeKits p.inner (inner B.order)) (y.val % p.inner.slots.val) + 63) / 64) h l.verdicts
    out.bits hb ⟨by omega, by omega⟩ (by omega) (by omega) hv) fun bits ⟨b', eb, hbits⟩ => (spec_ok _).2 ⟨_, b', rfl, eb, ?_⟩
  have el : e.val < 2 ^ 22 := hs.2 e (es ▸ he ▸ List.getElem_mem _)
  have ee : (nats (Frazil.Batch.numbers B.run.store.publics l.shown))[y.val / p.inner.slots.val]! = e.val := by
    rw [← es, ← ht, SeedEngine.Proof.Gr.nats_at, getElem!_pos _ _ (by omega), he]
  have has : Has (wireLens p) { d with p := d.p.set 0#usize z } (vals d + (Pi.single 0 ((near P (e.val : ZMod (2 ^ 22)) : ℕ) : Fp), 0)) := by
    refine ⟨Frazil.Draw.eq_residues (by simp [dl, wireLens]) fun i hi => ?_, by simpa using sd.2⟩
    have : NeZero P := ⟨m0.ne'⟩
    have hi : i < d.p.val.length := dl ▸ hi
    show Frazil.Draw.nth (d.p.set 0#usize z).val i = ((((nats d.p.val)[i]! : ℕ) : Fp) + (Pi.single 0 _ : ℕ → Fp) i).val
    rw [alloc.vec.Vec.set_val_eq, Frazil.Draw.Add.nth_set (by simp; omega)]
    split
    · obtain rfl : i = 0 := ‹_›
      rw [Pi.single_eq_same, ← Nat.mod_eq_of_lt hz.1, ← ZMod.val_natCast, show ((z.val : ℕ) : Fp) = _ from hz.2, Large.resP, Large.resP, hsh,
        ZMod.natCast_mod, near, ZMod.val_natCast, Nat.mod_eq_of_lt el, hi2, SeedEngine.Proof.Gr.nats_at, getElem!_pos d.p.val _ hi, ha]
    · rw [Pi.single_eq_of_ne ‹_›, add_zero, ZMod.val_natCast, Nat.mod_eq_of_lt]
      rw [SeedEngine.Proof.Gr.nats_at, getElem!_pos d.p.val _ hi]; exact dr _ (List.getElem_mem _)
  rw [eκ] at hl ee ht
  refine ⟨has_vals has, ⟨hbits.length_eq.trans (vl.trans c128), fun b hb => ?_⟩, fun l' hl' => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    exact (List.forall₂_iff_get.1 hbits).2 j hj (hbits.length_eq ▸ hj) |>.1
  · obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
    exact ⟨ee ▸ has, by rw [kitsIn, ← ht, ← eκ]; exact hbits⟩

theorem made_spec (W : Words64) (B : batch.Batch) (g : Digest) (row : Row p) (f : Fits p B.order) (S : Shaped p.inner (inner B.order) B.layout)
    (R : Passed p.inner (inner B.order) B.layout B.run) (D : Drawn p B) (F : Nonces p B) :
    batch.Batch.made B p.inner g ⦃ m _ => IsMade p B B.run g m ∧ FitMade p m ⦄ := by
  obtain ⟨σ, -, D⟩ := D
  have a128 := f.1
  have bg := big
  unfold batch.Batch.made batch.Batch.made_loop0 batch.Batch.made_loop1
  simp only [Run.impl.rid, take_vec, bind_tc_ok, SeedEngine.Proof.Gr.aget B.order.counts 0#usize (by simp),
    SeedEngine.Proof.Gr.aget B.order.counts 1#usize (by simp), Std.uncurry_apply_pair]
  have a0 : (B.order.counts.val[(0#usize).val]!).val = count B.order 0 := (inner_counts B.order).1
  have a1 : (B.order.counts.val[(1#usize).val]!).val = count B.order 1 := (inner_counts B.order).2
  step as ⟨c, hc⟩
  refine spec_bind (Frazil.Draw.fromElem_spec _ _ rfl c) fun z hz => spec_bind (Frazil.Draw.fromElem_spec _ _ (vec_clone z) _) fun bits hb => ?_
  have zl : z.val.length = 128 := by rw [hz, List.length_replicate, hc, (ring17 row).2]
  refine spec_bind (index_loop _ (fun k (m : Made) => m = ⟨B.order, B.run.rid, g, m.x, m.u, B.drawn.wires, bits⟩ ∧ m.x.val.length = k ∧
      m.u.val.length = count B.order 0 ∧ (∀ y, ∀ x ∈ m.x.val[y]?, Points p B y x) ∧
      ∀ y, ∀ u ∈ m.u.val[y]?, ∀ d ∈ B.drawn.u.val[y]?, if y < k then Second p B y d u else u = d)
    (fun m : Made => m = ⟨B.order, B.run.rid, g, m.x, m.u, B.drawn.wires, bits⟩ ∧ m.x.val.length = count B.order 0 ∧
      m.u.val.length = count B.order 0 ∧ (∀ y, ∀ x ∈ m.x.val[y]?, Points p B y x) ∧ ∀ y, ∀ u ∈ m.u.val[y]?, ∀ d ∈ B.drawn.u.val[y]?, Second p B y d u)
    _ _ _ (by simp) ⟨rfl, by simp [alloc.vec.Vec.with_capacity], D.u.1, by simp [alloc.vec.Vec.with_capacity],
      fun y u hu d hd => (if_neg (by simp)).mpr (Option.some.inj (hu.symm.trans hd))⟩ ?_ ?_) fun m1 ⟨e1, x1, u1, p1, s1⟩ => ?_
  · rintro y it it' m hy e ⟨em, lx, lu, px, su⟩
    rw [a0] at hy
    obtain ⟨d, hd⟩ : ∃ d, B.drawn.u.val[y.val]? = some d := ⟨_, List.getElem?_eq_getElem (D.u.1 ▸ hy)⟩
    obtain ⟨u, hu⟩ : ∃ d, m.u.val[y.val]? = some d := ⟨_, List.getElem?_eq_getElem (lu ▸ hy)⟩
    obtain rfl : u = d := (if_neg (lt_irrefl _)).mp (su _ u hu d hd)
    simp only [batch.Batch.made_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (attempt_spec W ⟨B.run, B.layout, B.order, ⟨B.drawn.r, .new _, .new _, B.drawn.scaled⟩, B.x, B.without⟩ y m row f hy S R F hu
      (holds_sized (D.u.2 _ u hd)) (by omega)) fun m' ⟨x, u', e', ex, hx, hs⟩ => (spec_ok _).2 ⟨_, rfl, by rw [e', em], by simp [ex, lx],
        by rw [e']; simp [lu], fun j x' hx' => ?_, fun j v hv d' hd' => ?_⟩
    · rcases snoc_at lx (ex ▸ hx') with ⟨-, c⟩ | ⟨rfl, rfl⟩
      exacts [px j x' c, hx]
    · rw [e'] at hv
      simp only [alloc.vec.Vec.set_val_eq, Option.mem_def, List.getElem?_set] at hv
      split at hv
      · subst j
        rw [if_pos (by omega)] at hv
        obtain rfl : u = d' := Option.some.inj (hd.symm.trans hd')
        exact (if_pos (Nat.lt_succ_self _)).mpr (Option.some.inj hv ▸ hs)
      · have := su j v hv d' hd'
        rwa [if_congr (show j < y.val ↔ j < y.val + 1 by omega) rfl rfl] at this
  · rintro it it' m e ⟨em, lx, lu, px, su⟩
    simp only [batch.Batch.made_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, em, lx.trans a0, lu, px, fun y u hu d hd =>
      (if_pos (by rw [a0, ← lu]; exact (List.getElem?_eq_some_iff.1 hu).1)).mp (su y u hu d hd)⟩
  refine spec_bind (index_loop _ (fun k (m : Made) => m = ⟨B.order, B.run.rid, g, m1.x, m1.u, m.wires, m.bits⟩ ∧ m.wires.val.length = count B.order 1 ∧
      m.bits.val.length = count B.order 1 ∧ ∀ y, ∀ w ∈ m.wires.val[y]?, ∀ d ∈ B.drawn.wires.val[y]?, ∀ b ∈ m.bits.val[y]?,
        if y < k then Kit p B y d w b else w = d ∧ b = z)
    (fun m : Made => m = ⟨B.order, B.run.rid, g, m1.x, m1.u, m.wires, m.bits⟩ ∧ m.wires.val.length = count B.order 1 ∧
      m.bits.val.length = count B.order 1 ∧ ∀ y, ∀ w ∈ m.wires.val[y]?, ∀ d ∈ B.drawn.wires.val[y]?, ∀ b ∈ m.bits.val[y]?, Kit p B y d w b)
    _ _ _ (by simp) ⟨by rw [e1], by rw [e1]; exact D.wires.1, by rw [e1]; exact (hb ▸ List.length_replicate).trans a1, fun y w hw d hd b hb' => (if_neg (by simp)).mpr ?_⟩ ?_ ?_)
    fun m ⟨e2, lw, lb, kits⟩ => (spec_ok _).2 ?_
  · rw [e1] at hw hb'
    exact ⟨Option.some.inj (hw.symm.trans hd), List.eq_of_mem_replicate (hb ▸ List.mem_of_getElem? hb')⟩
  · rintro y it it' m hy e ⟨em, lw, lb, q⟩
    rw [a1] at hy
    obtain ⟨d, hd⟩ : ∃ d, B.drawn.wires.val[y.val]? = some d := ⟨_, List.getElem?_eq_getElem (D.wires.1 ▸ hy)⟩
    obtain ⟨w, hw⟩ : ∃ d, m.wires.val[y.val]? = some d := ⟨_, List.getElem?_eq_getElem (lw ▸ hy)⟩
    obtain ⟨b, hb'⟩ : ∃ d, m.bits.val[y.val]? = some d := ⟨_, List.getElem?_eq_getElem (lb ▸ hy)⟩
    obtain ⟨rfl, rfl⟩ := (if_neg (lt_irrefl _)).mp (q _ w hw d hd b hb')
    simp only [batch.Batch.made_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (kit_spec W ⟨B.run, B.layout, B.order, ⟨B.drawn.r, .new _, .new _, B.drawn.scaled⟩, B.x, B.without⟩ y m row f hy S R hw
      (has_vals (D.wires.2 _ w hd)) hb' zl) fun m' ⟨w', b', e', eb, hk⟩ => (spec_ok _).2 ⟨_, rfl, by rw [e', em], by rw [e']; simp [lw],
        by simp [eb, lb], fun j v hv d' hd' c hc => ?_⟩
    rw [e'] at hv
    simp only [eb, alloc.vec.Vec.set_val_eq, Option.mem_def, List.getElem?_set] at hv hc
    split at hv
    · subst j
      rw [if_pos rfl, if_pos (by omega)] at hc
      rw [if_pos (by omega)] at hv
      obtain rfl : w = d' := Option.some.inj (hd.symm.trans hd')
      exact (if_pos (Nat.lt_succ_self _)).mpr (Option.some.inj hv ▸ Option.some.inj hc ▸ hk)
    · rw [if_neg ‹_›] at hc
      have := q j v hv d' hd' c hc
      rwa [if_congr (show j < y.val ↔ j < y.val + 1 by omega) rfl rfl] at this
  · rintro it it' m e ⟨em, lw, lb, q⟩
    simp only [batch.Batch.made_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, em, lw, lb, fun y w hw d hd b hb =>
      (if_pos (by rw [a1, ← lw]; exact (List.getElem?_eq_some_iff.1 hw).1)).mp (q y w hw d hd b hb)⟩
  obtain ⟨ws, bs, rfl⟩ : ∃ ws bs, m = ⟨B.order, B.run.rid, g, m1.x, m1.u, ws, bs⟩ := ⟨_, _, e2⟩
  dsimp only at lw lb kits
  have kit {y} (hy : y < count B.order 1) := kits y _ (List.getElem?_eq_getElem (lw ▸ hy)) _ (List.getElem?_eq_getElem (D.wires.1 ▸ hy)) _
    (List.getElem?_eq_getElem (lb ▸ hy))
  refine ⟨⟨⟨rfl, rfl, rfl⟩, fun y x hx => (p1 y x hx).2, fun y u hu d hd => (s1 y u hu d hd).2, fun y w hw d hd b hb => (kits y w hw d hd b hb).2.2⟩,
    f, ⟨x1, u1, lw, lb⟩, fun x hx => ?_, fun u hu => ?_, fun w hw => ?_, fun b hb => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hx
    exact (p1 y _ (List.getElem?_eq_getElem hy)).1
  · obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hu
    exact (s1 y _ (List.getElem?_eq_getElem hy) _ (List.getElem?_eq_getElem (D.u.1 ▸ u1 ▸ hy))).1
  · obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hw
    exact (kit (lw ▸ hy)).1
  · obtain ⟨y, hy, rfl⟩ := List.getElem_of_mem hb
    exact (kit (lb ▸ hy)).2.1

theorem finishes [Ext] : Finishes := by
  intro W sh B reply a r p o
  refine ⟨?_, fun row f e => ?_⟩
  · unfold batch.Batch.waits_for_verdict Run.waits_for_verdict
    exact stage_eq ..
  · cases a with
    | Err x => simp [batch.Batch.finish, e, core.result.Result.Insts.CoreOpsTry.branch, passed_on]
    | Ok g =>
      intro S R D F
      simp only [batch.Batch.finish, e, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (made_spec W { B with run := r } g row f S R D F) fun ⟨m, _⟩ ⟨hm, fm⟩ => (spec_ok _).2 ⟨m, rfl, ?_, fm⟩
      exact ⟨hm.names, hm.x, hm.u, hm.kits⟩

end Refine.OutsideTables.Proof.Batch
