import Refine.SeedEngine.Proof.Relay.Open.Lanes
import Refine.SeedEngine.Proof.Relay.Open.Add
import Refine.SeedEngine.Proof.Relay.OpenRings
/-! # The coordinator: bundles -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)

theorem bits_number (l : List Bool) : Nat.ofDigits (2 ^ 1) (l.map Bool.toNat) < 2 ^ l.length ∧
    Vec.k (l.map bitK) = bitsOf l.length (Nat.ofDigits (2 ^ 1) (l.map Bool.toNat)) := by
  have := Put.ofDigits_lt (w := 1) (l := l.map Bool.toNat) fun x hx => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    cases b <;> simp
  refine ⟨by simpa using this, ?_⟩
  · simp only [bitsOf, ofDigits_bit, Vec.k.injEq]
    exact List.ext_getElem (by simp) fun i h1 h2 => by simp at h1; simp [h1]
/-- The bytes of a packed reply read back as its values. -/
theorem decode_unpacked {P : Plan} (h : Framed P) (r : ℕ) (m : List Bytes) (i : ℕ)
    (ho : RingOk (step P (places P r)[i]!).ring) (hr : (step P (places P r)[i]!).ring = .Bit ∨ (step P (places P r)[i]!).ring = .Residue ∨
      (∃ n, (step P (places P r)[i]!).ring = .Z n) ∨ (step P (places P r)[i]!).ring = .Short) :
    decode (step P (places P r)[i]!).ring (step P (places P r)[i]!).count.val
      (encode (deg P) (step P (places P r)[i]!).ring (unpacked P r m i)) = some (unpacked P r m i) := by
  unfold unpacked
  dsimp only
  generalize step P (places P r)[i]! = s at *
  generalize lanesIn P s.ring s.slot.val ((places P r).take i) = a
  rcases hr with hr | hr | ⟨n, hr⟩ | hr
  · rw [if_pos hr, hr]
    obtain ⟨b1, b2⟩ := bits_number ((List.range' a s.count.val).map fun l =>
      (coords (deg P) (onSlotE P r m s.slot.val (l % bundle P r .Bit))).testBit (l / bundle P r .Bit))
    rw [List.map_map, List.length_map, List.length_range'] at b2
    rw [List.length_map, List.length_range'] at b1
    generalize Nat.ofDigits (2 ^ 1 : ℕ) _ = n at b1 b2
    simp only [Function.comp_def] at b2
    have e : number (le ((s.count.val + 7) / 8) n) = n := by
      rw [number_le, Nat.mod_eq_of_lt]
      have e : ∀ k : ℕ, 256 ^ k = 2 ^ (8 * k) := fun k => by rw [pow_mul]; norm_num
      exact e _ ▸ b1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [b2, encode_bitsOf h.degree b1, decode, unpackBits, if_pos ⟨le_length .., e.symm ▸ b1⟩, e]
    rfl
  · rw [if_neg (by simp [hr]), hr]
    dsimp only
    generalize hl : (List.range' a s.count.val).map (onSlotQ P r m s.slot.val) = l
    have ll : (l.map ZMod.val).length = s.count.val := by simp [← hl]
    have := unpackQ_pack (l := l.map ZMod.val) fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact ZMod.val_lt y
    rw [ll] at this
    simp only [encode, Vec.qs, decode, this, Option.map_some, residuesOf_eq, List.map_map]
    simp [Function.comp_def]
  · rw [if_neg (by simp [hr]), hr]
    dsimp only
    generalize hl : List.map _ (List.range' a s.count.val) = l
    have := unpack_pack (mods_lt n.val l)
    rw [List.length_map, show l.length = s.count.val by simp [← hl]] at this
    rw [encode_numbers h.degree n (RingOk.bits (.inl (hr ▸ ho))).1, decode_Z, this]
    exact congrArg some (ofZ_mod n _ l)
  · rw [if_neg (by simp [hr]), hr]
    dsimp only
    generalize hl : (List.range' a s.count.val).map (onSlotS P r m s.slot.val) = l
    have ll : (l.map ZMod.val).length = s.count.val := by simp [← hl]
    have := unpackS_pack (l := l.map ZMod.val) fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact ZMod.val_lt y
    rw [ll] at this
    simp only [encode, Vec.ss, decode_Short, this, Option.map_some, List.map_map]
    simp [Function.comp_def]

/-- The lanes that the first i places have taken in each slot. -/
def Taken (P : Plan) (r i : ℕ) (a : List (Array Usize 3#usize)) : Prop := a.length = P.terms.slots.val ∧ ∀ s < P.terms.slots.val,
  ((a[s]!).val[0]!).val = lanesIn P .Bit s ((places P r).take i) ∧ ((a[s]!).val[1]!).val = lanesIn P .Residue s ((places P r).take i) ∧
  ((a[s]!).val[2]!).val = lanesIn P .Short s ((places P r).take i)
theorem take_succ {P : Plan} {r i : ℕ} (hi : i < (places P r).length) :
    (places P r).take (i + 1) = (places P r).take i ++ [(places P r)[i]!] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, getElem!_pos (places P r) i hi]; rfl
theorem place_mem {P : Plan} {r i : ℕ} (hi : i < (places P r).length) : (places P r)[i]! ∈ places P r := by
  rw [getElem!_pos (places P r) i hi]; exact List.getElem_mem _
theorem Taken.next {P : Plan} {r i : ℕ} {a} (h : Taken P r i a) (hi : i < (places P r).length) {k : Usize} {ring : Ring} {c : Usize}
    (hp : (step P (places P r)[i]!).packed = some k) (hr : (step P (places P r)[i]!).ring = ring) (hk : k.val < P.terms.slots.val)
    (hc : (ring = .Bit ∧ c.val = 0) ∨ (ring = .Residue ∧ c.val = 1) ∨ (ring = .Short ∧ c.val = 2)) {x : Usize}
    (hx : x.val = lanesIn P ring k.val ((places P r).take i) + (step P (places P r)[i]!).count.val) :
    Taken P r (i + 1) (a.set k.val ((a[k.val]!).set c x)) := by
  refine ⟨by simpa using h.1, fun s hs => ?_⟩
  rw [take_succ hi, lanesIn_append, lanesIn_append, lanesIn_append, get_set _ (h.1 ▸ hk), hp, hr]
  obtain ⟨g1, g2, g3⟩ := h.2 s hs
  have l3 : (a[k.val]!).val.length = 3 := by simp
  split
  · subst s
    rw [Array.set_val_eq, get_set _ (by omega), get_set _ (by omega), get_set _ (by omega)]
    generalize (a[k.val]!).val[0]! = y0 at g1 ⊢
    generalize (a[k.val]!).val[1]! = y1 at g2 ⊢
    generalize (a[k.val]!).val[2]! = y2 at g3 ⊢
    rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;> simp [hc, hx, g1, g2, g3]
  · rename_i c
    rw [g1, g2, g3]
    simp [Ne.symm c]

theorem reply_spec (W : Words64) {P : Plan} (h : Framed P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {M : List Bytes} {i : ℕ}
    (hi : i < (places P r).length) (x : bundle.Slots) (points : Usize) (a : Slice (Array Usize 3#usize)) {e f g}
    (hp : points.val = bundle P r .Bit) (ha : Taken P r i a.val)
    (hx : Has P.terms.slots.val (deg P) (bundle P r .Bit) (bundle P r .Residue) (bundle P r .Short) x e f g)
    (he : 0 < bundled P r → e = onSlotE P r M ∧ f = onSlotQ P r M ∧ g = onSlotS P r M) :
    bundle.reply (step P (places P r)[i]!) x points a ⦃ out a' => Taken P r (i + 1) a'.val ∧ bytes out.val =
      if (step P (places P r)[i]!).packed.isSome ∧ LaneRing (step P (places P r)[i]!).ring then
        encode (deg P) (step P (places P r)[i]!).ring (unpacked P r M i) else [] ⦄ := by
  have mx := umax W
  have C := cap_eq
  have lt := ((h.mem_places h1 h2).1 (place_mem hi)).1
  obtain ⟨-, c0, c1, -, -, -, -, sl, -, -, -, -, -, -, -, -, pk, -⟩ := h.steps _ lt
  have next := @Taken.next P r i a.val ha hi
  have app := fun ring s => lanesIn_append (P := P) ring s ((places P r).take i) (places P r)[i]!
  rw [← take_succ hi] at app
  have mono := fun ring s => lanesIn_mono (P := P) ring s (List.take_sublist (i + 1) (places P r))
  unfold unpacked
  generalize step P (places P r)[i]! = s at *
  unfold bundle.reply
  cases hk : s.packed with
  | none =>
    refine (spec_ok _).2 ⟨⟨ha.1, fun t ht => ?_⟩, by simp⟩
    rw [app, app, app, hk]
    simpa using ha.2 t ht
  | some k =>
    obtain ⟨rfl, -, -, -, hr, -⟩ := pk k hk
    obtain ⟨a0, a1, a2⟩ := ha.2 _ sl
    have la : s.slot.val < a.val.length := ha.1 ▸ sl
    have d2 := h.deg_bounds
    simp only [ringEq_eq, bind_tc_ok, Option.isSome_some, true_and]
    rcases hr with hr | hr | ⟨n, hr⟩ | hr
    pick_goal 3
    · simp only [hr, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, LaneRing, or_self]
      refine (spec_ok _).2 ⟨⟨ha.1, fun t ht => ?_⟩, rfl⟩
      rw [app, app, app, hr]
      simpa using ha.2 t ht
    · have fit := (mono .Bit s.slot.val).trans (h.lanes_le_bits sl)
      rw [app, if_pos ⟨hr, by simp [hk]⟩] at fit
      have c2 := h.bundle_lt h1 h2 .Bit
      have p0 : 0 < bundle P r .Bit := Nat.pos_of_ne_zero fun c => by rw [c] at fit; omega
      have c3 : deg P * bundle P r .Bit ≤ 8 * bundle P r .Bit := Nat.mul_le_mul_right _ d2.2
      have c4 : 1 * bundle P r .Bit ≤ deg P * bundle P r .Bit := Nat.mul_le_mul_right _ (by omega)
      have := Nat.le_of_dvd p0 Framed.eight_dvd
      obtain ⟨rfl, -⟩ := he (by unfold bundled bundledFirst; omega)
      obtain ⟨b1, b2⟩ := hx.bits _ sl
      simp only [hr, decide_true, if_true, LaneRing, true_or]
      step with cell_spec x.bits s.slot (by have := hx.lengths; omega) as ⟨v, hv⟩
      step with Residue.slice_at_spec a s.slot la as ⟨y, hy⟩
      step with Residue.at_spec y 0#usize (by simp) as ⟨t, ht⟩
      have ht : t.val = lanesIn P .Bit s.slot.val ((places P r).take i) := by rw [ht, hy]; exact a0
      step with lanes_of_spec (m := deg P) W (alloc.vec.Vec.deref v) t s.count points d2.2 (by omega) c0
        (by rw [deref_val, hv, b1, hp]) (by rw [ht, hp]; exact fit) as ⟨z, z1, z2⟩
      step with put_bits_spec W (alloc.vec.Vec.new U8) (alloc.vec.Vec.deref z) s.count (by simp) (by rw [deref_val, z1]; omega) (by omega)
        as ⟨out, ho⟩
      step with Residue.slice_at_spec a s.slot la as ⟨y1, hy1⟩
      step with Residue.at_spec y1 0#usize (by simp) as ⟨t1, ht1⟩
      have ht1 : t1.val = lanesIn P .Bit s.slot.val ((places P r).take i) := by rw [ht1, hy1]; exact a0
      step as ⟨t2, ht2⟩
      step as ⟨y2, back, hy2, hb⟩
      step as ⟨y3, hy3⟩
      refine ⟨?_, ?_⟩
      · have := next hk hr sl (c := 0#usize) (.inl ⟨rfl, rfl⟩) (x := t2) (by omega)
        rw [getElem!_pos a.val _ la] at this
        simpa only [hb, hy3, hy2, Slice.set_val_eq] using this
      · obtain ⟨q1, q2⟩ := bits_number ((List.range' t.val s.count.val).map fun l =>
          (coords (deg P) (onSlotE P r M s.slot.val (l % bundle P r .Bit))).testBit (l / bundle P r .Bit))
        rw [List.map_map, List.length_map, List.length_range'] at q2
        rw [List.length_map, List.length_range'] at q1
        simp only [Function.comp_def] at q2
        rw [← ht, q2, encode_bitsOf h.degree q1, ho, deref_val]
        refine (List.nil_append _).trans (le_of_bits fun l _ => ?_)
        rw [ofDigits_bit]
        show bit z.val l = _
        rw [z2, deref_val, hv, hp]
        by_cases c : l < s.count.val
        · have : (t.val + l) / bundle P r .Bit < deg P := by rw [Nat.div_lt_iff_lt_mul p0]; omega
          rw [← coords_lane h.degree _ _ _ this, b2 _ (Nat.mod_lt _ p0)]
          simp [c]
        · simp [c]
    · have fit := (mono .Residue s.slot.val).trans (Framed.lanes_le (by simp) sl)
      rw [app, if_pos ⟨hr, by simp [hk]⟩] at fit
      have c2 := h.bundle_lt h1 h2 .Residue
      obtain ⟨-, rfl, -⟩ := he (by unfold bundled bundledFirst; simp only [ringBytes]; omega)
      obtain ⟨b1, b2, b3⟩ := hx.residues _ sl
      simp only [hr, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_true, if_false, LaneRing, true_or, or_true]
      step with cell_spec x.residues s.slot (by have := hx.lengths; omega) as ⟨v, hv⟩
      step with Residue.slice_at_spec a s.slot la as ⟨y, hy⟩
      step with Residue.at_spec y 1#usize (by simp) as ⟨t, ht⟩
      have ht : t.val = lanesIn P .Residue s.slot.val ((places P r).take i) := by rw [ht, hy]; exact a1
      step with Residue.slice_at_spec a s.slot la as ⟨y0, hy0⟩
      step with Residue.at_spec y0 1#usize (by simp) as ⟨t0, ht0⟩
      have ht0 : t0.val = lanesIn P .Residue s.slot.val ((places P r).take i) := by rw [ht0, hy0]; exact a1
      step as ⟨u, hu⟩
      rw [← hv] at b1 b2 b3
      simp only [alloc.vec.Vec.index]
      refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨t, u⟩ _ (by simp; omega)
        (by show u.val ≤ v.val.length; omega)) fun z ⟨z1, z2⟩ => ?_
      have z1 : z.val = List.slice t.val u.val v.val := z1
      have z2 : z.val.length = u.val - t.val := z2
      step with put_values_spec W (alloc.vec.Vec.new U8) z 23#usize (by simp) (by omega) (by simp) (fun w hw =>
        (b2 w (List.mem_of_mem_drop (List.mem_of_mem_take (z1 ▸ hw)))).trans (by norm_num)) as ⟨out, ho⟩
      step with Residue.slice_at_spec a s.slot la as ⟨y1, hy1⟩
      step with Residue.at_spec y1 1#usize (by simp) as ⟨t1, ht1⟩
      have ht1 : t1.val = lanesIn P .Residue s.slot.val ((places P r).take i) := by rw [ht1, hy1]; exact a1
      step as ⟨t2, ht2⟩
      step as ⟨y2, back, hy2, hb⟩
      step as ⟨y3, hy3⟩
      refine ⟨?_, ?_⟩
      · have := next hk hr sl (c := 1#usize) (.inr (.inl ⟨rfl, rfl⟩)) (x := t2) (by omega)
        rw [getElem!_pos a.val _ la] at this
        simpa only [hb, hy3, hy2, Slice.set_val_eq] using this
      · rw [ho, ← ht]
        refine (List.nil_append _).trans (congrArg (pack 23) (List.ext_getElem (by simp [Vec.qs]; omega) fun l g1 g2 => ?_))
        have g : l < s.count.val := by simp at g1; omega
        have := b3 (t.val + l)
        rw [getElem!_pos v.val _ (by omega)] at this
        simp only [nats, List.getElem_map, Vec.qs, List.getElem_range', Nat.one_mul, ← this, z1, List.slice, List.getElem_take,
          List.getElem_drop]
        exact (ZMod.val_cast_of_lt (b2 _ (List.getElem_mem _))).symm
    · have fit := (mono .Short s.slot.val).trans (Framed.lanes_le (by simp) sl)
      rw [app, if_pos ⟨hr, by simp [hk]⟩] at fit
      have c2 := h.bundle_lt h1 h2 .Short
      obtain ⟨-, -, rfl⟩ := he (by unfold bundled bundledFirst; simp only [ringBytes]; omega)
      obtain ⟨b1, b2, b3⟩ := hx.short _ sl
      simp only [hr, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_true, if_false, LaneRing, true_or, or_true]
      step with cell_spec x.short s.slot (by have := hx.lengths; omega) as ⟨v, hv⟩
      step with Residue.slice_at_spec a s.slot la as ⟨y, hy⟩
      step with Residue.at_spec y 2#usize (by simp) as ⟨t, ht⟩
      have ht : t.val = lanesIn P .Short s.slot.val ((places P r).take i) := by rw [ht, hy]; exact a2
      step with Residue.slice_at_spec a s.slot la as ⟨y0, hy0⟩
      step with Residue.at_spec y0 2#usize (by simp) as ⟨t0, ht0⟩
      have ht0 : t0.val = lanesIn P .Short s.slot.val ((places P r).take i) := by rw [ht0, hy0]; exact a2
      step as ⟨u, hu⟩
      rw [← hv] at b1 b2 b3
      simp only [alloc.vec.Vec.index]
      refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨t, u⟩ _ (by simp; omega)
        (by show u.val ≤ v.val.length; omega)) fun z ⟨z1, z2⟩ => ?_
      have z1 : z.val = List.slice t.val u.val v.val := z1
      have z2 : z.val.length = u.val - t.val := z2
      step with put_values_spec W (alloc.vec.Vec.new U8) z 10#usize (by simp) (by omega) (by simp) (fun w hw =>
        (b2 w (List.mem_of_mem_drop (List.mem_of_mem_take (z1 ▸ hw)))).trans (by show _ < 2 ^ 10; norm_num)) as ⟨out, ho⟩
      step with Residue.slice_at_spec a s.slot la as ⟨y1, hy1⟩
      step with Residue.at_spec y1 2#usize (by simp) as ⟨t1, ht1⟩
      have ht1 : t1.val = lanesIn P .Short s.slot.val ((places P r).take i) := by rw [ht1, hy1]; exact a2
      step as ⟨t2, ht2⟩
      step as ⟨y2, back, hy2, hb⟩
      step as ⟨y3, hy3⟩
      refine ⟨?_, ?_⟩
      · have := next hk hr sl (c := 2#usize) (.inr (.inr ⟨rfl, rfl⟩)) (x := t2) (by omega)
        rw [getElem!_pos a.val _ la] at this
        simpa only [hb, hy3, hy2, Slice.set_val_eq] using this
      · rw [ho, ← ht]
        refine (List.nil_append _).trans (congrArg (pack 10) (List.ext_getElem (by simp [Vec.ss]; omega) fun l g1 g2 => ?_))
        have g : l < s.count.val := by simp at g1; omega
        have := b3 (t.val + l)
        rw [getElem!_pos v.val _ (by omega)] at this
        simp only [nats, List.getElem_map, Vec.ss, List.getElem_range', Nat.one_mul, ← this, z1, List.slice, List.getElem_take,
          List.getElem_drop]
        exact (ZMod.val_cast_of_lt (b2 _ (List.getElem_mem _))).symm

theorem opens_holds : Opens := by
  intro W P h r m h1 h2
  refine ⟨open_rings_spec h W r m h1 h2, fun hm hb => ?_⟩
  have mx := umax W
  have C := cap_eq
  have c1 := h.bundle_lt h1 h2 .Bit
  have d8 := h.deg_bounds.2
  have c4 : deg P * ((bundle P r.val .Bit + 63) / 64) ≤ 8 * ((bundle P r.val .Bit + 63) / 64) := Nat.mul_le_mul_right _ d8
  unfold bundle.open
  step as ⟨i, hi⟩
  step with places_at i hi h1 h2 as ⟨pl, hpl⟩
  step with bundle_spec W P r .Bit h h1 h2 as ⟨i1, e1⟩
  step with bundle_spec W P r .Residue h h1 h2 as ⟨i2, e2⟩
  step with bundle_spec W P r .Short h h1 h2 as ⟨i3, e3⟩
  step with small_spec P.terms h.terms as ⟨sm, hs⟩
  have em : sm.m.val = deg P := hs.2.1
  generalize hz : Array.make 3#usize [i1, i2, i3] = sizes
  have hz : nats sizes.val = [bundle P r.val .Bit, bundle P r.val .Residue, bundle P r.val .Short] := by simp [← hz, nats, Array.make, e1, e2, e3]
  have at' (i : Usize) (hi : i.val < 3) : Array.index_usize sizes i ⦃ y => y.val = [bundle P r .Bit, bundle P r .Residue, bundle P r .Short][i.val]! ⦄ :=
    spec_mono (Residue.at_spec sizes i hi) fun _ e => by rw [e, ← hz, Residue.nats_get]
  step with at' 0#usize (by simp) as ⟨i4, e4⟩
  have e4 : i4.val = bundle P r.val .Bit := e4
  step as ⟨w, hw⟩
  have hw : w.val = (bundle P r.val .Bit + 63) / 64 := by rw [hw, e4]; rfl
  have : sm.m.val * w.val = deg P * ((bundle P r.val .Bit + 63) / 64) := by rw [em, hw]
  step as ⟨i6, e6⟩
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl i6 as ⟨v, hv⟩
  step with fromElem_spec (core.clone.CloneallocvecVec core.clone.CloneU64) v (vecClone_eq _ (fun _ => rfl) v) P.terms.slots as ⟨v1, hv1⟩
  step with at' 1#usize (by simp) as ⟨i7, e7⟩
  have e7 : i7.val = bundle P r.val .Residue := e7
  step with fromElem_spec core.clone.CloneU32 0#u32 rfl i7 as ⟨v2, hv2⟩
  step with fromElem_spec (core.clone.CloneallocvecVec core.clone.CloneU32) v2 (vecClone_eq _ (fun _ => rfl) v2) P.terms.slots as ⟨v3, hv3⟩
  step with at' 2#usize (by simp) as ⟨i8, e8⟩
  have e8 : i8.val = bundle P r.val .Short := e8
  step with fromElem_spec core.clone.CloneU32 0#u32 rfl i8 as ⟨v4, hv4⟩
  step with fromElem_spec (core.clone.CloneallocvecVec core.clone.CloneU32) v4 (vecClone_eq _ (fun _ => rfl) v4) P.terms.slots as ⟨v5, hv5⟩
  have start : Has P.terms.slots.val (deg P) (bundle P r.val .Bit) (bundle P r.val .Residue) (bundle P r.val .Short) ⟨v1, v3, v5⟩
      (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0 := by
    refine ⟨by simp [hv1, hv3, hv5], fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
    · have : v1.val[s]! = v := by simp [hv1, hs]
      rw [this]
      refine ⟨by simp [hv]; omega, fun i _ => Finset.sum_eq_zero fun c _ => ?_⟩
      rw [bit_all_zero (by simp [hv])]; simp
    · have : v3.val[s]! = v2 := by simp [hv3, hs]
      rw [this, hv2]
      refine ⟨by simp [e7], fun x hx => by rw [List.eq_of_mem_replicate hx]; decide, fun i => ?_⟩
      rw [res, Residue.replicate_zero rfl]; simp
    · have : v5.val[s]! = v4 := by simp [hv5, hs]
      rw [this, hv4]
      refine ⟨by simp [e8], fun x hx => by rw [List.eq_of_mem_replicate hx]; decide, fun i => ?_⟩
      rw [resS, Residue.replicate_zero rfl]; simp
  step with add_bundles_spec W h h1 h2 sizes hz m _ (by rw [hm]; split <;> omega) hb start as ⟨o, x, ho⟩
  rcases ho with ⟨rfl, c⟩ | ⟨rfl, c, hx⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (Take.refuse (if_neg c))
  simp only [branch_ok, bind_tc_ok]
  step with fromElem_spec (core.clone.CloneArray 3#usize core.clone.CloneUsize) (Array.repeat 3#usize 0#usize) (by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneUsize (Array.repeat 3#usize 0#usize) fun _ _ => rfl)
    exact e) P.terms.slots as ⟨a, ha⟩
  have lp : pl.val.length = (places P r.val).length := by rw [← hpl, nats_length]
  have he : 0 < bundled P r.val → members (preparers P) = Finset.range m.val.length := fun c => by
    have : 1 < P.terms.slots.val := by
      by_contra d
      have one : P.terms.slots.val = 1 := by have := h.slots_bounds; omega
      simp [bundled, bundledFirst, ringBundles, ringBundled, h.bundle_one h1 h2 one, ringBytes] at c
    have := h.n_le
    rw [hm, if_pos c, h.parties.2.2.2 ‹_› h.kind.1]
    ext j
    simp [mem_members]; omega
  refine spec_bind (Pₘ := fun out => owned out.val = (List.range (places P r.val).length).map fun i =>
    if (step P (places P r.val)[i]!).packed.isSome ∧ LaneRing (step P (places P r.val)[i]!).ring then
      encode (deg P) (step P (places P r.val)[i]!).ring (unpacked P r.val (owned m.val) i) else []) ?_ fun out e => (spec_ok _).2 (Take.accept (if_pos c) e)
  unfold bundle.open_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec (Array Usize 3#usize) × alloc.vec.Vec (alloc.vec.Vec U8)) => Taken P r.val k y.1.val ∧
    owned y.2.val = (List.range k).map fun i => if (step P (places P r.val)[i]!).packed.isSome ∧ LaneRing (step P (places P r.val)[i]!).ring then
      encode (deg P) (step P (places P r.val)[i]!).ring (unpacked P r.val (owned m.val) i) else []) _ _ _ _ (by simp)
    ⟨⟨by simp [ha], fun s hs => by simp [ha, hs, lanesIn, packedIn]⟩, by simp [owned]⟩ ?_ ?_
  · rintro k it it' ⟨y, out⟩ hk nx ⟨g1, g2⟩
    dsimp only at g1 g2
    have hk : k.val < (places P r.val).length := by simpa [lp] using hk
    have lo : out.val.length = k.val := by simpa using congrArg List.length g2
    have mem := place_mem hk
    have := k.hBounds
    simp only [bundle.open_loop.body, nx, bind_tc_ok]
    step with cell_spec pl k (by omega) as ⟨p, hp⟩
    have hp : p.val = (places P r.val)[k.val]! := by rw [hp, ← hpl, Residue.nats_get]
    step with step_at (P := P) p (hp ▸ ((h.mem_places h1 h2).1 mem).1) as ⟨s, es⟩
    step with at' 0#usize (by simp) as ⟨n, en⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    rw [es, hp]
    step with reply_spec W h h1 h2 (M := owned m.val) hk x n y.slice en g1 hx
      (fun c => by refine ⟨?_, ?_, ?_⟩ <;> (funext s i; simp only [onSlotE, onSlotQ, onSlotS, he c])) as ⟨b, y', q1, q2⟩
    have := h.places_le h1 h2
    have := h.lengths.2.1
    step as ⟨out1, ho1⟩
    refine ⟨_, rfl, q1, ?_⟩
    show owned out1.val = _
    rw [ho1, List.range_succ, List.map_append, ← g2, List.map_singleton, ← q2]
    simp [owned]
  · rintro it it' ⟨y, out⟩ nx ⟨-, g2⟩
    simp only [bundle.open_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, lp] using g2⟩

end Refine.SeedEngine.Batch.Proof.Relay
