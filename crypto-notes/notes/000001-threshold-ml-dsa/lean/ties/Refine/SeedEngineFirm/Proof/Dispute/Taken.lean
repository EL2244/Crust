import Refine.SeedEngineFirm.Proof.Dispute.Spots
import Refine.SeedEngineFirm.Proof.Dispute.Sums
/-! # The value of a key in an answer -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

theorem wide_spec (W : Words64) (x : Slice U32) (n count gap : Usize) (h : ∀ a ∈ x.val, a.val < 2 ^ 16) (hc : count.val ≤ 256) (hg : gap.val ≤ 256)
    (hl : ∀ i < count.val, (if 16 < n.val then if gap.val = 0 then 2 * i + 1 else i + gap.val else i) < x.val.length) :
    asks.wide x n count gap ⦃ r => ∀ i : ℕ, (nats r.val)[i]! = if i < count.val then if 16 < n.val then
      (if gap.val = 0 then (nats x.val)[2 * i]! + (nats x.val)[2 * i + 1]! * 2 ^ 16
        else (nats x.val)[i]! + (nats x.val)[i + gap.val]! * 2 ^ 16) else (nats x.val)[i]! else 0 ⦄ := by
  have lt : ∀ i : ℕ, (nats x.val)[i]! < 2 ^ 16 := fun i => by
    by_cases c : i < x.val.length
    · rw [nats_get c]; exact h _ (List.getElem_mem c)
    · rw [getElem!_neg (nats x.val) i (by simpa using c)]; decide
  unfold asks.wide asks.wide_loop
  refine spec_mono (fill_loop _ (fun i (a : U32) => a.val = if 16 < n.val then
      (if gap.val = 0 then (nats x.val)[2 * i]! + (nats x.val)[2 * i + 1]! * 2 ^ 16
        else (nats x.val)[i]! + (nats x.val)[i + gap.val]! * 2 ^ 16) else (nats x.val)[i]!) _ _ _ (by simp) (by simpa using hc) ?_ ?_) ?_
  · intro i it it' a _ hi e _ _
    simp only [asks.wide_loop.body, e, bind_tc_ok]
    refine spec_bind (unit_value W x n i gap h (by omega) (by omega) (hl _ hi)) fun y ey => ?_
    have : y.val < 2 ^ 32 := by
      have := lt i.val; have := lt (2 * i.val); have := lt (2 * i.val + 1); have := lt (i.val + gap.val)
      split_ifs at ey <;> omega
    step as ⟨z, ez⟩
    step as ⟨w, ew⟩
    exact ⟨z, by rw [← ey, ez]; simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega, by rw [ew]⟩
  · intro it it' a e
    simp only [asks.wide_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨g1, g2⟩ i
    by_cases c : i < 256
    · have l : i < r.val.length := by simpa using c
      rw [nats_get l, ← getElem!_pos r.val i l]
      split
      · exact g1 i (by simp) ‹_›
      · rw [g2 i (.inr (by omega)), Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact c), List.getElem_replicate]; rfl
    · rw [getElem!_neg (nats r.val) i (by simpa using c), if_neg (by omega)]; rfl
theorem first_eight_spec (a : Array U32 256#usize) : asks.first_eight a ⦃ r => ∀ i : ℕ, (nats r.val)[i]! = if i < 8 then (nats a.val)[i]! else 0 ⦄ := by
  unfold asks.first_eight asks.first_eight_loop
  refine spec_mono (fill_loop _ (fun i (x : U64) => x.val = (nats a.val)[i]!) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    have hi : i.val < 8 := hi
    simp only [asks.first_eight_loop.body, e, bind_tc_ok]
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    step as ⟨w, ew⟩
    exact ⟨z, by rw [ez, U32.cast_U64_val_eq, ey, nats_get], by rw [ew]⟩
  · intro it it' a e
    simp only [asks.first_eight_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro r ⟨g, -⟩ i
    split
    · next c =>
      have l : i < r.val.length := by simpa using c
      rw [nats_get l, ← getElem!_pos r.val i l]
      exact g i (by simp) c
    · next c => rw [getElem!_neg (nats r.val) i (by simpa using c)]; rfl
section
variable {P : Plan} {base : field.Base} (L : Laws C P I) (hP : Valid P.terms) (hb : IsBase C P base)
include L hP hb
theorem default_near (w : Prop) : sums.Value.Insts.CoreDefaultDefault.default
    I.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst ⦃ r => NearValue C w r 0 ⦄ := by
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  unfold sums.Value.Insts.CoreDefaultDefault.default
  have e : core.default.DefaultArray.default 8#usize core.default.DefaultU64 = ok (Array.repeat 8#usize 0#u64) := by
    simp [core.default.DefaultArray.default]; rfl
  simp only [e, hz, bind_tc_ok, spec_ok]
  refine ⟨zero, ?_⟩
  split
  · rfl
  · refine (L.smalls hP _ hb).near _ _ ⟨_, L.zero.1, ?_⟩
    rw [List.replicate_append_replicate, Nat.add_sub_cancel' L.shape.2.1]; rfl
theorem along_near {w : Prop} (hw : w) (x : Slice U32) (hl : x.val.length ≤ C.pack) (ht : ¬ C.Wide → ∀ a ∈ x.val, a.val < C.top) :
    (do let t ← I.along x; sums.Value.impl.whole I t) ⦃ r => NearValue C w r (C.join (nats x.val)) ⦄ :=
  spec_bind (L.along x hl ht) fun t e => (spec_ok _).2 ⟨e, by rw [if_pos hw]; rfl⟩
theorem pt_near {w : Prop} (hw : ¬ w) (a : U32) (ht : a.val < C.top) :
    (do let x ← field.pt a; sums.Value.impl.small I base x) ⦃ r => NearValue C w r (small C a.val) ⦄ :=
  spec_bind ((L.smalls hP _ hb).pt a (.inr ht)) fun x e => spec_mono (value_small L hP hb e.1.1) fun r k => ⟨k.2, by rw [if_neg hw, k.1]; exact e.1⟩
end
/-- The count of values at a spot. -/
theorem site_count {len} (h : Facts b len) {p c} (hp : p < b.P.steps.val.length) (hc : carrier b.P p = some c) (i B : ℕ) :
    let n := (siteOf b.P b.rid b.views p c i B).count
    match (step b.P p).ring with
    | .Z k => n = units k.val * deg b.P ∨ n = units k.val
    | .Bit => n = deg b.P ∨ n = 1
    | ring => n = unitCount ring := by
  obtain ⟨-, -, er, -⟩ := carrier_facts h hp hc
  have pk : c.load.Packed → LaneRing c.load.ring ∨ ∃ n, c.load.ring = .Z n := fun k => by
    rcases (carrier_kinds h hp hc).2.2 with ⟨s, most, k, B, -⟩ | ⟨S, -⟩
    exacts [B.ring.imp_right fun ⟨n, e, _⟩ => ⟨n, e⟩, (S.unpacked k).elim]
  rw [← er]
  dsimp only [siteOf, offsets]
  by_cases k : c.load.Packed
  · rcases pk k with (e | e | e) | ⟨n, e⟩ <;> simp [e, k, classOf, unitCount]
  · cases c.load.ring <;> simp [k, unitCount]
/-- The value of a key from an answer. -/
theorem spot_take (h : On C I u b) {base} (hb : IsBase C b.P base) {p c i B a} (hc : carrier b.P p = some c) (hi : Padded b.P p i)
    (hr : classOf (step b.P p).ring = C.cls) (ha : IsSpot a (siteOf b.P b.rid b.views p c i B)) {r x k}
    (hk : Reads r x k) : let s := siteOf b.P b.rid b.views p c i B
    let y := (nextBytes (bytes x.val) k (valueBytes s)).bind (keyValue C (step b.P p).ring s)
    asks.Spot.take I a base (step b.P p).ring r x ⦃ z r' => (∃ w, NearValue C (IsWhole (step b.P p).ring) z w ∧ ∀ w' ∈ y, w = w') ∧
      Reads r' x (y.bind fun _ => k.map (· + valueBytes s)) ⦄ := by
  intro s y
  have W := h.words
  have L := h.laws
  have hP := h.framed.terms
  have m := h.framed.deg_bounds
  have bd : Bounded s := h.facts.sites p i B hi c hc
  have n : match (step b.P p).ring with
    | .Z k => s.count = units k.val * deg b.P ∨ s.count = units k.val
    | .Bit => s.count = deg b.P ∨ s.count = 1
    | ring => s.count = unitCount ring := site_count h.facts hi.1 hc i B
  have kind : s.kind = classAt (step b.P p).ring := congrArg classAt (carrier_facts h.facts hi.1 hc).2.2.1
  have fr := h.facts.rings p hi.1
  have bits := h.facts.wires.1
  obtain ⟨wh, -⟩ := L.classes _ fr hr
  obtain ⟨s1, s2, s3, s4⟩ := L.sizes
  have wide : C.Wide ↔ classOf (step b.P p).ring = 3 := by rw [hr]; rfl
  have bw := L.bits
  rw [← hr] at s1 s2
  obtain ⟨a1, -, a2, -⟩ := id ha
  replace a1 : a.«class» = s.kind := a1
  replace a2 : a.count.val = s.count := a2
  have c0 : 1 ≤ s.count := bd.2.1
  have c1 : s.count ≤ 512 := bd.2.2.1.trans (by split <;> omega)
  simp only [y]
  clear y
  generalize (step b.P p).ring = ring at *
  unfold asks.Spot.take
  simp only [Proof.Vectors.class_eq, bind_tc_ok]
  split
  · next k0 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv, a1, a2, kind, classAt_bits] at k0
    obtain rfl : ring = .K := by
      rcases fr with (e | e | e | e) | (e | e) | ⟨_, -, ⟨e, -⟩ | ⟨e, -⟩⟩ <;> subst e <;> simp [classOf] at k0 n ⊢
      omega
    have : valueBytes s = C.size True := by
      rw [Dead.size, if_pos trivial, ← wh trivial, valueBytes, valueBits, kind, n]; rfl
    rw [this]
    refine spec_bind (reader_whole W L hk) ?_
    rintro ⟨t, r1⟩ ⟨g1, g2, g3⟩
    simp only [uncurry_apply_pair, sums.Value.impl.whole, bind_tc_ok, spec_ok]
    exact ⟨⟨_, ⟨⟨g1, rfl⟩, by rw [if_pos (show IsWhole .K from trivial)]; rfl⟩, g2⟩, g3⟩
  rename_i k0
  simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv, a1, a2, kind, classAt_bits] at k0
  refine spec_bind (spot_bytes W ha bd) fun j ej => spec_bind (reader_take hk j) ?_
  rintro ⟨z, r1⟩ ⟨g1, g2, g3⟩
  replace ej : j.val = valueBytes s := ej
  rw [ej] at g1 g2 g3
  have good : ∀ w, keyValue C ring s (bytes z.val) = some w →
      (∀ w' ∈ (nextBytes (bytes x.val) k (valueBytes s)).bind (keyValue C ring s), w = w') ∧
      Reads r1 x (((nextBytes (bytes x.val) k (valueBytes s)).bind (keyValue C ring s)).bind fun _ => k.map (· + valueBytes s)) := fun w e => by
    cases e' : nextBytes (bytes x.val) k (valueBytes s) with
    | none => exact ⟨by simp, by simpa [e'] using g3⟩
    | some t => rw [← g2 t e']; exact ⟨by simp [e], by simpa [e, e'] using g3⟩
  have bad : keyValue C ring s (bytes z.val) = none → (do
      let v ← sums.Value.Insts.CoreDefaultDefault.default I.checkBigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst
      ok (v, { r1 with good := false })) ⦃ (v : sums.Value T) (r' : field.Reader) => (∃ w, NearValue C (IsWhole ring) v w ∧
        ∀ w' ∈ (nextBytes (bytes x.val) k (valueBytes s)).bind (keyValue C ring s), w = w') ∧ Reads r' x
        (((nextBytes (bytes x.val) k (valueBytes s)).bind (keyValue C ring s)).bind fun _ => k.map (· + valueBytes s)) ⦄ := fun e => by
    have : (nextBytes (bytes x.val) k (valueBytes s)).bind (keyValue C ring s) = none := by
      cases e' : nextBytes (bytes x.val) k (valueBytes s) with
      | none => rfl
      | some t => rw [← g2 t e']; exact e
    rw [this]
    exact spec_bind (default_near L hP hb _) fun v e => (spec_ok _).2 ⟨⟨_, e, by simp⟩, g3.1, rfl⟩
  simp only [uncurry_apply_pair]
  by_cases hw : C.Wide
  · have lz : valueBytes s = 2 * s.count := by rw [valueBytes, valueBits, kind, classNo_at, wide.1 hw]; simp; omega
    obtain ⟨t, et, t0, t1⟩ : ∃ t, (ring = .Z t ∨ ring = .L t ∧ t.val = 22) ∧ 1 ≤ t.val ∧ t.val ≤ 22 := by
      have := wide.1 hw
      have := bw hw
      rcases fr with (e | e | e | e) | (e | e) | ⟨t, t0, ⟨e, _⟩ | ⟨e, _⟩⟩ <;> subst e <;> simp [classOf] at * <;> omega
    have : asks.bits_of ring = ok (some t) := by rcases et with e | ⟨e, -⟩ <;> rw [e] <;> rfl
    simp only [this, bind_tc_ok]
    refine spec_bind (take_values_spec W z a.count 16#usize (by omega) (by simp)) fun r2 e2 => ?_
    rw [a2] at e2
    rcases Take.cases e2 with ⟨rfl, e⟩ | ⟨o, l, rfl, e, el⟩
    · replace e : unpack 16 s.count (bytes z.val) = none := e
      have z0 : z.val = [] := by
        refine (g1.resolve_left fun k => ?_).1
        have := number_lt (bytes z.val)
        rw [bytes_length, k, lz, pow_mul, show 256 ^ 2 = 2 ^ 16 from rfl, ← pow_mul] at this
        rw [unpack, if_pos ⟨by rw [bytes_length, k, lz]; omega, this⟩] at e
        cases e
      have : a.«class» = .Wide := by rw [a1, kind, classAt, wide.1 hw]; rfl
      simp only [asks.Spot.residues, this]
      refine spec_bind (fp.take_spec W z a.count (by omega)) fun r3 e3 => ?_
      rw [show unpackS a.count.val (bytes z.val) = none by rw [unpackS, unpack, if_neg (by rw [z0]; simp; omega)]; rfl] at e3
      obtain rfl : r3 = .Err .Malformed := (Take.cases e3).elim (·.1) fun ⟨_, _, _, k, _⟩ => by cases k
      exact bad (by rcases et with k | ⟨k, -⟩ <;> simp [k, keyValue, e])
    replace e : unpack 16 s.count (bytes z.val) = some l := e
    obtain ⟨-, l1, l2, -⟩ := Codes.unpack_some e
    replace el : nats o.deref.val = l := by rw [deref_val]; exact el
    have lo : o.deref.val.length = s.count := by rw [← l1, ← el, nats_length]
    have lt : ∀ q ∈ o.deref.val, q.val < 2 ^ 16 := fun q k => l2 _ (el ▸ List.mem_map_of_mem k)
    have un : units t.val = if 16 < t.val then 2 else 1 := by rw [units, upto]; split <;> omega
    refine spec_bind (ring_whole ring) fun f ef => ?_
    unfold asks.Spot.join
    simp only [bind_assoc_eq]
    refine spec_bind (units_spec t) fun g eg => ?_
    have : 0 < g.val := by rw [eg, un]; split <;> omega
    step as ⟨d, ed⟩
    rw [a2, eg] at ed
    rcases et with rfl | ⟨rfl, t2⟩
    · obtain rfl : f = false := by simpa [IsWhole] using ef
      have d0 : 1 ≤ d.val ∧ d.val ≤ deg b.P ∧ s.count = units t.val * d.val := by
        rw [ed]; rcases n with n | n <;> rw [n, un] <;> split <;> omega
      simp only [Bool.false_eq_true, if_false, bind_assoc_eq]
      refine spec_bind (wide_spec W o.deref t d d lt (by omega) (by omega) fun i hi => ?_) fun a1 e1 => ?_
      · rw [lo, d0.2.2, un]; split_ifs <;> omega
      refine spec_bind (first_eight_spec a1) fun a8 e8 => ?_
      simp only [el, show d.val ≠ 0 by omega, if_false] at e1
      have near : Near C a8 (C.ofCoords ((List.range d.val).map fun i => l[i]! + if 16 < t.val then l[i + d.val]! * 2 ^ 16 else 0)) := by
        refine ⟨?_, fun i hi => ?_⟩
        · rw [Loose, if_pos hw]
          refine s4 _ _ fun i => ?_
          rw [e8, e1]
          by_cases q : i < d.val
          · rw [if_pos (by omega), if_pos q, getElem!_pos (List.map _ _) i (by simpa using q)]
            rw [List.getElem_map, List.getElem_range]
            split <;> rfl
          · rw [if_neg q, ite_self, getElem!_neg (List.map _ _) i (by simpa using q)]; rfl
        · rw [s3, if_pos hw] at hi
          rw [e8, e1, if_neg (show ¬ i < d.val by omega), ite_self]
      refine spec_bind (value_small L hP hb near.1) fun w ew => (spec_ok _).2 ?_
      obtain ⟨q1, q2⟩ := good _ (by simp only [keyValue, e, ← ed]; rfl)
      exact ⟨⟨_, ⟨ew.2, by rw [if_neg (by simp [IsWhole]), ew.1]; exact near⟩, q1⟩, q2⟩
    · obtain rfl : f = true := by simpa [IsWhole] using ef
      replace n : s.count = 512 := by rw [n, unitCount, un, if_pos (by omega)]
      have d0 : d.val = 256 := by rw [ed, n, un, if_pos (by omega)]
      simp only [if_true, bind_assoc_eq, lift, bind_tc_ok]
      refine spec_bind (wide_spec W o.deref t d 0#usize lt (by omega) (by simp) fun i hi => ?_) fun a1 e1 => ?_
      · rw [lo, n, if_pos (by omega), if_pos (by simp)]; omega
      rw [← bind_assoc_eq]
      refine spec_bind (along_near L hP hb (w := IsWhole (.L t)) trivial a1.to_slice (by simp [s1, classOf]) fun k => (k hw).elim) fun w ew =>
        (spec_ok _).2 ?_
      obtain ⟨q1, q2⟩ := good (C.join (nats a1.to_slice.val)) (by
        simp only [keyValue, e, Option.map_some, to_slice_val]
        refine congrArg (some <| C.join ·) (Proof.map_of_get (f := id) (by simp) (fun i hi => ?_) |>.symm.trans (List.map_id _))
        rw [id, e1, el, d0, if_pos hi]; simp [t2])
      exact ⟨⟨_, ew, q1⟩, q2⟩
  have : asks.bits_of ring = ok none := by
    have := mt wide.2 hw
    cases ring <;> first | rfl | simp [classOf] at this
  simp only [this, bind_tc_ok]
  refine spec_bind (take_values_spec W z a.count 16#usize (by omega) (by simp)) fun r2 _ => ?_
  obtain ⟨cnt, o, q0, q1, q2, q3, q4, q5⟩ : ∃ (cnt : ℕ) (o : Option (List ℕ)), 1 ≤ cnt ∧ cnt ≤ C.pack ∧ (IsWhole ring ↔ 1 < cnt) ∧
      asks.Spot.residues a z ⦃ r => Matches Hold r (orElse .Malformed o) ⦄ ∧ (∀ l ∈ o, l.length = cnt ∧ ∀ e ∈ l, e < C.top) ∧
      keyValue C ring s (bytes z.val) = o.map fun x => if 1 < cnt then C.join x else small C x[0]! := by
    unfold asks.Spot.residues
    rw [a1, kind, s1, s2]
    rcases fr with (e | e | e | e) | (e | e) | ⟨t, t0, ⟨e, _⟩ | ⟨e, _⟩⟩ <;> subst e
    · refine ⟨1, _, le_rfl, by simp [classOf], by simp [IsWhole], a2 ▸ take_values_spec W z 1#usize a.count (by simp) (by omega), fun l e => ?_,
        by simp [keyValue]⟩
      obtain ⟨-, l1, l2, -⟩ := Codes.unpack_some e
      exact ⟨l1, fun e k => (l2 e k).trans_le (Nat.pow_le_pow_right (by omega) (by omega))⟩
    · exact ⟨s.count, _, c0, by simp [n, classOf, unitCount], by simp [IsWhole, n, unitCount], a2 ▸ take_residues_spec W z a.count (by omega),
        fun l e => ⟨(Codes.unpackQ_some e).2.1, (Codes.unpackQ_some e).2.2.1⟩, rfl⟩
    · exact (k0 ⟨rfl, n⟩).elim
    · exact ⟨s.count, _, c0, by simp [n, classOf, unitCount], by simp [IsWhole, n, unitCount], a2 ▸ take_residues_spec W z a.count (by omega),
        fun l e => ⟨(Codes.unpackQ_some e).2.1, (Codes.unpackQ_some e).2.2.1⟩, rfl⟩
    · exact ⟨s.count, _, c0, by simp [n, classOf, unitCount], by simp [IsWhole, n, unitCount], a2 ▸ fp.take_spec W z a.count (by omega),
        fun l e => ⟨Take.unpack_length (Option.filter_eq_some_iff.1 e).1, by simpa [classOf] using (Option.filter_eq_some_iff.1 e).2⟩, rfl⟩
    · exact ⟨s.count, _, c0, by simp [n, classOf, unitCount], by simp [IsWhole, n, unitCount], a2 ▸ fp.take_spec W z a.count (by omega),
        fun l e => ⟨Take.unpack_length (Option.filter_eq_some_iff.1 e).1, by simpa [classOf] using (Option.filter_eq_some_iff.1 e).2⟩, rfl⟩
    all_goals exact (hw (wide.2 rfl)).elim
  refine spec_bind q3 fun r3 e3 => ?_
  rcases Take.cases e3 with ⟨rfl, rfl⟩ | ⟨o, l, rfl, rfl, el⟩
  · exact bad q5
  obtain ⟨l1, l2⟩ := q4 l rfl
  replace el : nats o.val = l := el
  have lo : o.val.length = cnt := by rw [← l1, ← el, nats_length]
  obtain ⟨t1, t2⟩ := good _ q5
  dsimp only
  split
  · next k =>
    have k : 1 < cnt := by simpa [lo] using k
    rw [← bind_assoc_eq]
    refine spec_bind (along_near L hP hb (q2.2 k) o.deref (by rw [deref_val]; omega) fun _ e me => l2 _ (el ▸ List.mem_map_of_mem
      (by simpa using me))) fun w ew => (spec_ok _).2 ⟨⟨_, ew, ?_⟩, t2⟩
    simpa only [deref_val, el, if_pos k] using t1
  · next k =>
    have k : ¬ 1 < cnt := by simpa [lo] using k
    step as ⟨e, ee⟩
    have : e.val = l[0]! := by rw [ee, ← el, nats_get]
    rw [← bind_assoc_eq]
    refine spec_bind (pt_near L hP hb (mt q2.1 k) e (l2 _ (this ▸ bang_mem (by omega)))) fun w ew => (spec_ok _).2 ⟨⟨_, ew, ?_⟩, t2⟩
    simpa only [this, if_neg k] using t1

end Refine.SeedEngineFirm.Dispute
