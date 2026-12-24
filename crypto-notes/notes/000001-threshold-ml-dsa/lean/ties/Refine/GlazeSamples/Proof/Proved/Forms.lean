import Refine.GlazeSamples.Proof.Proved.Base
import Refine.GlazeJoined.Proof.Prove.Words
import Refine.MoulinCore.Proof.Fips.Bits
/-! # The split, the tests on the statement, lanes, sums and weights -/
noncomputable section
namespace Refine.GlazeSamples.Prover.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Flow Runs Words64 cshake digest draws eight sq stream text Named strings ip)
open Glaze.Argument (sample After labelled_after after_string after_finish)
open GlazeLasting.Setup.Turns
open MoulinUnaided.Wire (Holding)
open moulin_mpc.ring.int192 (I192)
open Score
attribute [local irreducible] Glaze.Runs

theorem split_parts (s : Input) (h : s.Short) : ∀ M ∈ [(split cshake s).1, (split cshake s).2], M.length = 257 * 257 ∧
    ∀ t < 257, ∑ i ∈ range 257, |M[257 * t + i]!| < 2 ^ 16 := by
  have c (x : ℕ) (f : Flow) : ((f (x / 2)).val / 16 ^ (x % 2) % 16 : ℕ) < 16 := Nat.mod_lt _ (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, split, List.length_map, List.length_range, true_and]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have := h t ht
    refine lt_of_mul_lt_mul_left (a := 16) (lt_of_le_of_lt (b := ∑ i ∈ range 257, (|s.rotation[257 * t + i]!| + 31)) ?_ ?_) (by decide)
    · rw [mul_sum]; refine sum_le_sum fun i hi => ?_
      rw [mem_range] at hi
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range]
      have := c (257 * t + i) (stream cshake "glaze-samples/split" [s.toss, s.context.drop 64])
      generalize s.rotation[257 * t + i]! = a at *
      generalize (_ % 16 : ℕ) = u at *
      rcases abs_cases a with e | e <;> rcases abs_cases ((a + u) / 16) with e' | e' <;> omega
    · rw [sum_add_distrib, sum_const, card_range]; simp only [nsmul_eq_mul]; omega
  · refine lt_of_le_of_lt (sum_le_card_nsmul _ _ 15 fun i hi => ?_) (by simp)
    rw [mem_range] at hi
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range, getElem!_pos (List.map _ _) _ (by simp; omega), List.getElem_map, List.getElem_range]
    have := c (257 * t + i) (stream cshake "glaze-samples/split" [s.toss, s.context.drop 64])
    rw [abs_le]; omega
theorem split_spec (st : relation.Statement) (f : (input st).Formed) (h : (input st).Short) : relation.split st ⦃ p => PartsAre p (split cshake (input st)) ⦄ := by
  have := dim_val; have big := usize_big
  have lr : st.rotation.val.length = 257 * 257 := by simpa [input, ints] using f.1
  unfold relation.split
  simp only [Std.lift, bind_tc_ok]
  step as ⟨n, en⟩; rw [this] at en; step as ⟨m, em⟩
  refine spec_bind (filled _ _ rfl m) fun coins ec => ?_
  step as ⟨c, e1⟩
  refine spec_bind (Glaze.draw_new_spec (named _ (by simp)) _ (by simp; scalar_tac)) fun d g => ?_
  simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step as ⟨d', y, y1, y2, _⟩
  step as ⟨n2, _⟩; step as ⟨n3, _⟩; step as ⟨n4, e4⟩; rw [this] at e4
  set φ := stream cshake "glaze-samples/split" [(input st).toss, (input st).context.drop 64]
  have ly : y.val.length = 33025 := by
    have : coins.slice.length = m.val := by show coins.val.length = _; rw [ec, List.length_replicate]
    rw [show y.val.length = y.length from rfl]; omega
  have at' (i : ℕ) (hi : i < y.val.length) : y.val[i].val = (φ i).val := by
    have : (bytes y.val)[i]'(by simpa [bytes] using hi) = φ i := by
      simp only [y2]; rw [GlazeJoined.read_get, zero_add]; simp [φ, Rust.parts, input, e1, bytes]
    rw [← this]; simp [bytes, byte]
  unfold relation.split_loop
  refine spec_mono (range_loop _ (257 * 257) (fun k (o : Std.Array (alloc.vec.Vec I16) 2#usize) => o.val.map (ints ·.val) =
    [(split cshake (input st)).1.take k, (split cshake (input st)).2.take k]) (fun o => o.val.map (ints ·.val) = [(split cshake (input st)).1, (split cshake (input st)).2])
    _ _ (by simp; omega) (by simp) (by simp [Array.make, ints]) ?_ ?_) fun o e => ⟨e, split_parts _ h⟩
  · rintro x it it' o hx e I
    obtain ⟨a, b, ho⟩ := List.length_eq_two.1 (show o.val.length = 2 from o.property)
    simp only [ho, List.map_cons, List.map_nil, List.cons.injEq, and_true] at I
    have la : a.val.length = x.val := by have := congrArg List.length I.1; simp [ints, split] at this; omega
    have lb : b.val.length = x.val := by have := congrArg List.length I.2; simp [ints, split] at this; omega
    unfold relation.split_loop.body
    simp only [e, bind_tc_ok, Std.lift, alloc.vec.Vec.index_slice_index]
    step as ⟨r, er⟩; step as ⟨h2, e2⟩
    step as ⟨u, eu⟩
    · simp [alloc.vec.Vec.deref_mut]; omega
    step as ⟨p, ep⟩; step as ⟨q, eq⟩; step as ⟨w, ew⟩
    have br := GlazeJoined.Prover.bnd16 r
    have vu : u.val = (φ (x.val / 2)).val := by rw [eu, ← at' _ (by omega)]; simp [alloc.vec.Vec.deref_mut, e2]
    have vc : (UScalar.hcast .I32 (w &&& 15#u8)).val = ((φ (x.val / 2)).val / 16 ^ (x.val % 2) % 16 : ℕ) := by
      have : (w &&& 15#u8).val = (φ (x.val / 2)).val / 16 ^ (x.val % 2) % 16 := by
        rw [UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, ew, vu, Nat.shiftRight_eq_div_pow, eq, ep, pow_mul]; rfl
      rw [UScalar.hcast_val_eq, this]; exact GlazeJoined.Prover.bmod_id (n := 31) (by rw [abs_lt]; omega)
    have c16 : ((φ (x.val / 2)).val / 16 ^ (x.val % 2) % 16 : ℕ) < 16 := Nat.mod_lt _ (by decide)
    have vr := GlazeJoined.Prover.cast32 r
    have rot : (input st).rotation[x.val]! = r.val := by rw [er, input, ints, getElem!_pos _ _ (by simp; omega)]; simp
    step as ⟨s9, e9⟩; step as ⟨hi, ehi⟩
    rw [Int.shiftRight_eq_div_pow, e9, vr, vc] at ehi
    have cast (z : I32) (hz : |z.val| < 2 ^ 15) : (IScalar.cast .I16 z).val = z.val := by rw [IScalar.cast_val_eq]; exact GlazeJoined.Prover.bmod_id (n := 15) hz
    step as ⟨v1, back, b1, b2⟩
    replace b1 : v1 = a := by simp only [b1, ho]; rfl
    subst b1
    step as ⟨v2, ev2⟩
    step as ⟨v3, back', b3, b4⟩
    replace b3 : v3 = b := by simp [b3, b2, ho]
    subst b3
    step as ⟨r', er'⟩
    obtain rfl : r' = r := by rw [er, er']
    step as ⟨t1, et1⟩; step as ⟨t2, et2⟩; step as ⟨v4, ev4⟩
    refine ⟨_, rfl, ?_⟩
    have top : (split cshake (input st)).1[x.val]! = hi.val := by
      rw [split, getElem!_pos _ _ (by simp; omega)]; simp only [List.getElem_map, List.getElem_range]; rw [rot, ehi]; rfl
    have len : (split cshake (input st)).1.length = 257 * 257 ∧ (split cshake (input st)).2.length = 257 * 257 := by simp [split]
    rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), ← I.1, ← I.2,
      ← getElem!_pos (split cshake (input st)).1, top]
    have low : (split cshake (input st)).2[x.val]'(by omega) = r'.val - 16 * hi.val := by rw [← top, ← rot]; simp [split]
    have fit : |hi.val| < 2 ^ 15 ∧ |t2.val| < 2 ^ 15 := by
      generalize (φ (x.val / 2)).val / 16 ^ (x.val % 2) % 16 = z at ehi c16
      clear * - ehi c16 br et1 et2 vr
      rw [abs_lt, abs_lt]; omega
    simp [ho, b2, b4, ev2, ev4, ints, low, cast hi fit.1, cast t2 fit.2, et2, et1, vr]
  · rintro it o e I
    unfold relation.split_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [I, List.take_of_length_le (by simp [split]), List.take_of_length_le (by simp [split])]⟩

variable [V : Values]
theorem formed_spec (st : relation.Statement) : relation.well_formed st ⦃ b => b = true ↔ (input st).Formed ⦄ := by
  have := dim_val; have big := usize_big
  have lc : st.c.val.length = 256 := st.c.property
  unfold relation.well_formed
  step as ⟨n, en⟩
  refine spec_bind (Pₘ := fun b => b = true ↔ (input st).rotation.length = 257 * 257 ∧ (input st).shifts.1 < 32 ∧ (input st).shifts.2 < 32 ∧ (input st).row.Taken) ?_ fun b hb => ?_
  · simp only [input, ints, List.length_map]
    split
    · step with at_bang as ⟨a, ea⟩; rw [← ea]; split
      · step with at_bang as ⟨c, ec⟩; rw [← ec]; split
        · exact spec_mono (V.takes _) fun b e => e.trans ⟨fun t => ⟨by scalar_tac, by scalar_tac, by scalar_tac, t⟩, fun t => t.2.2.2⟩
        · exact (spec_ok _).2 (iff_of_false (by simp) fun t => by scalar_tac)
      · exact (spec_ok _).2 (iff_of_false (by simp) fun t => by scalar_tac)
    · exact (spec_ok _).2 (iff_of_false (by simp) fun t => by scalar_tac)
  unfold relation.well_formed_loop
  refine spec_bind (range_loop _ 256 (fun k (x : Bool × I64) => (x.1 = true ↔ b = true ∧ ∀ y ∈ (ints st.c.val).take k, |y| ≤ 1) ∧
    x.2.val = (((ints st.c.val).take k).countP (· ≠ 0) : ℕ)) (fun (x : Bool × I64) => (x.1 = true ↔ b = true ∧ ∀ y ∈ ints st.c.val, |y| ≤ 1) ∧ (x.2.val : ℤ) = ((ints st.c.val).countP (· ≠ 0) : ℕ))
    _ _ rfl (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨o, w⟩ hi e ⟨I1, I2⟩
    have cl := List.countP_le_length (p := fun x : ℤ => decide (x ≠ 0)) (l := (ints st.c.val).take i.val)
    rw [List.length_take] at cl
    unfold relation.well_formed_loop.body
    simp only [e, bind_tc_ok, Std.lift]
    step as ⟨a, ea⟩
    refine spec_bind (Pₘ := fun c => c = true ↔ |a.val| ≤ 1) ?_ fun c hc => ?_
    · split
      · step as ⟨a', ea'⟩; rw [ea', ← ea, abs_le]; simp; scalar_tac
      · exact (spec_ok _).2 (iff_of_false (by simp) (by rw [abs_le]; scalar_tac))
    step as ⟨a', ea'⟩
    obtain rfl : a' = a := by rw [ea, ea']
    have : (IScalar.cast_fromBool .I64 (a' != 0#i64)).val = if a'.val ≠ 0 then 1 else 0 := by
      by_cases z : a' = 0#i64
      · simp [z]
      · rw [if_pos (show a'.val ≠ 0 from fun h => z (IScalar.eq_of_val_eq h)), bne_iff_ne.2 z]; simp
    dsimp only at I1 I2
    have b01 : 0 ≤ (IScalar.cast_fromBool .I64 (a' != 0#i64)).val ∧ (IScalar.cast_fromBool .I64 (a' != 0#i64)).val ≤ 1 := by split at this <;> omega
    step as ⟨w', ew⟩
    have t : (ints st.c.val).take (i.val + 1) = (ints st.c.val).take i.val ++ [a'.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [ints]; omega), ea]; simp [ints]
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [t, Bool.and_eq_true, I1, hc, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, and_assoc]
    · rw [t, List.countP_append, ew, this, I2]; by_cases z : a'.val = 0 <;> simp [z]
  · rintro it ⟨o, w⟩ e I
    unfold relation.well_formed_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [ints])] at I
    exact (spec_ok _).2 ⟨_, rfl, I⟩
  rintro ⟨o, w⟩ ⟨I1, I2⟩
  have cl : (input st).c.toList = ints st.c.val := by simp only [input, ip, ints, Vector.toList_ofFn]; exact List.ext_getElem (by rw [List.length_ofFn, List.length_map, lc]) fun i _ _ => by rw [List.getElem_ofFn, List.getElem_map, getElem!_pos]
  have all : (input st).Formed ↔ o = true ∧ w.val = st.numbers.tau.val := by
    dsimp only at I1 I2
    rw [Input.Formed, I1, hb, I2, cl, ← cl]; simp only [Vector.mem_toList_iff, and_assoc]; rfl
  simp only [uncurry_apply_pair]
  split
  · split
    · rename_i h1 h2
      refine spec_bind (V.count _ (all.2 ⟨h1, by rw [h2]⟩).2.2.2.1) fun c hc => ?_
      rw [slices_eq, bind_tc_ok]
      exact (spec_ok _).2 (iff_of_true (by scalar_tac) (all.2 ⟨h1, by rw [h2]⟩))
    · exact (spec_ok _).2 (iff_of_false (by simp) fun t => ‹¬ _› (IScalar.eq_of_val_eq (all.1 t).2))
  · exact (spec_ok _).2 (iff_of_false (by simp) fun t => ‹¬ _› (all.1 t).1)

variable [Ext] [W : Wide.Laws] [B : Packed.Laws]
theorem listed_spec (n) (h : (numbersOf n).Taken) : relation.listed_bytes n ⦃ r => r.val = listedBytes (numbersOf n) ∧ r.val < 2 ^ 13 ⦄ := by
  have := salt_val; have big := usize_big
  unfold relation.listed_bytes
  refine spec_bind (V.count n h) fun c hc => spec_bind (size_spec c (by omega)) fun s hs => ?_
  step as ⟨a, ea⟩; step with z_bytes_val as ⟨z, ez⟩; step as ⟨r, er⟩
  have : (numbersOf n).slack = n.slack.val := rfl
  rw [listedBytes, this, ← hc.1]; omega
omit V B in
theorem sums_spec (c : Slice U64) (u : field.K) {f U} (hc : Tags.Holds IsP c.val 100 f) (hu : IsE u U) :
    relation.sums c u ⦃ r => bytes r.val.val = sums f U ∧ r.val.val.length < 2 ^ 32 ⦄ := by
  have big := usize_big; have lc := hc.1; have lu : u.val.length = 5 := u.property
  unfold relation.sums
  step as ⟨n, _⟩
  simp only [sn, sd, zn, zm, bind_tc_ok, Std.lift]
  refine spec_bind (grow_spec _ (fun _ => rfl) _ _ (by simp; omega)) fun a ea => spec_bind (grow_spec _ (fun _ => rfl) _ _ (by simp [ea]; omega)) fun b eb => ?_
  have lb : b.val.length = 105 := by simp [eb, ea]; omega
  step as ⟨m, _⟩
  refine spec_bind (W.onP.pack (v := (List.range 100).map f ++ List.ofFn U.coords) _ _ ?_ (by simp; omega)) fun r e => (spec_ok _).2 ?_
  · simp only [alloc.vec.Vec.deref, eb, ea, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, List.nil_append]
    rw [show ∀ x : List U64, ∀ h, (Slice.from x h).val = x from fun _ _ => Slice.from_val ..]
    refine List.rel_append (R := IsP) (List.forall₂_of_length_eq_of_get (by simp [lc]) fun i h1 h2 => by rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map, List.getElem_range]; exact hc.2 i h1)
      (List.forall₂_of_length_eq_of_get (by simp) fun i h1 h2 => ?_)
    have := hu ⟨i, by simpa using h2⟩
    rw [getElem!_pos _ _ (by simpa using h1)] at this; rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn]; simp only [Array.val_to_slice]; exact this
  · have e' : bytes r.val = sums f U := by simpa [sums] using e
    have : r.val.length = (sums f U).length := by rw [← e', bytes, List.length_map]
    exact ⟨e', by dsimp only; rw [this]; simp [sums, Kind.packed]⟩
omit V W B
theorem z_spec (z : Slice I64) (l : z.length = 59) (h : ∀ a ∈ z.val, |a.val| < 2 ^ 24) :
    relation.z_bytes z ⦃ r => bytes r.val = Packed.samples 25 ((ints z.val).map fun a => (a + 2 ^ 24).toNat) ∧ r.val.length = 185 ⦄ := by
  have := rows_val; have big := usize_big; obtain ⟨t, et, bt⟩ := test_bits; have lz : z.val.length = 59 := l
  unfold relation.z_bytes relation.z_bytes_loop
  refine spec_bind z_bytes_val fun n _ => spec_bind (range_loop _ 59 (fun k (m : alloc.vec.Vec U64) => nats m.val = ((ints z.val).take k).map fun a => (a + 2 ^ 24).toNat)
    (fun m => nats m.val = (ints z.val).map fun a => (a + 2 ^ 24).toNat) _ _ this (by simp) (by simp [nats]) ?_ ?_) fun m hm => ?_
  · rintro j it it' m hj e I
    have lm : m.val.length ≤ 59 := by have := congrArg List.length I; simp [nats] at this; omega
    unfold relation.z_bytes_loop.body
    simp only [e, et, bt, bind_tc_ok, Std.lift]
    step as ⟨a, ea⟩; step as ⟨b, eb⟩; step as ⟨c, ec⟩
    have := abs_lt.1 (h a (ea ▸ List.getElem_mem _))
    have vc : c.val = 2 ^ 24 := by rw [ec, show b.val = 24 by omega]; simp [I64.size, I64.numBits]; rfl
    step as ⟨d, ed⟩; step as ⟨m', em⟩
    refine ⟨_, rfl, ?_⟩
    have := GlazeJoined.Prover.hcastU d (by omega)
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [ints]; omega), List.map_append, ← I, em]
    simp only [nats, ints, List.map_append, List.map_cons, List.map_nil, List.getElem_map, Option.toList_some, ← ea]; congr 2; omega
  · rintro it m e I
    unfold relation.z_bytes_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ints]; omega)] at I⟩
  have lm : m.val.length = 59 := by have := congrArg List.length hm; simp [nats, ints] at this; omega
  rw [z_form_eq, bind_tc_ok]
  refine spec_mono (Moulin.Bits.write_words_spec _ _ _ (by simp) (by simpa [this] using lm) (fun y hy => ?_) (by simp; omega) (by simp; omega)) fun r e => ?_
  · replace hy : y ∈ nats m.val := by simpa using hy
    simp only [hm, ints, List.map_map, List.mem_map] at hy
    obtain ⟨a, ha, rfl⟩ := hy; have := abs_lt.1 (h a ha); show (a.val + 2 ^ 24).toNat < 2 ^ 25; omega
  · have e' : bytes r.val = Packed.samples 25 ((ints z.val).map fun a => (a + 2 ^ 24).toNat) := by rw [← hm]; exact (by simpa using e : bytes r.val = Moulin.Bits.wrote 25 (nats m.val))
    exact ⟨e', by rw [← List.length_map byte, show r.val.map byte = _ from e']; simp [Packed.samples, ints, l]⟩

/-- The lists hold five lanes on m places. -/
def LanesAre (x : List (alloc.vec.Vec U64)) (m : ℕ) (L : List (List F)) : Prop := List.Forall₂ (Holding ·.val ·) x L ∧ L.length = 5 ∧ ∀ l ∈ L, l.length = m
theorem lanes_runs [S : GlazeLasting.Streams.Laws] (pd : Std.Array U8 64#usize) (p h : Usize) (masks counters : Slice U8) (m : Usize) (h1 : masks.length < 2 ^ 32)
    (h2 : counters.length < 2 ^ 32) (hm : 5 ≤ m.val) : Runs (relation.lanes pd (Array.make 2#usize [p, h]) masks counters m)
      (lanes (bytes pd.val) p.val h.val (bytes masks.val) (bytes counters.val) m.val) fun r L => LanesAre r.val m.val L := by
  have five := hashed_val; have big := usize_big
  unfold relation.lanes lanes
  simp only [Std.lift, bind_tc_ok]
  refine Runs.step (spec_mono (labelled_after _ "glaze-samples/columns" (by decide) (by decide) (by decide)) fun x0 e0 => ?_)
  refine Runs.step (spec_mono (after_string _ _ e0 (by simp)) fun x1 e1 => Runs.step ?_)
  step as ⟨a, ea⟩; refine Runs.step ?_; step as ⟨b, eb⟩
  refine Runs.step (spec_mono (after_string _ _ e1 (by simp)) fun x2 e2 => Runs.step (spec_mono (after_string _ _ e2 h1) fun x3 e3 => ?_))
  refine Runs.step (spec_mono (after_string _ _ e3 h2) fun x4 e4 => Runs.step (spec_mono (after_finish _ e4) fun s g => ?_))
  refine Runs.step (spec_mono (filled _ _ rfl m) fun v ev => Runs.step (spec_mono (filled _ v (vec_clone _ (fun _ => rfl) v) _) fun out eo => ?_))
  set f := stream cshake "glaze-samples/columns" [bytes pd.val, le 1 p.val ++ le 1 h.val, bytes masks.val, bytes counters.val]
  replace g : Gives s f 0 := by simpa [f, stream, strings, ea, eb, Array.make, GlazeLasting.Trees.le_cast] using g
  let full (x : List F × ℕ) := x.1 ++ (List.range 5).map fun j => if j = x.2 then (1 : F) else 0
  have zero : Holding v.val (.replicate m.val (0 : F)) := by rw [ev, Holding]; simp [nats, moulin_core.field.Fp.ZERO]
  refine mapped ?_
  show Runs _ _ fun (r : alloc.vec.Vec (alloc.vec.Vec U64)) (y : List (List F) × ℕ) => LanesAre r.val m.val (y.1.zipIdx.map full)
  rw [show draws (draws (sample f) (m.val - 5)) 5 = draws (draws (sample f) (m.val - 5)) params.HASHED.val by rw [five]]
  unfold relation.lanes_loop0
  refine Runs.draws_loop _ _ (fun xs j (x : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec U64)) => Gives x.1 f j ∧ (∀ l ∈ xs, l.length = m.val - 5) ∧
    List.Forall₂ (Holding ·.val ·) x.2.val (xs.zipIdx.map full ++ .replicate (5 - xs.length) (.replicate m.val 0))) _ _ _ _ ⟨g, by simp, ?_⟩ ?_ ?_
  · rw [eo, five]; simp [List.replicate, zero]
  · rintro l it it' ⟨s, o⟩ xs j hl e hx ⟨g, I1, I2⟩
    dsimp only at g I2
    have lo : o.val.length = 5 := by rw [I2.length_eq]; simp; omega
    have row : Holding o.val[l.val]!.val (.replicate m.val (0 : F)) := by
      have := List.Forall₂.get I2 (i := l.val) (by omega) (by simp; omega)
      rw [getElem!_pos _ _ (by omega)]; simpa [List.getElem_append_right, hx] using this
    simp only [relation.lanes_loop0.body, e, bind_tc_ok]
    refine Runs.step ?_; step as ⟨n, en⟩
    rw [show draws (sample f) (m.val - 5) = draws (sample f) n.val by congr 1; omega]
    refine after (Q := fun r y => Gives r.1 f y.2 ∧ y.1.length = n.val ∧ ∃ u, r.2.val = o.val.set l.val u ∧ Holding u.val (y.1 ++ .replicate 5 0)) ?_ ?_
    · unfold relation.lanes_loop0_loop0
      refine Runs.draws_loop _ _ (fun ys j (x : mldsa.keccak.Stream × alloc.vec.Vec (alloc.vec.Vec U64)) => Gives x.1 f j ∧
        ∃ u, x.2.val = o.val.set l.val u ∧ Holding u.val (ys ++ .replicate (m.val - ys.length) 0)) _ _ _ _ ⟨g, _, ?_, row⟩ ?_ ?_
      · rw [getElem!_pos _ _ (by omega), List.set_getElem_self]
      · rintro k it it' ⟨s, q⟩ ys j hk e hy ⟨g, u, eq, hu⟩
        simp only [relation.lanes_loop0_loop0.body, e, bind_tc_ok]
        refine after (S.draw_p s g) ?_
        rintro ⟨x, s'⟩ ⟨X, j'⟩ ⟨w, g'⟩
        have lu := Holding.length hu
        dsimp only at eq; simp only [alloc.vec.Vec.index_mut_slice_index, uncurry_apply_pair]
        refine spec_bind (vec_mut q l (by rw [eq]; simp; omega)) ?_
        rintro ⟨v1, back⟩ ⟨c1, c2⟩
        obtain rfl : v1 = u := by rw [c1, eq, getElem!_pos _ _ (by simp; omega)]; simp
        refine spec_bind (vec_mut v1 k (by simp at lu; omega)) ?_
        rintro ⟨_, back'⟩ ⟨-, c4⟩
        refine (spec_ok _).2 ⟨_, rfl, g', _, by rw [c2, eq, List.set_set], ?_⟩
        rw [c4, Holding, nats, List.map_set, show v1.val.map _ = _ from hu, show x.val = X.val from w, ← List.map_set, ← hy,
          show m.val - ys.length = m.val - (ys.length + 1) + 1 by omega]
        simp [List.replicate_succ]
      · rintro it it' ⟨s, q⟩ ys j e hy ⟨g, u, eq, hu⟩
        simp only [relation.lanes_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, g, hy, u, eq, by rwa [show m.val - ys.length = 5 by omega] at hu⟩
    rintro ⟨s', q⟩ ⟨ys, j'⟩ ⟨g', hy, u, eq, hu⟩
    have lu := Holding.length hu
    dsimp only at eq hy hu; simp only [alloc.vec.Vec.index_mut_slice_index, uncurry_apply_pair]
    refine spec_bind (vec_mut q l (by rw [eq]; simp; omega)) ?_
    rintro ⟨v1, back⟩ ⟨c1, c2⟩
    obtain rfl : v1 = u := by rw [c1, eq, getElem!_pos _ _ (by simp; omega)]; simp
    simp only [uncurry_apply_pair]
    step as ⟨n1, e1⟩; step as ⟨n2, e2⟩
    refine spec_bind (vec_mut v1 n2 (by simp at lu; omega)) ?_
    rintro ⟨_, back'⟩ ⟨-, c4⟩
    refine (spec_ok _).2 ⟨_, rfl, g', fun y hy' => (List.mem_append.1 hy').elim (I1 y) fun h => by rw [List.mem_singleton.1 h]; show ys.length = _; omega, ?_⟩
    have new : Holding (back' moulin_core.field.Fp.ONE).val (full (ys, l.val)) := by
      rw [c4, Holding, nats, List.map_set, show v1.val.map _ = _ from hu, show (moulin_core.field.Fp.ONE).val = (1 : F).val by
        simp [moulin_core.field.Fp.ONE]; rfl, ← List.map_set, List.set_append_right _ _ (by omega), show n2.val - ys.length = l.val by omega]
      congr 2; have : l.val < 5 := by omega
      generalize l.val = c at this; interval_cases c <;> rfl
    dsimp only
    rw [c2, eq, List.set_set, List.zipIdx_append, List.map_append, List.length_append, hx]
    have := set_rel I2 l.val new
    rw [List.set_append_right _ _ (by simp [hx]), show 5 - xs.length = 5 - (l.val + 1) + 1 by omega] at this
    simpa [List.replicate_succ, hx] using this
  · rintro it it' ⟨s, o⟩ xs j e hx ⟨g, I1, I2⟩
    simp only [relation.lanes_loop0.body, e, bind_tc_ok]
    rw [hx, five] at I2
    refine (spec_ok _).2 ⟨_, rfl, by simpa using I2, by simp [hx, five], fun l hl => ?_⟩
    obtain ⟨⟨y, i⟩, hy, rfl⟩ := List.mem_map.1 hl
    have := I1 y (List.fst_mem_of_mem_zipIdx hy); simp [full]; omega
theorem LanesAre.lanes {x m L} (h : LanesAre x m L) : Tags.Lanes IsP x 5 m fun l v => (L[l]!)[v]! := by
  have lx : x.length = 5 := h.1.length_eq.trans h.2.1
  refine ⟨lx, fun i hi => ?_⟩
  have a := List.Forall₂.get h.1 hi (by rw [h.2.1]; omega)
  have b := h.2.2 _ (List.getElem_mem (show i < L.length by rw [h.2.1]; omega))
  simp only [List.get_eq_getElem] at a
  dsimp only; rw [getElem!_pos L i (by rw [h.2.1]; omega)]
  exact holds_of a b

variable [W : Wide.Laws] [B : Packed.Laws] [V : Values] [Q : Weigh]
omit W B in
theorem weights_runs (st : relation.Statement) (f : (input st).Formed) (a b c z : Slice U8) (la : a.length < 2 ^ 32) (lb : b.length < 2 ^ 32) (lc : c.length < 2 ^ 32)
    (lz : z.length < 2 ^ 32) : let φ := stream cshake "glaze-samples/weights" [(input st).binding, bytes a.val, bytes b.val, bytes z.val, bytes c.val]
    Runs (relation.weights st (Array.make 3#usize [a, b, c]) z) (draws (sample φ) (5 * (count (input st).row.slack - 385)) 64) fun r y =>
      bytes r.1.val = read φ 0 64 ∧ List.Forall₂ IsE r.2.val (Kq.group y.1 (count (input st).row.slack - 385)) := by
  intro φ
  unfold relation.weights
  simp only [Std.lift, bind_tc_ok]
  refine Runs.step ?_; step as ⟨u0, q0⟩; refine Runs.step ?_; step as ⟨_, _⟩
  obtain rfl : u0 = a := q0
  refine Runs.step (spec_mono (opening_spec _ "glaze-samples/weights" (by decide) (by decide) (by decide) st _ la) fun x0 h0 => ?_)
  refine Runs.step ?_; step as ⟨u1, q1⟩; refine Runs.step ?_; step as ⟨_, _⟩
  obtain rfl : u1 = b := q1
  refine Runs.step (spec_mono (after_string _ _ h0 lb) fun x1 h1 => Runs.step (spec_mono (after_string _ z h1 lz) fun x2 h2 => ?_))
  refine Runs.step ?_; step as ⟨u2, q2⟩; refine Runs.step ?_; step as ⟨_, _⟩
  obtain rfl : u2 = c := q2
  refine Runs.step (spec_mono (after_string _ _ h2 lc) fun x3 h3 => Runs.step (spec_mono (after_finish _ h3) fun s g0 => ?_))
  replace g0 : Gives s φ 0 := by simpa [φ, stream, strings] using g0
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  refine Runs.step ?_
  refine spec_mono (Mldsa.squeeze_spec s _ g0) ?_
  rintro ⟨s', pd⟩ ⟨l1, l2, g1⟩
  simp only [uncurry_apply_pair]
  have l64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by simp
  rw [l64] at l1 l2 g1
  refine Runs.step (spec_mono (V.count _ f.2.2.2.1) fun n ec => ?_)
  have cc : count (input st).row.slack = n.val := ec.1.symm
  rw [cc]
  refine after (Q.draw s' n g1 (by omega) ec.2.2) ?_
  rintro ⟨chi, _⟩ ⟨x, _⟩ ⟨hc, -⟩
  exact (spec_ok _).2 ⟨by rw [back_val _ _ l1]; exact l2, hc⟩
theorem weighed_runs (st : relation.Statement) (ok : InputOk st) (f : (input st).Formed) (listed : Slice U8) (path : Usize) (all : Slice I192) {A}
    (g : Slice I16) (z : Slice I64) (ha : Bigs all.val A) (fit : Fit A) (la : 466 ≤ A.length ∧ A.length ≤ 557) (ll : path.val + 217 ≤ listed.length ∧ listed.length < 2 ^ 20)
    (hg : g.length = 59 * 391 ∧ ∀ a ∈ g.val, |a.val| ≤ 190) (hz : z.length = 59) :
    Runs (relation.formed st listed path all g z) (formed (input st) (bytes listed.val) path.val A) fun r y =>
      bytes r.1.val = y.1 ∧ bytes r.2.1.val = y.2.1 ∧ Weighs r.2.2 (input st) (ints g.val) (ints z.val) y.2.2 := by
  have := y_val; have := top_val; have := salt_val; have big := usize_big
  have lv : all.val.length = A.length := by rw [← ha, List.length_map]
  have sub {x : List ℤ} (h : x ⊆ A) : Fit x := fun y hy => fit y (h hy)
  unfold relation.formed
  simp only [core.slice.index.Slice.index, zd, Std.lift, bind_tc_ok]
  refine Runs.step (spec_mono (slice_to all _ (by omega)) fun s0 e0 => Runs.step (spec_mono (packed_spec s0 (v := A.take 400)
    (by rw [Bigs, e0, List.map_take, ha, y_val]) (sub (List.take_subset ..)) (by simp [e0]; omega)) fun z0 p0 => ?_))
  refine Runs.step (spec_mono (slice_range all _ _ (by omega)) fun s1 e1 => Runs.step (spec_mono (packed_spec s1 (v := (A.drop 400).take 66)
    (by rw [Bigs, e1, List.map_take, List.map_drop, ha, y_val, top_val]) (sub (List.Subset.trans (List.take_subset ..) (List.drop_subset ..))) (by simp [e1]; omega)) fun z1 p1 => ?_))
  refine Runs.step (spec_mono (slice_from all _ (by omega)) fun s2 e2 => Runs.step (spec_mono (packed_spec s2 (v := A.drop 466)
    (by rw [Bigs, e2, List.map_drop, ha, top_val]) (sub (List.drop_subset ..)) (by simp [e2]; omega)) fun z2 p2 => ?_))
  refine Runs.step ?_; step as ⟨a0, c0⟩; refine Runs.step ?_; step as ⟨a1, c1⟩; refine Runs.step ?_; step as ⟨a2, c2⟩
  obtain rfl : a0 = z0 := c0; obtain rfl : a1 = z1 := c1; obtain rfl : a2 = z2 := c2
  refine Runs.step (spec_mono z_bytes_val fun n en => Runs.step ?_)
  step as ⟨i, ei⟩
  refine Runs.step (spec_mono (slice_from listed i (by scalar_tac)) fun zs ez => ?_)
  unfold formed
  have ez' : bytes zs.val = (bytes listed.val).drop ((bytes listed.val).length - 185) := by
    have : i.val = listed.val.length - 185 := by rw [ei, en]; rfl
    rw [ez, bytes, bytes, List.map_drop, List.length_map, this]
  have := weights_runs st f a0.val.deref a1.val.deref a2.val.deref zs (by have := p0.2; simp; omega) (by have := p1.2; simp; omega) (by have := p2.2; simp; omega)
    (by have := ll.2; simp only [Slice.length, ez, List.length_drop] at *; omega)
  simp only [alloc.vec.Vec.deref, Slice.from_val, p0.1, p1.1, p2.1, ez'] at this
  refine Runs.bind this ?_
  rintro ⟨pd, chi⟩ ⟨x, _⟩ - ⟨epd, hc⟩
  refine Runs.some ?_
  simp only [uncurry_apply_pair, bind_tc_ok]
  step as ⟨j, ej⟩
  refine spec_bind (slice_to listed j (by scalar_tac)) fun hd eh => ?_
  refine spec_bind (GlazeJoined.wire_digest_spec (named _ (by simp)) _ (by simp [eh]; omega)) fun ctx ectx => ?_
  refine spec_bind (Q.new st chi g z _ ok f hc (by simp [Kq.group, input, numbersOf]) hg.1 hg.2 hz) fun Wt hW => (spec_ok _).2 ⟨epd, ?_, hW⟩
  rw [ectx, ← epd]; simp [Rust.parts, eh, ej, bytes, salt_val]

end Refine.GlazeSamples.Prover.Own
