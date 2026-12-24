import Refine.FrazilRobust.Proof.Batch.Base
import Refine.SeedEngine.Proof.Wide
import Refine.SeedEngine.Proof.Wire.Put
/-! # Replies, descriptions and public terms -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Parts
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open frazil.batch (Lift Kits Builder)
open frazil_robust.batch (Layout Opening Row Replies)
open seed_engine.program (Plan Program Wire Public)
open Refine.Frazil.Proof Refine.SeedEngineFirm.Proof
variable {R : Type} {I : Replies R} {x : R} {n : ℕ} {h : Heard} {s : items.Source} {L : Layout}

theorem words_data (d : seed_engine.store.Data) : seed_engine.store.Data.words d ⦃ r => r.val = match d with | .Words x => x.val | _ => [] ⦄ := by
  cases d <;> simp [seed_engine.store.Data.words, Shared0Slice.Insts.CoreDefaultDefault.default]
theorem wide_data (d : seed_engine.store.Data) : seed_engine.store.Data.wide d ⦃ r => r.val = match d with | .Wide x => x.val | _ => [] ⦄ := by
  cases d <;> simp [seed_engine.store.Data.wide, Shared0Slice.Insts.CoreDefaultDefault.default]
theorem heard (v : alloc.vec.Vec seed_engine.store.Data) (u : Usize) (hu : u.val < v.val.length) :
    seed_engine.store.Data.wide v.val[u.val] ⦃ r => r.val = (heardIn v).wide u.val ⦄ ∧
    seed_engine.store.Data.words v.val[u.val] ⦃ r => r.val = (heardIn v).bits u.val ⦄ := by
  simp only [heardIn, word_self, Batch.numbers, Batch.packedBits, List.getElem?_eq_getElem hu]
  exact ⟨spec_mono (wide_data _) fun r e => by rw [e]; cases v.val[u.val] <;> rfl, spec_mono (words_data _) fun r e => by rw [e]; cases v.val[u.val] <;> rfl⟩
theorem hearing : Hearing := by
  refine ⟨fun r u hu => ?_, fun c u hu => ?_⟩
  · simpa only [seed_engine.run.Run.Insts.Frazil_robustBatchReplies.wide, seed_engine.run.Run.Insts.Frazil_robustBatchReplies.bits,
      seed_engine.run.Run.public_wide, seed_engine.run.Run.public_bits, seed_engine.store.Store.public, vix, vat _ u hu, bind_tc_ok] using heard _ u hu
  · simpa only [seed_engine.relay.Relay.Insts.Frazil_robustBatchReplies.wide, seed_engine.relay.Relay.Insts.Frazil_robustBatchReplies.bits,
      seed_engine.relay.Relay.public_wide, seed_engine.relay.firm.Relay.public, vix, vat _ u hu, bind_tc_ok] using heard _ u hu

/-! ## The wires of a nonce -/
theorem read_part_spec (W : Words64) (l : Slice Lift) (a t : Usize) (out) (ha : a.val < 2) (ht : t.val < 2 ^ 32) (ho : out.val.length + l.val.length < 2 ^ 32) :
    batch.read_part l (a, t) out ⦃ r => r.val.map (fun a => (a.1.val, a.2.1.val, a.2.2.val)) =
      out.val.map (fun a => (a.1.val, a.2.1.val, a.2.2.val)) ++ l.val.map fun l => (l.drawn.val, places a.val * t.val, places a.val) ⦄ := by
  have := huge W
  have := places_le a.val
  simp only [batch.read_part, batch.read_part_loop]
  refine spec_mono (cat_loop (fun (o : alloc.vec.Vec (Wire × Usize × Usize)) => o.val.map fun a => (a.1.val, a.2.1.val, a.2.2.val)) _
    (fun i => (l.val[i]?.map fun l => (l.drawn.val, places a.val * t.val, places a.val)).toList) (fun i o => o.val.length = out.val.length + i) _ _ rfl ?_ ?_) ?_
  · rintro i it it' o hi e - hl
    have hi : i.val < l.val.length := by simpa using hi
    simp only [batch.read_part_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat l i hi]
    step with places_spec a ha as ⟨c, hc⟩
    have : c.val * t.val ≤ 1536 * 2 ^ 32 := Nat.mul_le_mul (by omega) ht.le
    step as ⟨d, hd⟩
    step with places_spec a ha as ⟨c', hc'⟩
    step as ⟨o', ho'⟩
    exact ⟨_, rfl, by simp [ho', hi, hd, hc, hc'], by simp [ho', hl]; omega⟩
  · intro it it' o e
    simp only [batch.read_part_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
  · rintro r ⟨e, -⟩
    rw [e, Slice.len_val, ← map_range l.val _ (fun i => (l.val[i]?.elim (0, 0, 0) fun l => (l.drawn.val, places a.val * t.val, places a.val))) fun i hi => by simp [hi],
      List.map_eq_flatMap (l := List.range _)]
    exact congrArg _ (List.flatMap_congr fun i hi => by simp [List.mem_range.1 hi])
/-- The lifts of a slot that has nonces. -/
theorem lifts_at {k : ℕ} (hk : k < L.nonces.val.length) (a : Usize) (ha : a.val < 2) :
    Array.index_usize L.nonces.val[k] a ⦃ v => v.val = liftsOf L k a.val ⦄ := by
  rw [SeedEngine.Proof.Gr.aget _ a (by simpa using ha), spec_ok, liftsOf, List.getElem?_eq_getElem hk]; rfl
theorem reads_spec (W : Words64) (sh : Shaped s L) (y : Usize) (h0 : 0 < s.slots.val) (hy : y.val < s.order.attempts.val) (h128 : s.order.attempts.val ≤ 128) :
    Layout.reads L s y ⦃ r => r.val.map (fun a => (a.1.val, a.2.1.val, a.2.2.val)) = drawnFor s L y.val ⦄ := by
  unfold Layout.reads
  step with slot_spec' s y h0 as ⟨k, hk⟩
  have lt : k.val < L.nonces.val.length := by rw [hk, sh.slots.1]; exact slot_lt h0 hy
  rw [vat _ k lt, bind_tc_ok]
  step as ⟨t, ht⟩
  have : t.val ≤ y.val := ht ▸ Nat.div_le_self ..
  step with lifts_at lt 0#usize (by simp) as ⟨v, hv⟩
  have l0 := (sh.nonces _ lt 0 (by simp)).1
  have l1 := (sh.nonces _ lt 1 (by simp)).1
  refine spec_bind (read_part_spec W v.deref 0#usize t _ (by simp) (by omega) (by simp [hv, l0])) fun o ho => ?_
  step with lifts_at lt 1#usize (by simp) as ⟨v', hv'⟩
  have lo := congrArg List.length ho
  refine spec_mono (read_part_spec W v'.deref 1#usize t o (by simp) (by omega) (by simp [hv, hv', l0, l1] at lo ⊢; omega)) fun r e => ?_
  rw [e, ho, drawnFor, ← hk, ← ht]
  simp [hv, hv', List.range_succ]

/-! ## Descriptions -/
theorem pack_length (w : ℕ) (l : List ℕ) : (pack w l).length = (l.length * w + 7) / 8 := le_length ..
theorem toldLift_length {a t count : ℕ} {l : Lift} {i : ℕ} (hl : Lifted n h (places a * count) l) (ht : t < count) :
    (toldLift h a t (l, i)).length = (if l.square.isSome then places a / 8 * liftBits a i else 0) + if l.kept.isSome then places a / 8 else 0 := by
  have : places a * t + places a ≤ places a * count := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ht
  have d : places a = 8 * (places a / 8) := by unfold places; split <;> rfl
  simp only [toldLift, List.length_append]
  congr 1
  · rcases e : l.square with _ | u
    · rfl
    · have := (hl.1 u e).2
      simp only [Option.elim_some, pack_length, List.length_map, nats_length, List.length_take, List.length_drop, Option.isSome_some, if_true]
      rw [min_eq_left (by omega), d, Nat.mul_div_cancel_left _ (by norm_num), mul_assoc]; omega
  · cases l.kept <;> simp
theorem tell_spec (W : Words64) (hh : Hears I x n h) (l : Lift) (a i t : Usize) (out) (ha : a.val < 2) {count : ℕ} (hl : Lifted n h (places a.val * count) l)
    (ht : t.val < count) (hc : count ≤ 128) (ho : out.val.length < 2 ^ 32) :
    batch.tell I l x (a, i, t) out ⦃ r => bytes r.val = bytes out.val ++ toldLift h a.val t.val (l, i.val) ⦄ := by
  have := huge W
  have := places_le a.val
  have := liftBits_le a.val i.val ha
  have m : places a.val * t.val + places a.val ≤ places a.val * count := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ht
  have : places a.val * count ≤ 1536 * 128 := Nat.mul_le_mul (by omega) hc
  have d : places a.val = 64 * (places a.val / 64) := by unfold places; split <;> rfl
  simp only [batch.tell, toldLift]
  step with places_spec a ha as ⟨c, hc⟩
  refine spec_bind (Pₘ := fun o => bytes o.val = bytes out.val ++ (l.square.elim [] fun u => pack (liftBits a.val i.val)
    ((nats (((h.wide u.val).drop (c.val * t.val)).take c.val)).map (· % 2 ^ liftBits a.val i.val))) ∧ o.val.length < 2 ^ 33) ?_ fun o ⟨e1, lo⟩ => ?_
  · rcases e : l.square with _ | u
    · simp; omega
    · obtain ⟨u1, u2⟩ := hl.1 u e
      dsimp only
      step with (hh u u1).1 as ⟨v, hv⟩
      step as ⟨j, hj⟩
      step with from_spec v j (by rw [hv, hj, hc]; omega) as ⟨v1, h1⟩
      step with upto_spec v1 c (by rw [h1, hv, List.length_drop, hj, hc]; omega) as ⟨v2, h2⟩
      step with bits_spec a i ha as ⟨b, hb⟩
      have l2 : v2.val.length ≤ c.val := by rw [h2]; simp
      refine spec_mono (SeedEngine.Proof.put_wide_spec W out v2 b (by omega) (by omega) (by omega)) fun r e => ⟨by simp [e, h2, h1, hv, hj, hb], ?_⟩
      have := congrArg List.length e
      simp only [bytes_length, List.length_append, pack_length, List.length_map, nats_length] at this
      have : v2.val.length * b.val ≤ 1536 * 17 := Nat.mul_le_mul (by omega) (by omega)
      omega
  · rw [← hc]
    rcases e : l.kept with _ | u
    · simp [e1]
    · obtain ⟨u1, u2⟩ := hl.2 u e
      dsimp only
      step with (hh u u1).2 as ⟨v, hv⟩
      step as ⟨j, hj⟩
      have m' : j.val * t.val + j.val ≤ (h.bits u.val).length := by
        have : 64 * (j.val * t.val + j.val) ≤ 64 * (h.bits u.val).length := by rw [Nat.mul_add, ← mul_assoc, hj, hc, ← d]; omega
        omega
      have := v.property
      step as ⟨k, hk⟩
      step with from_spec v k (by rw [hv]; omega) as ⟨v1, h1⟩
      step as ⟨j', hj'⟩
      step with upto_spec v1 j' (by rw [h1, hv, List.length_drop]; omega) as ⟨v2, h2⟩
      refine spec_mono (SeedEngine.Proof.put_bits_spec W o v2 c (by omega) (by rw [h2, h1, hv, List.length_take, List.length_drop]; omega) (by omega))
        fun r e => ?_
      rw [e, e1, h2, h1, hv, hk, hj, hj', show (c.val + 7) / 8 = c.val / 8 by omega]
      simp
theorem tell_part_spec (W : Words64) (hh : Hears I x n h) (l : Slice Lift) (a t : Usize) (out) (ha : a.val < 2) {count : ℕ}
    (hl : ∀ u ∈ l.val, Lifted n h (places a.val * count) u) (h5 : l.val.length = 5 + a.val) (ht : t.val < count) (hc : count ≤ 128)
    (ho : out.val.length < 2 ^ 31) :
    batch.tell_part I l x (a, t) out ⦃ r => bytes r.val = bytes out.val ++ l.val.zipIdx.flatMap (toldLift h a.val t.val) ⦄ := by
  simp only [batch.tell_part, batch.tell_part_loop]
  step with widths_spec a ha as ⟨w, hw⟩
  step as ⟨b, hb⟩
  refine spec_mono (cat_loop (fun (o : alloc.vec.Vec U8) => bytes o.val) _ (fun i => l.val[i]?.elim [] fun u => toldLift h a.val t.val (u, i))
    (fun i o => o.val.length ≤ out.val.length + 4000 * i) _ _ le_rfl ?_ ?_) ?_
  · rintro i it it' o hi e - lo
    have hi' : i.val < l.val.length := by omega
    simp only [batch.tell_part_loop.body, e, bind_tc_ok, uncurry_apply_pair, sat l i hi']
    step with tell_spec W hh _ a i t o ha (hl _ (List.getElem_mem hi')) ht hc (by omega) as ⟨o', ho'⟩
    refine ⟨_, rfl, by simp [ho', hi'], ?_⟩
    have := congrArg List.length ho'
    have := places_le a.val
    have := liftBits_le a.val i.val ha
    have : places a.val / 8 * liftBits a.val i.val ≤ 192 * 17 := Nat.mul_le_mul (by omega) (by omega)
    simp only [bytes_length, List.length_append, toldLift_length (hl _ (List.getElem_mem hi')) ht] at *
    split_ifs at * <;> omega
  · intro it it' o e
    simp only [batch.tell_part_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
  · rintro r ⟨e, -⟩
    rw [e, show b.val = l.val.length by omega, flatMap_range l.val (toldLift h a.val t.val) _ fun i hi => by simp [hi]]
theorem told_part_length {a t count : ℕ} (ha : a < 2) {l : List Lift} (hl : ∀ u ∈ l, Lifted n h (places a * count) u) (ht : t < count) (h5 : l.length = 5 + a)
    (hs : ∀ u ∈ l.zipIdx, u.1.square.isSome ∧ (u.1.kept.isSome ↔ u.2 < 4 + a)) :
    (l.zipIdx.flatMap (toldLift h a t)).length = if a = 0 then 13280 else 17472 := by
  rw [List.length_flatMap, List.map_congr_left (g := fun u => places a / 8 * liftBits a u.2 + if u.2 < 4 + a then places a / 8 else 0) fun u hu => by
    rw [toldLift_length (hl _ (List.fst_mem_of_mem_zipIdx hu)) ht, if_pos (hs u hu).1, if_congr (hs u hu).2 rfl rfl],
    show (fun u : Lift × ℕ => places a / 8 * liftBits a u.2 + if u.2 < 4 + a then places a / 8 else 0) =
      (fun i => places a / 8 * liftBits a i + if i < 4 + a then places a / 8 else 0) ∘ Prod.snd from rfl, ← List.map_map, List.zipIdx_map_snd, h5]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals decide
theorem describe_spec (W : Words64) (hh : Hears I x n h) (sh : Shaped s L) (rp : Replied s L n h) (y : Usize) (h0 : 0 < s.slots.val)
    (hy : y.val < s.order.attempts.val) (h128 : s.order.attempts.val ≤ 128) :
    Layout.describe I L s x y ⦃ r => bytes r.val = description h s L y.val ∧ r.val.length = 30752 ⦄ := by
  unfold Layout.describe
  step with slot_spec' s y h0 as ⟨k, hk⟩
  have lt : k.val < L.nonces.val.length := by rw [hk, sh.slots.1]; exact slot_lt h0 hy
  rw [vat _ k lt, bind_tc_ok]
  step as ⟨t, ht⟩
  have t1 : t.val < inSlotOf s.order.attempts.val s.slots.val k.val := by rw [ht, hk]; exact in_its_slot h0 hy
  have t2 := (inSlotOf_le (s := k.val) h0).trans h128
  step with described_spec as ⟨d, hd⟩
  step with lifts_at lt 0#usize (by simp) as ⟨v, hv⟩
  obtain ⟨l0, s0⟩ := sh.nonces _ lt 0 (by simp)
  obtain ⟨l1, s1⟩ := sh.nonces _ lt 1 (by simp)
  have r0 := rp.nonces _ lt 0 (by simp)
  have r1 := rp.nonces _ lt 1 (by simp)
  refine spec_bind (tell_part_spec W hh v.deref 0#usize t _ (by simp) (by simpa [hv] using r0) (by simp [hv, l0]) t1 t2 (by simp)) fun o ho => ?_
  step with lifts_at lt 1#usize (by simp) as ⟨v', hv'⟩
  have n0 := told_part_length (by simp) r0 t1 l0 s0
  have n1 := told_part_length (by simp) r1 t1 l1 s1
  have lo := congrArg List.length ho
  simp only [deref_val, hv, with_capacity_val, bytes_nil, List.nil_append, bytes_length, show (0#usize : Usize).val = 0 from rfl, n0] at lo ho
  refine spec_mono (tell_part_spec W hh v'.deref 1#usize t o (by simp) (by simpa [hv'] using r1) (by simp [hv', l1]) t1 t2 (by simp [lo])) fun r e => ?_
  have lr := congrArg List.length e
  simp only [deref_val, hv', bytes_length, List.length_append, show (1#usize : Usize).val = 1 from rfl, n1, lo] at lr e
  exact ⟨by rw [e, ho, description, ← hk, ← ht]; simp [List.range_succ], lr⟩

/-! ## Public terms -/
theorem shown_spec (W : Words64) (hh : Hears I x n h) (O : Opening) (y : Usize) (h0 : 0 < s.slots.val) (hy : y.val < s.order.attempts.val)
    (hr : ∃ r ∈ O.rows.val[slotOf s y.val]?, r.shown.val < n ∧
      (h.wide r.shown.val).length = 256 * inSlotOf s.order.attempts.val s.slots.val (slotOf s y.val)) :
    Opening.shown I O s x y ⦃ r => nats r.val = openedU h s O y.val ⦄ := by
  obtain ⟨r, e, r1, r2⟩ := hr
  have t1 : y.val / s.slots.val < inSlotOf s.order.attempts.val s.slots.val (slotOf s y.val) := in_its_slot h0 hy
  unfold Opening.shown openedU
  step with slot_spec' s y h0 as ⟨k, hk⟩
  rw [← hk] at e
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  rw [vat _ k lt, bind_tc_ok, ← hk, List.getElem?_eq_getElem lt, Option.elim_some]
  step with (hh _ r1).1 as ⟨v, hv⟩
  step with zeros_spec core.clone.CloneU32 0#u32 rfl 256#usize as ⟨o, ho⟩
  have lo : o.val.length = 256 := by rw [ho, List.length_replicate]
  unfold Opening.shown_loop
  refine spec_mono (set_loop (·.val) _ (fun i (u : U32) => u.val = (nats v.val)[256 * (y.val / s.slots.val) + i]! % 2 ^ 32) (fun _ => True) _ _ o (by simp)
    (by simp [lo]) trivial ?_ ?_) fun r ⟨l, _, p, _⟩ => ?_
  · rintro i it it' z - hi e lz - -
    have := v.property
    have : v.val.length = _ := hv ▸ r2
    simp only [Opening.shown_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    have lc : c.val < v.val.length := by scalar_tac
    simp only [sat v c lc, vmut z i (by rw [lz, lo]; simpa using hi), bind_tc_ok, uncurry_apply_pair, lift, spec_ok]
    exact ⟨_, _, rfl, alloc.vec.Vec.set_val_eq .., by rw [← ha, ← hb, ← hc, nats_at lc, UScalar.cast_val_eq]; rfl⟩
  · intro it it' o e
    simp only [Opening.shown_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
  · rw [← hv]
    exact map_of_get (l.trans lo) fun j hj => p j (by simp) (by simpa using hj)
theorem told_spec (W : Words64) (hh : Hears I x n h) (sh : Shaped s L) (rp : Replied s L n h) (y : Usize) (h0 : 0 < s.slots.val)
    (hy : y.val < s.order.kits.val) : Layout.told I L s x y ⦃ r => toldIn r = toldOf h s L y.val ⦄ := by
  unfold Layout.told toldOf
  step with slot_spec' s y h0 as ⟨k, hk⟩
  have lt : k.val < L.kits.val.length := by rw [hk, sh.slots.2]; exact slot_lt h0 hy
  have lk : k.val < L.kept.val.length := by have := congrArg List.length sh.kept; simp at this; omega
  have l128 : L.kept.val[k.val].val.length = 128 := by simpa [lt, lk] using congrArg (·[k.val]?) sh.kept
  obtain ⟨⟨r1, r2⟩, -, r3⟩ := rp.kits (L.kits.val[k.val], k.val) (by simp [List.mem_zipIdx_iff_getElem?])
  simp only [getElem!_pos L.kept.val k.val lk] at r1 r2 r3
  step as ⟨t, ht⟩
  have t1 : t.val < inSlotOf s.order.kits.val s.slots.val k.val := by rw [ht, hk]; exact in_its_slot h0 hy
  simp only [vat _ k lk, vat _ k lt, bind_tc_ok, ← hk, ← ht, getElem!_pos L.kept.val k.val lk, List.getElem?_eq_getElem lt, Option.elim_some]
  generalize hv : L.kept.val[k.val] = v at l128 r3
  refine spec_bind (Pₘ := fun (r : U128) => r.val = (v.val.mapIdx fun j u => (bit (h.bits u.val) t.val).toNat * 2 ^ j).sum) ?_ fun r hr => ?_
  · unfold Layout.told_loop
    refine index_loop _ (fun j (r : U128) => r.val = ((v.val.take j).mapIdx fun j u => (bit (h.bits u.val) t.val).toNat * 2 ^ j).sum ∧ r.val < 2 ^ j)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' z hj e ⟨z1, z2⟩
      have hj : j.val < v.val.length := by simpa using hj
      obtain ⟨u1, u2⟩ := r3 _ (List.getElem_mem hj)
      simp only [Layout.told_loop.body, e, bind_tc_ok, uncurry_apply_pair, vix, vat _ k lk, hv, vat v j hj]
      step with (hh _ u1).2 as ⟨w, hw⟩
      step as ⟨a, ha⟩
      rw [sat w a (by rw [hw]; omega), bind_tc_ok]
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      simp only [lift, bind_tc_ok]
      step as ⟨d, hd⟩
      have e1 : (UScalar.cast .U128 (c &&& 1#u64)).val = (bit (h.bits v.val[j.val].val) t.val).toNat := by
        rw [SeedEngine.Proof.bit_eq, ← SeedEngine.Proof.Gr.bit_val, ← hw, ← ha, ← hb, getElem!_pos w.val _ (by rw [hw]; omega), ← hc]
        simp
      have p : 2 ^ j.val < 2 ^ 128 := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have q := (bit (h.bits v.val[j.val].val) t.val).toNat_le
      have e2 : d.val = (bit (h.bits v.val[j.val].val) t.val).toNat * 2 ^ j.val := by
        rw [hd, e1, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; nlinarith)
      have e3 := Scalar.or_high z2 e2
      refine ⟨_, rfl, by rw [e3, z1, List.take_succ_eq_append_getElem hj, List.mapIdx_append]; simp [hj.le], by rw [e3, pow_succ]; nlinarith⟩
    · rintro it it' z e ⟨z1, -⟩
      simp only [Layout.told_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa using z1⟩
  · step with (hh _ r1).1 as ⟨w, hw⟩
    have lw : t.val < w.val.length := by rw [hw]; omega
    simp only [sat w t lw, bind_tc_ok, lift, spec_ok, toldIn, hr, ← hw, nats_at lw, UScalar.cast_val_eq]
    rfl

end Refine.FrazilRobust.Proof.Parts
