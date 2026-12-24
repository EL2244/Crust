import Refine.SeedEngineFirm.Proof.Vectors.Bytes
import Refine.SeedEngineFirm.Proof.Vectors.Factors
import Refine.SeedEngineFirm.Proof.Vectors.Scales
import Refine.SeedEngine.Proof.Bundle.Lay
/-! # Replies from the points of bits and residues -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
variable {P : Plan} {r : ℕ} {l : Load} {a : program.firm.Load}

theorem zip_more {R : Type} [CommRing R] {c : ℕ} (f : ℕ → R) (w : R) {y : List R} (h : y.length = c) :
    List.zipWith (· + ·) ((List.range c).map f) (y.map (w * ·)) = (List.range c).map fun i => f i + w * y.getD i 0 :=
  List.ext_getElem (by simp [h]) fun i _ b => by simp [List.getD_eq_getElem?_getD, show i < y.length by simpa [h] using b]
theorem combine_succ {m ring c d} {w : ℕ → Weights} {y : ℕ → Vec} {j : ℕ} (hr : LaneRing ring) (h : IsPoints m ring c d (y j)) :
    (combine ring c (range j) w y).add ((y j).scale (w j)) = combine ring c (range (j + 1)) w y := by
  rcases hr with rfl | rfl | rfl
  · obtain ⟨x, z, -, e, p⟩ := points_bit h
    simp only [combine, Finset.sum_range_succ, e, Vec.scale, Vec.add, Vec.ks]
    rw [zip_more _ _ (by simpa using congrArg List.length p.lanes)]
  · obtain ⟨x, -, e, p, -⟩ := points_residue h
    simp only [combine, Finset.sum_range_succ, e, Vec.scale, Vec.add, Vec.qs]
    rw [zip_more _ _ (by simpa using p)]
  · obtain ⟨x, -, e, p, -⟩ := points_short h
    simp only [combine, Finset.sum_range_succ, e, Vec.scale, Vec.add, Vec.ss]
    rw [zip_more _ _ (by simpa using p)]
theorem combine_zero {ring c} (w : ℕ → Weights) (y : ℕ → Vec) (hr : LaneRing ring) : combine ring c (range 0) w y = .zero ring c := by
  rcases hr with rfl | rfl | rfl <;> simp [combine, Vec.zero]
theorem sent_at {rel : store.Data → Vec → Prop} {sent : List store.Data} {y : List Vec} (h : List.Forall₂ rel sent y) {j : ℕ} (hj : j < y.length) :
    ∃ hj' : j < sent.length, rel sent[j] y[j]! := by
  rw [getElem!_pos y j hj]
  exact ⟨h.length_eq ▸ hj, List.forall₂_iff_get.1 h |>.2 j _ hj⟩
theorem sender_lt {U n j : ℕ} (hU : U < 2 ^ n) (hj : j ∈ listed U) : j < n := by
  by_contra c
  have := Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))
  rw [(mem_listed.1 hj).2] at this
  cases this

/-- The sum at slot s. -/
def sumAt (P : Plan) (l : Load) (y : List Vec) (s : ℕ) : Vec := combine l.ring l.count (range (listed l.senders).length)
  (fun i => if l.Plain then 1 else weightsAt P.terms l.senders (listed l.senders)[i]! s) (y[·]!)

theorem slot_sum_spec (W : Words64) (ht : Valid P.terms) (ha : IsLoad a l) (hr : LaneRing l.ring) (hc : l.count < cap)
    (hU : l.senders < 2 ^ P.terms.n.val) (sent : Slice store.Data) {y} (hl : y.length = (listed l.senders).length)
    (hy : List.Forall₂ (IsPoints (deg P) l.ring l.count) sent.val y) (s : Usize) (hs : s.val < P.terms.slots.val) :
    bundle.firm.slot_sum P.terms a sent s ⦃ d => IsPoints (deg P) l.ring l.count d (sumAt P l y s.val) ⦄ := by
  obtain ⟨f1, f2, f3, f4, -, f6⟩ := ha.fields
  unfold bundle.firm.slot_sum
  step with nought_spec W ht a hr f1 (by rw [f3]; rw [cap_eq] at hc; omega) as ⟨z, hz⟩
  step as ⟨list, e1⟩
  rw [f4] at e1
  have ll : list.val.length = y.length := by rw [hl, ← e1, nats_length]
  refine spec_bind (show _ ⦃ (b : Bool) => b = true ↔ l.Plain ⦄ from ?_) fun plain hp => ?_
  · unfold Load.Plain
    rw [← f6]
    cases a.carry <;> simp [carryOf]
  unfold bundle.firm.slot_sum_loop sumAt
  refine index_loop _ (fun j d => IsPoints (deg P) l.ring l.count d (combine l.ring l.count (range j)
    (fun i => if l.Plain then 1 else weightsAt P.terms l.senders (listed l.senders)[i]! s.val) (y[·]!))) _ _ _ _ (by simp)
    (by rw [show (0#usize : Usize).val = 0 from rfl, combine_zero _ _ hr, ← f3]; exact hz) ?_ ?_
  · intro j it it' d hj en g
    have hj : j.val < y.length := by simpa [ll] using hj
    obtain ⟨lt, p⟩ := sent_at hy hj
    simp only [bundle.firm.slot_sum_loop.body, en, bind_tc_ok, f1]
    refine spec_bind (show _ ⦃ (u : U32) => IsFactor (deg P) (classAt l.ring) u
      (if l.Plain then 1 else weightsAt P.terms l.senders (listed l.senders)[j.val]! s.val) ⦄ from ?_) fun u hu => ?_
    · split <;> rename_i c
      · rw [if_pos (hp.1 c)]; exact (spec_ok _).2 (factor_one (degree_of ht).1)
      · rw [if_neg fun e => c (hp.2 e)]
        step with cell_spec list j (by omega) as ⟨i, ei⟩
        have ei : i.val = (listed l.senders)[j.val]! := by rw [ei, ← e1, Residue.nats_get]
        have mem : i.val ∈ listed l.senders := by rw [ei, getElem!_pos _ _ (hl ▸ hj)]; exact List.getElem_mem _
        rw [← ei, ← f4]
        exact ((factors P.terms i 0#usize 0#usize a.senders ht (sender_lt hU mem) (by simp) (f4 ▸ hU)).2.2 s hs).2.2 _
          (by rcases hr with e | e | e <;> simp [e, classAt, classOf, classNo])
    step as ⟨x, ex⟩
    step with scales W P.terms l.ring l.count d x u _ _ _ ht hr hc g (ex ▸ p) hu as ⟨d', e⟩
    exact ⟨_, rfl, combine_succ (y := (y[·]!)) hr p ▸ e⟩
  · intro it it' d en g
    simp only [bundle.firm.slot_sum_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [vec_len_val, ll, hl] at g⟩

theorem reply_bits (W : Words64) {m : ℕ} (h8 : m ≤ 8) (x : alloc.vec.Vec U64) (w : Usize) {a count points : ℕ} (hp : points < 2 ^ 40)
    (hw : w.val = (points + 63) / 64) (hx : x.val.length = m * w.val) (room : a + count ≤ m * points)
    (parts : alloc.vec.Vec (Array Usize 4#usize)) (hr : Runs a count points parts.val) (words : alloc.vec.Vec U64)
    (h0 : words.val = List.replicate ((count + 63) / 64) 0#u64) :
    bundle.firm.reply_loop ⟨0#usize, parts.len⟩ (.Words x) parts words w ⦃ r => r.val.length = (count + 63) / 64 ∧
      ∀ j, bit r.val j = (decide (j < count) && bit x.val (64 * ((a + j) / points * w.val) + (a + j) % points)) ⦄ := by
  have M := umax W
  have b1 : m * points ≤ 8 * points := Nat.mul_le_mul_right _ h8
  have b2 : m * w.val ≤ 8 * w.val := Nat.mul_le_mul_right _ h8
  obtain ⟨d, d0, d1, hd⟩ := hr
  unfold bundle.firm.reply_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => v.val.length = (count + 63) / 64 ∧
    ∀ j, bit v.val j = (decide (j < d k) && bit x.val (64 * ((a + j) / points * w.val) + (a + j) % points))) _ _ _ _ (by simp)
    ⟨by simp [h0], fun j => by rw [bit_all_zero fun z hz => List.eq_of_mem_replicate (h0 ▸ hz)]; simp [d0]⟩ ?_ ?_
  · rintro k it it' v hk en ⟨g1, g2⟩
    have hk : k.val < parts.val.length := by simpa using hk
    obtain ⟨r1, r2, r3, r4⟩ := hd _ hk
    have pos : 0 < points := Nat.pos_of_ne_zero fun c => by rw [c] at room; omega
    have lt : (a + d k.val) / points < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have k2 : ((a + d k.val) / points + 1) * w.val ≤ m * w.val := Nat.mul_le_mul_right _ lt
    rw [Nat.add_mul, Nat.one_mul] at k2
    simp only [bundle.firm.reply_loop.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, store.Data.words]
    step as ⟨part, ep⟩
    rw [← ep] at r4
    step with part_at part 0#usize r4 (by simp) as ⟨b, eb⟩
    step with part_at part 1#usize r4 (by simp) as ⟨first, ef⟩
    step with part_at part 2#usize r4 (by simp) as ⟨from', er⟩
    step with part_at part 3#usize r4 (by simp) as ⟨len, el⟩
    have eb : b.val = (a + d k.val) / points := by simpa using eb
    have ef : first.val = (a + d k.val) % points := by simpa using ef
    have er : from'.val = d k.val := by simpa using er
    have el : len.val = d (k.val + 1) - d k.val := by simpa using el
    rw [← eb] at k2 lt
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with Usize.mul_spec (x := i2) (y := w) (by rw [e2, Nat.add_mul]; omega) as ⟨i3, e3⟩
    rw [e2, Nat.add_mul, Nat.one_mul] at e3
    have lx : x.deref.val.length = m * w.val := by rw [deref_val, hx]
    step as ⟨s2, e4, l4⟩
    have l4 : s2.val.length = w.val := by rw [e4, List.slice, List.length_take, List.length_drop]; omega
    have sv : v.slice.val = v.val := rfl
    refine spec_bind (copy_bits_spec W v.slice s2 from' first len (by rw [sv]; omega) (by omega) (by rw [sv]; omega) (by omega)
      fun b hb => by simp [sv, g2, er]) ?_
    rintro o ⟨lo, ho⟩
    refine (spec_ok _).2 ⟨_, rfl, by simpa [sv, g1] using lo, fun j => ?_⟩
    show bit o.val j = _
    rw [ho j, er, el, sv]
    split_ifs with c
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le c.1
      have e : a + (d k.val + t) = points * b.val + (first.val + t) := by rw [eb, ef, ← Nat.add_assoc, ← Nat.add_assoc, Nat.div_add_mod]
      have ht : first.val + t < points := by omega
      rw [e4, deref_val, bit_slice _ (by omega), e1, e, Nat.mul_add_div pos, Nat.mul_add_mod, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]
      simp [show d k.val + t < d (k.val + 1) by omega]
    · rw [g2]
      congr 1
      simp; omega
  · rintro it it' v en g
    simp only [bundle.firm.reply_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [vec_len_val, d1] at g⟩

theorem slice_map {α β : Type} [Inhabited α] (x : List α) (f : α → ℕ) (g : α → β) (v : β → ℕ) (z : β) {a c : ℕ} (h : a + c ≤ x.length)
    (e : ∀ u ∈ x, v (g u) = f u) : (x.slice a (a + c)).map f = ((List.range' a c).map ((x.map g).getD · z)).map v :=
  List.ext_getElem (by simp [List.slice]; omega) fun i _ b => by
    have : a + i < x.length := by simp at b; omega
    simp [List.slice, List.getD_eq_getElem?_getD, this, e]

theorem reply_spec (W : Words64) {m : ℕ} (hm : Degree m) (t : Step) (hs : Sized t) (hr : LaneRing t.ring) (d v) (at' points : Usize)
    (hp : points.val < cap) (hd : IsPoints m t.ring points.val d v)
    (room : at'.val + t.count.val ≤ if t.ring = .Bit then m * points.val else points.val) :
    bundle.firm.reply t d at' points ⦃ o => bytes o.val = encode m t.ring (unlaid m t.ring points.val at'.val t.count.val v) ⦄ := by
  have M := umax W
  have h8 := hm.bounds.2.1
  have hc := hs.count
  rw [cap_eq] at hp hc
  have b1 : m * points.val ≤ 8 * points.val := Nat.mul_le_mul_right _ h8
  unfold bundle.firm.reply
  step with size_spec W t hs as ⟨n, _⟩
  simp only [ringEq_eq, bind_tc_ok]
  rcases hr with c | c | c <;> rw [c] at hd room ⊢
  · obtain ⟨x, y, rfl, rfl, pl⟩ := points_bit hd
    rw [if_pos rfl] at room
    rw [if_pos (by simp)]
    step with runs_spec at' t.count points ((Nat.eq_zero_or_pos _).symm.imp_right fun c => by rw [c] at room; omega) (by omega) as ⟨parts, hr⟩
    step as ⟨i1, e1⟩
    step with fromElem_spec core.clone.CloneU64 0#u64 rfl i1 as ⟨words, h0⟩
    step as ⟨w, hw⟩
    have hw : w.val = (points.val + 63) / 64 := hw
    step with reply_bits W h8 x w (by omega) hw (hw ▸ pl.1) room parts hr words (by rw [h0, e1]; rfl) as ⟨o, g1, g2⟩
    refine spec_mono (put_bits_spec W _ o.deref t.count (by simp) (by rw [deref_val]; omega) (by omega)) fun z ez => ?_
    rw [ez, deref_val, le_bits g2, unlaid, encode, Vec.ks, List.range'_eq_map_range, List.map_map, List.map_map]
    refine congrArg (pack 1) (List.map_congr_left fun j hj => ?_)
    have hj := List.mem_range.1 hj
    have pos : 0 < points.val := Nat.pos_of_ne_zero fun c => by rw [c] at room; omega
    have := Nat.mod_lt (at'.val + j) pos
    simp only [Function.comp, Vec.ks]
    rw [pr_bitK hm, ← pl.lane_getD (by omega), coords_lane hm _ _ _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)), hw]
  · obtain ⟨x, rfl, rfl, h1, h2⟩ := points_residue hd
    rw [if_neg (by simp)] at room
    rw [if_neg (by simp), if_neg (by simp)]
    simp only [store.Data.residues, bind_tc_ok]
    step as ⟨i, ei⟩
    have lx : x.deref.val.length = points.val := by rw [deref_val, h1]
    step as ⟨s, es, ls⟩
    rw [deref_val, ei] at es
    refine spec_mono (put_values_spec W _ s 23#usize (by simp) (by scalar_tac) (by simp) fun z hz =>
      (h2 z (List.mem_of_mem_drop (List.mem_of_mem_take (es ▸ hz)))).trans (by simp [q])) fun o eo => ?_
    rw [eo, es]
    exact congrArg (pack 23) (slice_map x.val _ res ZMod.val 0 (by omega) fun z hz => ZMod.val_cast_of_lt (h2 z hz))
  · obtain ⟨x, rfl, rfl, h1, h2⟩ := points_short hd
    rw [if_neg (by simp)] at room
    rw [if_neg (by simp), if_pos (by simp)]
    simp only [store.Data.residues, bind_tc_ok]
    step as ⟨i, ei⟩
    have lx : x.deref.val.length = points.val := by rw [deref_val, h1]
    step as ⟨s, es, ls⟩
    rw [deref_val, ei] at es
    refine spec_mono (put_values_spec W _ s 10#usize (by simp) (by scalar_tac) (by simp) fun z hz =>
      (h2 z (List.mem_of_mem_drop (List.mem_of_mem_take (es ▸ hz)))).trans (by simp)) fun o eo => ?_
    rw [eo, es]
    exact congrArg (pack 10) (slice_map x.val _ resS ZMod.val 0 (by omega) fun z hz => ZMod.val_cast_of_lt (h2 z hz))

/-- Replies with the numbers of their places. -/
abbrev numbered (o : List (Usize × alloc.vec.Vec U8)) : List (ℕ × Bytes) := o.map fun e => (e.1.val, bytes e.2.val)
/-- A loop that appends the reply f e for each place e in slot s. -/
theorem reply_loop (steps : Slice (Usize × Usize × Usize)) (s : ℕ) (f : ℕ × ℕ × ℕ → Bytes) (out : alloc.vec.Vec (Usize × alloc.vec.Vec U8))
    (body : Span × alloc.vec.Vec (Usize × alloc.vec.Vec U8) → Result (ControlFlow (Span × alloc.vec.Vec (Usize × alloc.vec.Vec U8)) _))
    (hs : ∀ (i : Usize) it it' o (hi : i.val < steps.val.length), nextOf it = ok (some i, it') → o.val.length ≤ out.val.length + i.val →
      body (it, o) ⦃ r => ∃ o', r = .cont (it', o') ∧ if steps.val[i.val].2.1.val = s then ∃ b : alloc.vec.Vec U8,
        o'.val = o.val ++ [(steps.val[i.val].1, b)] ∧ bytes b.val = f ((triples steps.val)[i.val]'(by simpa using hi)) else o' = o ⦄)
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) ⦃ r => r = .done o ⦄) :
    loop body (⟨0#usize, steps.len⟩, out) ⦃ o => o.val.length ≤ out.val.length + steps.val.length ∧
      numbered o.val = numbered out.val ++ ((triples steps.val).filter (·.2.1 = s)).map fun e => (e.1, f e) ⦄ := by
  refine index_loop _ (fun k (o : alloc.vec.Vec (Usize × alloc.vec.Vec U8)) => o.val.length ≤ out.val.length + k ∧
    numbered o.val = numbered out.val ++ (((triples steps.val).take k).filter (·.2.1 = s)).map fun e => (e.1, f e)) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro i it it' o hi en ⟨g1, g2⟩
    have hi : i.val < steps.val.length := by simpa using hi
    refine spec_mono (hs i it it' o hi en g1) ?_
    rintro _ ⟨o', rfl, h⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.filter_append, List.map_append, ← List.append_assoc, ← g2,
      List.filter_singleton]
    split_ifs at h with c
    · obtain ⟨b, e, eb⟩ := h
      rw [triples_get _ hi] at eb
      rw [e, triples_get _ hi]
      exact ⟨by simp; omega, by simp [numbered, c, eb]⟩
    · rw [h, triples_get _ hi]
      exact ⟨by omega, by simp [c]⟩
  · rintro it it' o en g
    exact spec_mono (hd it it' o en) fun _ e => ⟨_, e, by rwa [List.take_of_length_le (by simp), Slice.len_val] at g⟩

end Refine.SeedEngineFirm.Proof.Vectors
