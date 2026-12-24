import Refine.SeedEngine.Proof.Draw.Room
import Refine.SeedEngine.Proof.Draw.Spread
/-! # Long regions of words -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

theorem take_loop_spec (b : Slice U8) {t : Tape} {p n : ℕ} (h : bytes b.val = read t (8 * p) (8 * n)) (sum : Slice U64) (e : Usize)
    (he : e.val = n) (hl : sum.val.length = n) :
    draw.Sum.Insts.Seed_engineExtSink.take_loop ⟨0#usize, e⟩ b sum ⦃ r => r.val.length = n ∧
      ∀ w < n, (r.val[w]!).val = (sum.val[w]!).val ^^^ wordAt t (p + w) ⦄ := by
  unfold draw.Sum.Insts.Seed_engineExtSink.take_loop
  refine index_loop _ (fun k r => r.val.length = n ∧ (∀ w < k, (r.val[w]!).val = (sum.val[w]!).val ^^^ wordAt t (p + w)) ∧
    ∀ w, k ≤ w → r.val[w]! = sum.val[w]!) _ _ _ sum (by simp) ⟨hl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, a, c⟩
    simp only [draw.Sum.Insts.Seed_engineExtSink.take_loop.body, e, bind_tc_ok]
    refine spec_bind (word_spec b h i (by omega)) fun u hu => ?_
    step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    step as ⟨s', hs⟩
    have hz' : z.val = (sum.val[i.val]!).val ^^^ wordAt t (p + i.val) := by
      rw [← c i.val le_rfl, getElem!_pos s.val _ (by omega), ← hv, ← hu, hz, UScalar.val_xor]
    refine ⟨_, rfl, by simp [hs, l], fun w hw => ?_, fun w hw => ?_⟩
    · by_cases d : w = i.val
      · subst d; rw [hs, ← hz']; simp_lists
      · rw [← a w (by omega), hs]; simp_lists
    · rw [← c w (by omega), hs]; simp_lists
  · rintro it it' s e ⟨l, a, -⟩
    simp only [draw.Sum.Insts.Seed_engineExtSink.take_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, l, he ▸ a⟩

/-- The sink adds the words of a stream to the sum. -/
theorem sum_keeps (W : Words64) (t : Tape) (first count room : ℕ) (hc : 2 * count ≤ room) (hb : count < 2 ^ 56) (x : ℕ → ℕ → K) :
    Keeps draw.Sum.Insts.Seed_engineExtSink t first count fun k (s : draw.Room) => RoomOk s room ∧
      ∀ w < room, bitsK (roomAt s w).val = x w + if w < 2 * k then bitsK (wordAt t (2 * first + w)) else 0 := by
  rintro s place b m h1 hm ⟨ho, hs⟩ hb
  have hlen : b.val.length = 16 * m := by simpa using congrArg List.length hb
  have big := umax W
  show draw.Sum.Insts.Seed_engineExtSink.take s place b ⦃ _ ⦄
  unfold draw.Sum.Insts.Seed_engineExtSink.take
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have hn : n.val = 2 * m := by rw [hn, Slice.len_val, Slice.length, hlen]; omega
  refine spec_bind (room_part_spec W s ho i n (by omega)) fun ⟨u, back⟩ ⟨g1, g2, g3⟩ => ?_
  refine spec_bind (take_loop_spec b (t := t) (p := 2 * (first + place.val)) (n := 2 * m)
    (by rw [hb]; congr 1 <;> omega) u _ (by rw [Slice.len_val, Slice.length, g1, hn]) (by rw [g1, hn])) fun r ⟨r1, r2⟩ => ?_
  obtain ⟨k1, k2⟩ := g3 r (by rw [r1, hn])
  refine (spec_ok _).2 ⟨k1, fun w hw => ?_⟩
  rw [k2 w hw]
  split_ifs with c d d
  · rw [r2 _ (by omega), g2 _ (by omega), bitsK_xor, show i.val + (w - i.val) = w by omega, hs w hw, if_neg (by omega), add_zero,
      show 2 * (first + place.val) + (w - i.val) = 2 * first + w by omega]
  · omega
  · rw [hs w hw, if_pos (by omega)]
  · rw [hs w hw, if_neg (by omega)]

theorem add_plane_spec (into src : Slice U64) (w : Usize) (h1 : into.val.length = w.val) (h2 : src.val.length = w.val) :
    draw.words_loop0_loop0_loop0_loop0 ⟨0#usize, w⟩ into src ⦃ r => r.val.length = w.val ∧
      ∀ t < w.val, r.val[t]! = into.val[t]! ^^^ src.val[t]! ⦄ := by
  unfold draw.words_loop0_loop0_loop0_loop0
  refine index_loop _ (fun k r => r.val.length = w.val ∧ (∀ t < k, r.val[t]! = into.val[t]! ^^^ src.val[t]!) ∧
    ∀ t, k ≤ t → r.val[t]! = into.val[t]!) _ _ _ into (by simp) ⟨h1, by simp, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, p, q⟩
    simp only [draw.words_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨z, hz⟩
    step as ⟨s', hs⟩
    have hz' : z = into.val[i.val]! ^^^ src.val[i.val]! := by
      rw [← q i.val le_rfl, getElem!_pos s.val _ (by omega), getElem!_pos src.val _ (by omega), ← hu, ← hv]
      exact UScalar.eq_of_val_eq hz
    refine ⟨_, rfl, by simp [hs, l], fun t ht => ?_, fun t ht => ?_⟩
    · by_cases c : t = i.val
      · subst c; rw [hs, ← hz']; simp_lists
      · rw [← p t (by omega), hs]; simp_lists
    · rw [← q t (by omega), hs]; simp_lists
  · rintro it it' s e ⟨l, p, -⟩
    simp only [draw.words_loop0_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, l, p⟩

/-- A write of one plane leaves the other planes. -/
theorem set_plane {room c : ℕ} {l r : List U64} (hl : c * room + room ≤ l.length) (hr : r.length = room) (e t : ℕ) (ht : t < room) :
    (l.setSlice! (c * room) r)[e * room + t]! = if e = c then r[t]! else l[e * room + t]! := by
  split
  · subst e
    rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  · rcases Nat.lt_or_gt_of_ne ‹_› with d | d
    · have := Nat.mul_le_mul_right room (Nat.succ_le_of_lt d)
      rw [Nat.succ_mul] at this
      rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
    · have := Nat.mul_le_mul_right room (Nat.succ_le_of_lt d)
      rw [Nat.succ_mul] at this
      rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]

/-- The sum joins each plane in which the weight changes. -/
theorem join_planes_spec (W : Words64) (held : Slice draw.Held) (room i next n : Usize) (run : alloc.vec.Vec U64) (sum : draw.Room)
    (hi : i.val < held.val.length) (hn : n.val ≤ 9) (hl : run.val.length = n.val * room.val) (ho : RoomOk sum room.val) :
    draw.words_loop0_loop0_loop0 ⟨0#usize, n⟩ held room run sum i next ⦃ run' (sum' : draw.Room) => run'.val.length = n.val * room.val ∧
      RoomOk sum' room.val ∧ (∀ w < room.val, roomAt sum' w = roomAt sum w) ∧ ∀ c < n.val, ∀ w < room.val,
        bitsK (run'.val[c * room.val + w]!).val = bitsK (run.val[c * room.val + w]!).val +
          bitK (((held.val[i.val]!).small.val ^^^ next.val).testBit c) • bitsK (roomAt sum w).val ⦄ := by
  unfold draw.words_loop0_loop0_loop0
  have big : n.val * room.val ≤ Usize.max := hl ▸ run.property
  refine index_loop _ (fun k (x : alloc.vec.Vec U64 × draw.Room) => x.1.val.length = n.val * room.val ∧ RoomOk x.2 room.val ∧
    (∀ w < room.val, roomAt x.2 w = roomAt sum w) ∧ ∀ c < n.val, ∀ w < room.val,
      bitsK (x.1.val[c * room.val + w]!).val = bitsK (run.val[c * room.val + w]!).val +
        if c < k then bitK (((held.val[i.val]!).small.val ^^^ next.val).testBit c) • bitsK (roomAt sum w).val else 0)
    _ _ _ (run, sum) (by simp) ⟨hl, ho, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro d it it' ⟨x, y⟩ hd e ⟨l, o, p, q⟩
    dsimp only at l o p q
    have hdw : (d.val + 1) * room.val ≤ n.val * room.val := Nat.mul_le_mul_right _ hd
    rw [Nat.add_mul, one_mul] at hdw
    have h64 : System.Platform.numBits = 64 := W
    simp only [draw.words_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (Residue.slice_at_spec held i hi) fun h hh => ?_
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have hbit : v = 1#usize ↔ ((held.val[i.val]!).small.val ^^^ next.val).testBit d.val = true := by
      rw [UScalar.eq_equiv, hv, UScalar.val_and, hu, hb, UScalar.val_xor, ha, ← hh, Nat.testBit, Nat.and_comm]; simp
    split
    · step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      have : i3.val * room.val = d.val * room.val + room.val := by rw [h3, Nat.add_mul, one_mul]
      step as ⟨i4, h4⟩
      step as ⟨into, back, g1, g2, g3⟩
      refine spec_bind (room_part_spec W y o 0#usize room (by simp)) fun ⟨src, back'⟩ ⟨s1, s2, s3⟩ => ?_
      have : into.val.length = room.val := by have : into.val.length = _ := g2; omega
      step with add_plane_spec as ⟨r, g6, g7⟩
      obtain ⟨k1, k2⟩ := s3 src s1
      have hs : (back r).val = x.val.setSlice! (d.val * room.val) r.val := by rw [g3, h2]; simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]
      refine ⟨(back r, back' src), rfl, by rw [hs, List.length_setSlice!, l], k1, fun w hw => ?_, fun c hc w hw => ?_⟩
      · rw [k2 w hw, if_pos (by simpa using hw), ← p w hw]; simpa using s2 w hw
      · dsimp only
        rw [hs, set_plane (l ▸ hdw) g6 c w hw]
        by_cases cd : c = d.val
        · subst cd
          have e1 : into.val[w]! = x.val[d.val * room.val + w]! := by
            rw [g1, h2, List.getElem!_slice _ _ _ _ (by omega)]
          have e2 : src.val[w]! = roomAt sum w := by rw [← p w hw]; simpa using s2 w hw
          rw [if_pos rfl, g7 w hw, UScalar.val_xor, bitsK_xor, e1, e2, q _ hc w hw, if_neg (by omega), if_pos (by omega), hbit.1 ‹_›]
          simp
        · rw [if_neg cd, q c hc w hw]
          exact congrArg _ (if_congr (by omega) rfl rfl)
    · refine (spec_ok _).2 ⟨(x, y), rfl, l, o, p, fun c hc w hw => ?_⟩
      have z : ((held.val[i.val]!).small.val ^^^ next.val).testBit d.val = false := by simpa using mt hbit.2 ‹_›
      dsimp only
      rw [q c hc w hw]
      by_cases cd : c = d.val
      · subst cd; rw [if_neg (by omega), if_pos (by omega), z]; simp
      · exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' ⟨x, y⟩ e ⟨l, o, p, q⟩
    simp only [draw.words_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l, o, p, fun c hc w hw => ?_⟩
    have := q c hc w hw
    rwa [if_pos hc] at this

/-- The weight of the held set number j, and 2^m after the last one. -/
def weightOf (m : ℕ) (held : List draw.Held) (j : ℕ) : ℕ := if j < held.length then (held[j]!).small.val else 2 ^ m

theorem telescope (β : ℕ → K) (Y : ℕ → ℕ → K) (i : ℕ) :
    ∑ j ∈ Finset.range i, (β j + β i) • Y j + (β i + β (i + 1)) • ∑ j ∈ Finset.range (i + 1), Y j =
      ∑ j ∈ Finset.range (i + 1), (β j + β (i + 1)) • Y j := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, smul_add, Finset.smul_sum, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_smul, show β j + β i + (β i + β (i + 1)) = β j + β (i + 1) by linear_combination CharTwo.add_self_eq_zero (β i)]

/-- One run of blocks from all held sets. -/
theorem run_words_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) (m : Usize) (hm : m.val ≤ 8) (reader : long.Reader) {form}
    (hr : Reads reader form) (streams : Slice (Array U8 64#usize)) (held : Slice draw.Held) (start room a b n : Usize)
    (run : alloc.vec.Vec U64) (sum : draw.Room) (hn : n.val = held.val.length)
    (hh : ∀ j < held.val.length, (held.val[j]!).at.val < streams.val.length) (hab : a.val ≤ b.val) (hb : start.val + b.val < 2 ^ 56)
    (hc : 2 * (b.val - a.val) ≤ room.val) (hl : run.val = List.replicate ((m.val + 1) * room.val) 0#u64) (ho : RoomOk sum room.val)
    (h0 : ∀ w < room.val, roomAt sum w = 0#u64) :
    draw.words_loop0_loop0 ⟨0#usize, n⟩ m reader streams start held room run sum a b ⦃ reader' run' (sum' : draw.Room) =>
      Reads reader' form ∧ run'.val.length = (m.val + 1) * room.val ∧ RoomOk sum' room.val ∧
      ∀ c ≤ m.val, ∀ w < 2 * (b.val - a.val), bitsK (run'.val[c * room.val + w]!).val = ∑ j ∈ Finset.range held.val.length,
        bitK (((held.val[j]!).small.val ^^^ 2 ^ m.val).testBit c) •
          bitsK (wordAt (longTape aes form (keyAt streams.val (held.val[j]!).at.val)) (2 * (start.val + a.val) + w)) ⦄ := by
  unfold draw.words_loop0_loop0
  have big := umax W
  have h64 : System.Platform.numBits = 64 := W
  set Y : ℕ → ℕ → ℕ → K := fun w j => if w < 2 * (b.val - a.val) then
    bitsK (wordAt (longTape aes form (keyAt streams.val (held.val[j]!).at.val)) (2 * (start.val + a.val) + w)) else 0 with hY
  set β : ℕ → ℕ → K := fun c j => bitK ((weightOf m.val held.val j).testBit c) with hβ
  refine index_loop _ (fun k (x : long.Reader × alloc.vec.Vec U64 × draw.Room) => Reads x.1 form ∧
    x.2.1.val.length = (m.val + 1) * room.val ∧ RoomOk x.2.2 room.val ∧
    (∀ w < room.val, bitsK (roomAt x.2.2 w).val = ∑ j ∈ Finset.range k, Y w j) ∧ ∀ c ≤ m.val, ∀ w < room.val,
      bitsK (x.2.1.val[c * room.val + w]!).val = ∑ j ∈ Finset.range k, (β c j + β c k) • Y w j)
    _ _ _ (reader, run, sum) (by simp) ⟨hr, by simp [hl], ho, fun w hw => by simp [h0 w hw], fun c _ w _ => ?_⟩ ?_ ?_
  · rw [show (reader, run, sum).2.1.val = _ from hl, Residue.replicate_zero rfl]; simp
  · rintro i it it' ⟨x, y, z⟩ hi e ⟨r1, l, o, p, q⟩
    dsimp only at r1 l o p q
    have hi' : i.val < held.val.length := hn ▸ hi
    have hmax := held.property
    simp only [draw.words_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (Residue.slice_at_spec held i hi') fun h eh => ?_
    refine spec_bind (Residue.slice_at_spec streams h.at (eh ▸ hh _ hi')) fun key ek => ?_
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    refine spec_bind (pour_spec W A r1 key i2 i3 (I := fun k (s : draw.Room) => RoomOk s room.val ∧ ∀ w < room.val,
      bitsK (roomAt s w).val = bitsK (roomAt z w).val + if w < 2 * k then
        bitsK (wordAt (longTape aes form (bytes key.val)) (2 * i2.val + w)) else 0) z (by omega) ⟨o, by simp⟩ _
      (sum_keeps W _ _ _ _ (by omega) (by omega) _)) fun ⟨x1, z1⟩ ⟨r2, o1, p1⟩ => ?_
    have p2 : ∀ w < room.val, bitsK (roomAt z1 w).val = ∑ j ∈ Finset.range (i.val + 1), Y w j := fun w hw => by
      rw [p1 w hw, p w hw, Finset.sum_range_succ, hY, h2, h3, ek, eh]; rfl
    step as ⟨i4, h4⟩
    have nx : (if i4 < Slice.len held then (do
        let i6 ← i + 1#usize
        let h1 ← Slice.index_usize held i6
        ok (UScalar.cast .Usize h1.small)) else 1#usize <<< m) ⦃ t => t.val = weightOf m.val held.val (i.val + 1) ⦄ := by
      split
      · rename_i c
        have c : i.val + 1 < held.val.length := by rw [← h4]; exact c
        step as ⟨i6, h6⟩
        refine spec_bind (Residue.slice_at_spec held i6 (by omega)) fun h1 e1 => ?_
        rw [spec_ok, weightOf, if_pos c, e1, h6]; simp
      · rename_i c
        have c : ¬ i.val + 1 < held.val.length := by rw [← h4]; exact c
        step as ⟨t, ht⟩
        have : 2 ^ m.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hm
        rw [weightOf, if_neg c, ht, Nat.one_shiftLeft]
        exact Nat.mod_eq_of_lt (by simp only [Usize.size, Usize.numBits, UScalarTy.numBits, h64]; omega)
    refine spec_bind nx fun t ht => ?_
    step as ⟨i6, h6⟩
    refine spec_bind (join_planes_spec W held room i t i6 y z1 hi' (by omega) (by rw [l, h6]) o1) fun ⟨y1, z2⟩ ⟨l2, o2, p3, q2⟩ => ?_
    refine (spec_ok _).2 ⟨(x1, y1, z2), rfl, r2, h6 ▸ l2, o2, fun w hw => by rw [show roomAt (x1, y1, z2).2.2 w = _ from p3 w hw, p2 w hw],
      fun c hc w hw => ?_⟩
    dsimp only
    rw [q2 c (by omega) w hw, q c hc w hw, p2 w hw, ← telescope (β c) (Y w), Nat.testBit_xor, bitK_xor, ht, hβ]
    simp only [weightOf, if_pos hi']
  · rintro it it' ⟨x, y, z⟩ e ⟨r1, l, o, p, q⟩
    simp only [draw.words_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, r1, l, o, fun c hc w hw => ?_⟩
    rw [show bitsK (y.val[c * room.val + w]!).val = _ from q c hc w (by omega), hn]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [hβ, hY, weightOf, if_pos hw, if_pos (Finset.mem_range.1 hj), lt_irrefl, if_false, Nat.testBit_xor, bitK_xor]

theorem xor_top {a m : ℕ} (h : a < 2 ^ m) : a ^^^ 2 ^ m = a + 2 ^ m := Nat.eq_of_testBit_eq fun i => by
  rw [← Nat.or_two_pow_eq_add_of_lt h, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases c : m = i
  · subst c; simp [Nat.testBit_lt_two_pow h]
  · simp [c]
theorem fill_zero (s : Slice U64) : core.slice.Slice.fill core.clone.CloneU64 s 0#u64 ⦃ r => r.val = List.replicate s.val.length 0#u64 ⦄ :=
  spec_mono (core.slice.Slice.fill.spec core.clone.CloneU64 s 0#u64 ((spec_ok _).2 rfl)) fun _ h => h.2
theorem wipe_words (v : alloc.vec.Vec U64) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := by
  unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (Reader.wipe_each _ (fun _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial

theorem fill_words_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) [Fact (Aligns X)] (m : Usize) (hm : m.val ≤ 8) (reader : long.Reader) {form}
    (hr : Reads reader form) (streams : Slice (Array U8 64#usize)) (G : Region) (held : Slice draw.Held) (parts : Slice (draw.Part U64))
    {S U e y own l} (hl : Lists S U e y held.val) (hS : ∀ i ∈ S, i < streams.val.length ∧ e i < 2 ^ m.val)
    (hc : G.start.val < 2 ^ 50 ∧ G.len.val < cap)
    (h : Spread m.val own G.len.val (WordSum m.val S e (fun i => longTape aes form (keyAt streams.val i)) (2 * G.start.val)) l 0 0 parts.val) :
    draw.words m reader streams G held parts ⦃ reader' parts' => Reads reader' form ∧ ∃ upto next, G.len.val ≤ upto ∧
      Spread m.val own G.len.val (WordSum m.val S e (fun i => longTape aes form (keyAt streams.val i)) (2 * G.start.val))
        l upto next parts'.val ⦄ := by
  unfold draw.words
  have big := umax W
  rw [cap_eq] at hc
  have hmem : ∀ j < held.val.length, held.val[j]! ∈ held.val := fun j hj => by
    rw [getElem!_pos held.val j hj]; exact List.getElem_mem hj
  step as ⟨blocks, hb⟩
  refine spec_bind (chunk_spec hr false) fun chunk hk => ?_
  obtain ⟨k1, k2⟩ : 0 < chunk.val ∧ chunk.val ≤ 2176 := by rw [hk]; cases form <;> simp [chunkOf]
  clear hk
  step as ⟨i, hi⟩
  have rm : (if G.len < i then 2#usize * blocks else 2#usize * chunk) ⦃ r => r.val ≤ 4352 ∧
      ∀ n, n ≤ blocks.val → n ≤ chunk.val → 2 * n ≤ r.val ⦄ := by
    split
    · rename_i c
      have c : G.len.val < i.val := c
      step as ⟨r, hr⟩
      exact ⟨by omega, fun n _ _ => by omega⟩
    · step as ⟨r, hr⟩
      exact ⟨by omega, fun n _ _ => by omega⟩
  refine spec_bind rm fun room ⟨m1, m2⟩ => ?_
  step as ⟨i1, h1⟩
  have hmul : (m.val + 1) * room.val ≤ 9 * 4352 := Nat.mul_le_mul (by omega) m1
  step as ⟨i2, h2⟩
  refine spec_bind (fromElem_spec _ _ rfl i2) fun run hrun => ?_
  refine spec_bind (room_new_spec W A room (by omega)) fun sum ⟨o, _⟩ => ?_
  have main : draw.words_loop0 m reader streams G.stream G.family G.unit G.slot G.also G.name G.copy G.apart G.len G.start held parts blocks
      chunk room run sum 0#usize 0#usize ⦃ reader' parts' _ => Reads reader' form ∧ ∃ upto next, G.len.val ≤ upto ∧
      Spread m.val own G.len.val (WordSum m.val S e (fun i => longTape aes form (keyAt streams.val i)) (2 * G.start.val))
        l upto next parts'.val ⦄ := by
    unfold draw.words_loop0
    refine loop.spec_decr_nat (fun x => blocks.val - x.2.2.2.2.1.val) (fun x => Reads x.1 form ∧ x.2.2.2.2.1.val ≤ blocks.val ∧
      x.2.2.1.val.length = (m.val + 1) * room.val ∧ RoomOk x.2.2.2.1 room.val ∧
      Spread m.val own G.len.val (WordSum m.val S e (fun i => longTape aes form (keyAt streams.val i)) (2 * G.start.val))
        l (2 * x.2.2.2.2.1.val) x.2.2.2.2.2.val x.2.1.val) _ _ _ ?_ ⟨hr, by simp, by simp [hrun, h2, h1], o, h⟩
    rintro ⟨x, ps, y, z, a, next⟩ ⟨r1, ha, ly, oz, sp⟩
    dsimp only at r1 ha ly oz sp
    simp only [draw.words_loop0.body]
    split
    · rename_i c
      have c : a.val < blocks.val := c
      refine spec_bind (run_end_spec W chunk G a blocks (by omega) (by omega) (by omega) c) fun b ⟨b1, b2, b3⟩ => ?_
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      refine spec_bind (fill_zero _) fun s1 e1 => ?_
      refine spec_bind (fill_zero _) fun s3 e3 => ?_
      have e1 : s1.val = List.replicate (room.val + 8) 0#u64 := by rw [e1, ← oz.2]; rfl
      have e3 : s3.val = List.replicate ((m.val + 1) * room.val) 0#u64 := by rw [e3, ← ly]; rfl
      have hroom := m2 (b.val - a.val) (by omega) b3
      refine spec_bind (run_words_spec W A m hm x r1 streams held G.start room a b (Slice.len held) ⟨s3⟩ { z with words := ⟨s1⟩ } (by simp)
        (fun j hj => (hS _ (hl.mem (hmem j hj))).1) (by omega) (by omega) hroom e3 ⟨oz.1, by simp [e1]⟩ fun w hw => ?_)
        fun ⟨x1, y1, z1⟩ ⟨r2, l2, o2, q⟩ => ?_
      · have := oz.1
        simp only [roomAt, vec_mk_val, e1]
        rw [getElem!_pos (List.replicate _ _) _ (by simp; omega), List.getElem_replicate]
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      refine spec_bind (spread_spec W core.marker.CopyU64 ps next (alloc.vec.Vec.deref y1) m room i4 i6 (h4 ▸ sp :) (by omega)
        (by omega) (by simp [l2]) (by simp only [deref_val, l2]; omega) hm (by omega) fun c hc _ t ht _ => ?_) fun ⟨next1, ps1⟩ sp1 => ?_
      · rw [WordSum, deref_val, q c hc t (by omega), hl.sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := hmem j (Finset.mem_range.1 hj)
        rw [← (hl.each _ hj).2.1, show 2 * G.start.val + (i4.val + t) = 2 * (G.start.val + a.val) + t by omega]
        congr 3
        have lt := (hS _ (hl.mem hj)).2
        rw [← (hl.each _ hj).2.1] at lt
        exact xor_top lt
      · refine (spec_ok _).2 ⟨r2, b2, l2, o2, ?_, by dsimp only; omega⟩
        rwa [show i4.val + i6.val = 2 * b.val by omega] at sp1
    · rename_i c
      have c : ¬ a.val < blocks.val := c
      exact (spec_ok _).2 ⟨r1, _, _, by omega, sp⟩
  refine spec_bind main fun ⟨x, ps, y⟩ hx => ?_
  exact spec_bind (wipe_words y) fun _ _ => (spec_ok _).2 hx

end Refine.SeedEngine.Batch.Proof.Draw
