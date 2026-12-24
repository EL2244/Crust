import Refine.Pingo.Proof.Locks.BitSumsLanes
/-! # The sums of the bits of the own masks -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Bs
open Finset Sd

theorem counts_cast {s b} (fb : Fine s b) (l : ℕ) (hl : l < 4) (x : Bool) : (counts b l x : ℤ) = -live b l * x.toNat := by
  unfold counts
  rcases (fb l hl).2 with ⟨q, -⟩ | ⟨q, -⟩ <;> simp [q]

theorem gather (v : alloc.vec.Vec Lanes) (out : alloc.vec.Vec (Std.Array U16 13#usize)) (k i : Usize) (hk : k.val < out.val.length)
    (hi : i.val < 13) (hv : 13 * k.val + 13 ≤ v.val.length) (h0 : cell out.val k.val i.val = 0) :
    seeds.Seeds.bit_sums_loop1_loop0_loop0 ⟨0#usize, stream.LANES⟩ v out k i ⦃ r => r.val.length = out.val.length ∧ ∀ a, ∀ c < 13,
      cell r.val a c = if a = k.val ∧ c = i.val then (∑ l ∈ range 4, lv v.val (13 * k.val + i.val) l) % 2 ^ 16 else cell out.val a c ⦄ := by
  unfold seeds.Seeds.bit_sums_loop1_loop0_loop0
  have e4 := lanes_val
  have e13 := score_bits
  have top := v.property
  refine index_loop _ (fun n (y : alloc.vec.Vec (Std.Array U16 13#usize)) => y.val.length = out.val.length ∧ ∀ a, ∀ c < 13, cell y.val a c =
    if a = k.val ∧ c = i.val then (∑ l ∈ range n, lv v.val (13 * k.val + i.val) l) % 2 ^ 16 else cell out.val a c) _ _ _ _
    (by simp) ⟨rfl, fun a c _ => by
      split
      · rename_i q; rw [q.1, q.2, h0]; simp
      · rfl⟩ ?_ ?_
  · rintro l it it' y hl e ⟨h1, h2⟩
    rw [e4] at hl
    simp only [seeds.Seeds.bit_sums_loop1_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨x, hx⟩
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    have vq : q.val = 13 * k.val + i.val := by rw [hq, hp, e13]
    step as ⟨z, hz⟩
    step as ⟨w, hw⟩
    simp only [lift, bind_tc_ok]
    step as ⟨a2, back, ha2, hback⟩
    step as ⟨a3, ha3⟩
    refine ⟨_, rfl, by simp [hback, h1], fun b c hc => ?_⟩
    have vx : x.val = (∑ l ∈ range l.val, lv v.val (13 * k.val + i.val) l) % 2 ^ 16 := by
      have := h2 k.val i.val hi
      rw [if_pos ⟨rfl, rfl⟩] at this
      rw [hx, ha, unbang, unbang]; exact this
    have vw : w.val = lv v.val (13 * k.val + i.val) l.val := by rw [hw, hz, unbang, unbang, vq]; rfl
    rw [hback, cell, alloc.vec.Vec.set_val_eq, set_get _ _ _ _ (by omega)]
    by_cases c1 : b = k.val
    · rw [if_pos c1, ha3, Array.set_val_eq, set_get _ _ _ _ (by rw [a2.property]; exact hi)]
      by_cases c2 : c = i.val
      · rw [if_pos c2, if_pos ⟨c1, c2⟩, core.num.U16.wrapping_add_val_eq, UScalar.cast_val_eq, vx, vw, sum_range_succ]
        show (_ + _ % 2 ^ 16) % UScalar.size .U16 = _
        rw [show UScalar.size .U16 = 2 ^ 16 by simp [U16.size, U16.numBits]]
        omega
      · have := h2 b c hc
        rw [if_neg (fun q => c2 q.2)] at this
        rw [if_neg c2, if_neg (fun q => c2 q.2), ← this, ha2, unbang, c1]; rfl
    · have := h2 b c hc
      rw [if_neg (fun q => c1 q.1)] at this
      rw [if_neg c1, if_neg (fun q => c1 q.1), ← this]; rfl
  · rintro it it' y e h
    simp only [seeds.Seeds.bit_sums_loop1_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e4 ▸ h⟩

theorem gather_row (v : alloc.vec.Vec Lanes) (out : alloc.vec.Vec (Std.Array U16 13#usize)) (k : Usize) (hk : k.val < out.val.length)
    (hv : 13 * k.val + 13 ≤ v.val.length) (h0 : ∀ c < 13, cell out.val k.val c = 0) :
    seeds.Seeds.bit_sums_loop1_loop0 ⟨0#usize, params.SCORE_BITS⟩ v out k ⦃ r => r.val.length = out.val.length ∧ ∀ a, ∀ c < 13,
      cell r.val a c = if a = k.val then (∑ l ∈ range 4, lv v.val (13 * k.val + c) l) % 2 ^ 16 else cell out.val a c ⦄ := by
  unfold seeds.Seeds.bit_sums_loop1_loop0
  have e13 := score_bits
  refine index_loop _ (fun n (y : alloc.vec.Vec (Std.Array U16 13#usize)) => y.val.length = out.val.length ∧ ∀ a, ∀ c < 13, cell y.val a c =
    if a = k.val ∧ c < n then (∑ l ∈ range 4, lv v.val (13 * k.val + c) l) % 2 ^ 16 else cell out.val a c) _ _ _ _
    (by simp) ⟨rfl, fun a c _ => by simp⟩ ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    rw [e13] at hi
    simp only [seeds.Seeds.bit_sums_loop1_loop0.body, e, bind_tc_ok]
    step with gather v y k i (by omega) hi hv (by rw [h2 _ _ hi, if_neg (by omega), h0 _ hi]) as ⟨y', g1, g2⟩
    refine ⟨_, rfl, g1.trans h1, fun a c hc => ?_⟩
    rw [g2 a c hc, h2 a c hc]
    by_cases q : a = k.val ∧ c = i.val
    · rw [if_pos q, if_pos (by omega), q.2]
    · rw [if_neg q]; exact if_congr (by omega) rfl rfl
  · rintro it it' y e ⟨h1, h2⟩
    simp only [seeds.Seeds.bit_sums_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun a c hc => (h2 a c hc).trans (if_congr (by omega) rfl rfl)⟩

theorem gather_all (v : alloc.vec.Vec Lanes) (out : alloc.vec.Vec (Std.Array U16 13#usize)) (n : Usize) (hn : out.val.length = n.val)
    (hv : v.val.length = 13 * n.val) (h0 : ∀ a, ∀ c < 13, cell out.val a c = 0) :
    seeds.Seeds.bit_sums_loop1 ⟨0#usize, n⟩ v out ⦃ r => r.val.length = n.val ∧ ∀ a < n.val, ∀ c < 13,
      cell r.val a c = (∑ l ∈ range 4, lv v.val (13 * a + c) l) % 2 ^ 16 ⦄ := by
  unfold seeds.Seeds.bit_sums_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec (Std.Array U16 13#usize)) => y.val.length = n.val ∧ ∀ a, ∀ c < 13, cell y.val a c =
    if a < k then (∑ l ∈ range 4, lv v.val (13 * a + c) l) % 2 ^ 16 else 0) _ _ _ _ (by simp) ⟨hn, fun a c hc => by simp [h0 a c hc]⟩ ?_ ?_
  · rintro k it it' y hk e ⟨h1, h2⟩
    simp only [seeds.Seeds.bit_sums_loop1.body, e, bind_tc_ok]
    step with gather_row v y k (by omega) (by omega) (fun c hc => by rw [h2 _ _ hc, if_neg (by omega)]) as ⟨y', g1, g2⟩
    refine ⟨_, rfl, g1.trans h1, fun a c hc => ?_⟩
    rw [g2 a c hc, h2 a c hc]
    by_cases q : a = k.val
    · rw [if_pos q, if_pos (by omega), q]
    · rw [if_neg q]; exact if_congr (by omega) rfl rfl
  · rintro it it' y e ⟨h1, h2⟩
    simp only [seeds.Seeds.bit_sums_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun a ha c hc => (h2 a c hc).trans (if_pos ha)⟩

theorem zero_get {ty} (hd : (default : UScalar ty).val = 0) (N : Usize) (x : UScalar ty) (hx : x.val = 0) (n a l : ℕ) :
    (((List.replicate n (Array.repeat N x))[a]!).val[l]!).val = 0 := by
  have z : ∀ (m : ℕ) (x : UScalar ty), x.val = 0 → ((List.replicate m x)[l]!).val = 0 := fun m x hx => by
    by_cases q : l < m
    · rw [getElem!_pos _ _ (by simpa using q), List.getElem_replicate, hx]
    · rw [getElem!_neg _ _ (by simpa using q), hd]
  by_cases q : a < n
  · rw [getElem!_pos (List.replicate n _) a (by simpa using q), List.getElem_replicate, Array.repeat_val]; exact z _ _ hx
  · rw [getElem!_neg (List.replicate n _) a (by simpa using q)]; simp only [default] at hd; simpa [default] using hd
theorem bit_named : Named seeds.BIT "pingo/bit" := by
  unfold seeds.BIT
  exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem bitSum_lt {T f : ℕ} (hT : T ≤ 17) (j : Fin T) (b : Sets T f → Bool) : Coin.bitSum j b < 2 ^ 16 := by
  rw [Coin.bitSum, value_without]
  refine lt_of_le_of_lt (sum_le_card_nsmul _ _ 1 fun U _ => Bool.toNat_le _) ?_
  rw [smul_eq_mul, mul_one]
  refine lt_of_le_of_lt (card_le_card_of_injOn (t := powersetCard f (univ.erase j)) (·.1) (fun U hU => ?_) fun U _ V _ e => Subtype.ext e) ?_
  · exact mem_coe.2 (mem_powersetCard.2 ⟨subset_erase.2 ⟨subset_univ _, (mem_filter.1 (mem_coe.1 hU)).2⟩, U.2⟩)
  · rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    exact ((Nat.choose_le_choose f (show T - 1 ≤ 16 by omega)).trans (Nat.choose_le_middle f 16)).trans_lt (by decide)

theorem all_add (hx : Laws) (hw : Words64) {s p} (wf : Wf s) (bs : alloc.vec.Vec seeds.Batch) (hbs : Batched s p bs.val) (active slot n : Usize)
    (hs : slot.val < active.val) (ha : active.val ≤ 17) (hn : n.val ≤ 2 ^ 16) (room : seeds.Room) {t x c} (hr : Starts room.start t x)
    (hc : room.words.length = 17 * c + 1) (hc' : active.val * n.val ≤ 4 * (17 * c)) (v : alloc.vec.Vec Lanes) (hl : v.val.length = 13 * n.val)
    (hv : ∀ a, ∀ l < 4, lv v.val a l = 0) :
    seeds.Seeds.bit_sums_loop0 ⟨0#usize, bs.len⟩ s active slot n bs room v ⦃ y => y.val.length = 13 * n.val ∧ ∀ a < 13 * n.val,
      ((∑ l ∈ range 4, lv y.val a l : ℕ) : ℤ) = Sd.across bs.val fun i => (bitsOf (flowOf s t x i) (spot active.val slot.val a)).toNat ⦄ := by
  unfold seeds.Seeds.bit_sums_loop0
  refine index_loop _ (fun k (y : seeds.Room × alloc.vec.Vec Lanes) => Starts y.1.start t x ∧ y.1.words.length = 17 * c + 1 ∧
    y.2.val.length = 13 * n.val ∧ ∀ a, ((∑ l ∈ range 4, lv y.2.val a l : ℕ) : ℤ) = if a < 13 * n.val then
      Sd.across (bs.val.take k) fun i => (bitsOf (flowOf s t x i) (spot active.val slot.val a)).toNat else 0) _ _ _ _ (by simp)
    ⟨hr, hc, hl, fun a => by rw [sum_eq_zero fun l h => hv a l (mem_range.1 h)]; simp [Sd.across]⟩ ?_ ?_
  · rintro i it it' ⟨r, y⟩ hi e ⟨h1, h2, h3, h4⟩
    have hi : i.val < bs.val.length := by simpa using hi
    simp only [seeds.Seeds.bit_sums_loop0.body, e, bind_tc_ok] at *
    step as ⟨b, hb⟩
    have fb : Fine s b := hbs.1 b (hb ▸ List.getElem_mem hi)
    have tk : bs.val.take (i.val + 1) = bs.val.take i.val ++ [b] := by rw [hb, List.take_succ_eq_append_getElem hi]
    step with read_spec hx s wf b fb r h1 h2 as ⟨r1, a1, a2, a3⟩
    have small : ∀ a, ∀ l < 4, lv y.val a l < 2 ^ 63 := fun a l hl => by
      have one : lv y.val a l ≤ ∑ l ∈ range 4, lv y.val a l := single_le_sum (f := lv y.val a) (fun _ _ => Nat.zero_le _) (mem_range.2 hl)
      have cl := hbs.count_le wf i.val
      have le : (Sd.across (bs.val.take i.val) fun i => (bitsOf (flowOf s t x i) (spot active.val slot.val a)).toNat) ≤
          Sd.across (bs.val.take i.val) fun _ => |(1 : ℤ)| := by
        refine List.sum_le_sum fun u hu => sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_
          ((hbs.1 u (List.mem_of_mem_take hu)).pos l (mem_range.1 hl))
        show ((Bool.toNat _ : ℕ) : ℤ) ≤ |1|
        rw [abs_one]; exact_mod_cast Bool.toNat_le _
      have := h4 a
      split at this <;> omega
    step with batch_add hw bs i hi (hb ▸ fb) active slot n hs ha hn r1 a3 (by omega) hc' y h3 small as ⟨r2, y', g1, g2, g3⟩
    refine ⟨_, rfl, by rw [g1, a1]; exact h1, by rw [g1, a2, h2], g2.trans h3, fun a => ?_⟩
    rw [sum_congr rfl fun l hl => g3 a l (mem_range.1 hl), sum_add_distrib, Nat.cast_add, h4 a, tk, across_snoc, ← hb]
    split
    · rw [Nat.cast_sum]
      exact congrArg _ (sum_congr rfl fun l hl => counts_cast fb l (mem_range.1 hl) _)
    · simp
  · rintro it it' ⟨r, y⟩ e ⟨-, -, h3, h4⟩
    simp only [seeds.Seeds.bit_sums_loop0.body, e, bind_tc_ok] at *
    rw [List.take_of_length_le (by simp)] at h4
    exact (spec_ok _).2 ⟨_, rfl, h3, fun a ha => (h4 a).trans (if_pos ha)⟩

end Bs
open Finset Sd Bs

theorem bit_sums_spec (hx : Laws) (hw : Words64) {T f : ℕ} {π : Places T F} {s j} {g : Sets T f → ℕ} {σ} (h : IsSeeds π s j g σ)
    (x : Slice U8) (hi : x.length ≤ 95) (active slot n : Usize) (hs : slot.val < active.val) (ha : active.val ≤ 17) (hn : n.val ≤ 2 ^ 16) :
    seeds.Seeds.bit_sums s x active slot n ⦃ r => r.val.map (nats ·.val) = (List.range n.val).map fun k => List.ofFn fun l : Fin 13 =>
      Coin.bitSum j fun U => bitsOf (seeded "pingo/bit" (σ U) (g U) (bytes x.val)) (16 * (k * active.val + slot.val) + l) ⦄ := by
  obtain ⟨wf, ls, hl⟩ := h.listed
  have hT : T ≤ 17 := h.2.2.2.2.1
  have mx := hw.max
  have e13 := score_bits
  have b2 : active.val * n.val ≤ 17 * 2 ^ 16 := Nat.mul_le_mul ha hn
  unfold seeds.Seeds.bit_sums seeds.Room.bits
  step with batches_spec s wf 0#u32 as ⟨bs, hbs⟩
  step as ⟨m, hm⟩
  step as ⟨w, hw'⟩
  step with room_new_spec hw bit_named x hi w (by scalar_tac) as ⟨r, r1, r2⟩
  step as ⟨c, hc⟩
  step with alloc.vec.from_elem_spec _ _ c (clone_lanes _) as ⟨v, v1, v2⟩
  step with all_add hx hw wf bs hbs active slot n hs ha hn r r1 r2 (by scalar_tac) v (by rw [v1, List.length_replicate, hc, e13])
    (fun a l _ => by rw [lv, v1]; exact zero_get rfl _ _ rfl _ a l) as ⟨y, y1, y2⟩
  have cl : (core.clone.CloneArray 13#usize core.clone.CloneU16).clone (Array.repeat 13#usize 0#u16) = ok (Array.repeat 13#usize 0#u16) := by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU16 (Array.repeat 13#usize 0#u16) fun _ _ => rfl)
    exact e
  step with alloc.vec.from_elem_spec _ _ n cl as ⟨o, o1, o2⟩
  refine spec_mono (gather_all y o n (by rw [o1, List.length_replicate]) y1 fun a c hc => ?_) fun z ⟨z1, z2⟩ => ?_
  · rw [cell, o1]; exact zero_get rfl _ _ rfl _ a c
  · refine List.ext_getElem (by simp [z1]) fun k h1 h2 => ?_
    have hk : k < n.val := by simpa using h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    refine List.ext_getElem (by simp) fun i h3 h4 => ?_
    have hi : i < 13 := by simpa using h4
    have := z2 k hk i hi
    have sum := y2 (13 * k + i) (by omega)
    have pl := hl.plain (p := fun i => Sd.setOf s i &&& 0 = 0) (q := fun _ => False) (by simp) "pingo/bit" (bytes x.val) fun u =>
      (bitsOf u (spot active.val slot.val (13 * k + i))).toNat
    simp only [one_mul] at pl
    rw [hbs.2] at sum
    replace sum := sum.trans (by convert pl)
    rw [List.getElem_ofFn, ← Nat.mod_eq_of_lt (bitSum_lt hT j _), Coin.bitSum, value_without]
    rw [spot, show (13 * k + i) / 13 = k by omega, show (13 * k + i) % 13 = i by omega] at sum
    simp only [if_false] at sum
    rw [← Nat.cast_sum, Nat.cast_inj] at sum
    rw [← sum, ← this, cell, unbang, nats_bang _ _ (by simpa using hi), unbang, unbang]

end Refine.Pingo
