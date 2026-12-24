import Refine.RimeEarned.Proof.Steer.Tables
/-! # The screen on one offset -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

namespace Steer
/-- The score at a place whose phases sum to v. -/
def spot (ρ : Row) (v : ℕ) : ℕ := min ((((Int.bmod v 65536).natAbs + 32768 / ρ.L) * ρ.L / 65536 - ρ.d0) ^ 3) ρ.cap
theorem spot_le (ρ : Row) (v : ℕ) : spot ρ v ≤ ρ.cap := min_le_right _ _
theorem spot_mod (ρ : Row) (v : ℕ) : spot ρ (v % 65536) = spot ρ v := by
  have : Int.bmod ((v % 65536 : ℕ) : ℤ) 65536 = Int.bmod v 65536 := by simp only [Int.bmod_def]; split_ifs <;> omega
  rw [spot, this, spot]
theorem s16 : UScalar.size .U16 = 65536 := by simp [U16.size, U16.numBits]
theorem s32 : UScalar.size .U32 = 2 ^ 32 := by simp [U32.size, U32.numBits]
theorem u16_mk (n : ℕ) : (⟨BitVec.ofNat 16 n⟩ : U16).val = n % 65536 := BitVec.toNat_ofNat n 16
theorem get_set {T : Type} [Inhabited T] (l : List T) (i j : ℕ) (z : T) (hi : i < l.length) :
    (l.set i z)[j]! = if j = i then z else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD]
  split_ifs with c
  · rw [c, List.getElem?_set_self hi]; rfl
  · rw [List.getElem?_set_ne (Ne.symm c)]
/-- The words that row_score makes of the row. -/
structure Words (ρ : Row) (l : U32) (half d0 cap : U16) : Prop where
  (l : l.val = ρ.L) (half : half.val = 32768 / ρ.L) (d0 : d0.val = ρ.d0) (cap : cap.val = ρ.cap) (L : 16 ≤ ρ.L ∧ ρ.L ≤ 44)
  (small : ρ.cap < 2 ^ 10)
theorem spot_word {l half d0 cap} (W : Words ρ l half d0 cap) (v : U16) (k : U32)
    (hk : k.val = (core.num.U32.wrapping_mul (core.convert.num.FromU32U16.from (core.num.U16.wrapping_add
      ⟨BitVec.ofNat 16 (UScalar.hcast .I16 v).val.natAbs⟩ half)) l).val >>> 16) :
    let t := core.num.U16.saturating_sub (UScalar.cast .U16 k) d0
    (core.cmp.impls.OrdU16.min (core.num.U16.wrapping_mul (core.num.U16.wrapping_mul t t) t) cap).val = spot ρ v.val := by
  intro t
  have hv : v.val < 65536 := v.hBounds
  have hL := W.L
  have size : (UScalar.hcast .I16 v).val = Int.bmod v.val 65536 := by rw [UScalar.hcast_val_eq]; rfl
  have z : (Int.bmod v.val 65536).natAbs ≤ 32768 := by simp only [Int.bmod_def]; split_ifs <;> omega
  have hh : 32768 / ρ.L ≤ 2048 := (Nat.div_le_div_left hL.1 (by norm_num)).trans (by norm_num)
  generalize hz : (Int.bmod v.val 65536).natAbs = n at z
  have m : (n + 32768 / ρ.L) * ρ.L ≤ 34816 * 44 := Nat.mul_le_mul (by omega) hL.2
  rw [core.num.U32.wrapping_mul_val_eq, from32, core.num.U16.wrapping_add_val_eq, u16_mk, size, hz, s16, s32, W.half, W.l,
    Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (a := n + _) (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow] at hk
  have k22 : k.val ≤ 23 := by omega
  have ht : t.val = k.val - ρ.d0 := by
    show (BitVec.ofNat 16 _).toNat = _
    have := cast16' k (by omega)
    rw [BitVec.toNat_ofNat, this, W.d0]; omega
  have t22 : t.val ≤ 23 := by omega
  have t2 : t.val * t.val ≤ 23 * 23 := Nat.mul_le_mul t22 t22
  have t3 : t.val * t.val * t.val ≤ 23 * 23 * 23 := Nat.mul_le_mul t2 t22
  have cube : (core.num.U16.wrapping_mul (core.num.U16.wrapping_mul t t) t).val = t.val ^ 3 := by
    rw [core.num.U16.wrapping_mul_val_eq, core.num.U16.wrapping_mul_val_eq, s16, Nat.mod_eq_of_lt (a := t.val * t.val) (by omega),
      Nat.mod_eq_of_lt (by omega)]; ring
  rw [spot, hz, show (65536 : ℕ) = 2 ^ 16 from rfl, ← hk, ← ht, ← cube, ← W.cap]
  simp only [core.cmp.impls.OrdU16.min]
  split <;> rename_i c <;> simp only [nums] at c <;> omega
theorem lane_spec {l half d0 cap} (W : Words ρ l half d0 cap) (u t : Slice U16) (hu : u.val.length = 256) (ht : t.val.length = 256)
    (lanes : Array U16 16#usize) (a : Usize) (ha : a.val < 16) (h0 : ∀ b < 16, (lanes.val[b]!).val ≤ a.val * 1024) :
    steer.row_score_loop0_loop0 ⟨0#usize, 16#usize⟩ u t l half d0 cap lanes a ⦃ r => ∀ b < 16, (r.val[b]!).val =
      (lanes.val[b]!).val + spot ρ ((u.val[16 * a.val + b]!).val + (t.val[16 * a.val + b]!).val) ⦄ := by
  unfold steer.row_score_loop0_loop0
  refine spec_mono (fill_loop _ (fun b (z : U16) => z.val = (lanes.val[b]!).val +
    spot ρ ((u.val[16 * a.val + b]!).val + (t.val[16 * a.val + b]!).val)) _ _ lanes (by simp) (by simp) ?_ ?_) fun r h b hb => h.1 b (by simp) hb
  · intro b it it' y _ hb e _ rest
    have hb : b.val < 16 := hb
    have hy := rest b.val (.inr le_rfl)
    have ly : y.val.length = 16 := y.property
    simp only [steer.row_score_loop0_loop0.body, e, bind_tc_ok, lift, core.num.I16.unsigned_abs]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨k, ek⟩
    step as ⟨old, eo⟩
    step as ⟨mn, em⟩
    step as ⟨y', ey⟩
    refine ⟨_, ?_, by rw [ey]⟩
    have w := spot_word W _ k ek
    have a2 : i2 = u.val[16 * a.val + b.val]! := by rw [e2, getElem!_pos u.val _ (by omega)]; simp only [e1, ei]
    have a5 : i5 = t.val[16 * a.val + b.val]! := by rw [e5, getElem!_pos t.val _ (by omega)]; simp only [e4, e3]
    have ao : old = lanes.val[b.val]! := by rw [eo, ← hy, getElem!_pos y.val _ (by omega)]
    have := h0 _ hb
    have := spot_le ρ (i2.val + i5.val)
    have := W.small
    rw [core.num.U16.wrapping_add_val_eq, s16, spot_mod] at w
    rw [core.num.U16.wrapping_add_val_eq, s16, em, w, ← a2, ← a5, ao]
    omega
  · intro it it' y e
    simp [steer.row_score_loop0_loop0.body, e]
theorem sum_grid (f : ℕ → ℕ) (m n : ℕ) : ∑ i ∈ range (n * m), f i = ∑ a ∈ range m, ∑ b ∈ range n, f (n * a + b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
theorem lanes_spec {l half d0 cap} (W : Words ρ l half d0 cap) (u t : Slice U16) (hu : u.val.length = 256) (ht : t.val.length = 256) :
    steer.row_score_loop0 ⟨0#usize, 16#usize⟩ u t l half d0 cap (Array.repeat 16#usize 0#u16) ⦃ r => ∀ b < 16, (r.val[b]!).val ≤ 16 * 1024 ∧
      (r.val[b]!).val = ∑ a ∈ range 16, spot ρ ((u.val[16 * a + b]!).val + (t.val[16 * a + b]!).val) ⦄ := by
  unfold steer.row_score_loop0
  refine index_loop _ (fun k (r : Array U16 16#usize) => ∀ b < 16, (r.val[b]!).val ≤ k * 1024 ∧
    (r.val[b]!).val = ∑ a ∈ range k, spot ρ ((u.val[16 * a + b]!).val + (t.val[16 * a + b]!).val)) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro b hb
    have : (Array.repeat 16#usize 0#u16).val[b]! = 0#u16 := by
      rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (by simpa using hb)]; rfl
    rw [this]; exact ⟨Nat.zero_le _, rfl⟩
  · intro a it it' y ha e h
    simp only [steer.row_score_loop0.body, e, bind_tc_ok]
    step with lane_spec W u t hu ht y a ha (fun b hb => (h b hb).1) as ⟨y', ey⟩
    refine ⟨_, rfl, fun b hb => ?_⟩
    have := spot_le ρ ((u.val[16 * a.val + b]!).val + (t.val[16 * a.val + b]!).val)
    have := W.small
    have := (h b hb).1
    exact ⟨by rw [ey b hb]; omega, by rw [ey b hb, (h b hb).2, Finset.sum_range_succ]⟩
  · intro it it' y e h
    simp only [steer.row_score_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem total_spec (lanes : Array U16 16#usize) :
    steer.row_score_loop1 ⟨0#usize, 16#usize⟩ lanes 0#u32 ⦃ r => r.val = ∑ b ∈ range 16, (lanes.val[b]!).val ⦄ := by
  unfold steer.row_score_loop1
  refine index_loop _ (fun k (s : U32) => s.val ≤ k * 65536 ∧ s.val = ∑ b ∈ range k, (lanes.val[b]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro b it it' s hb e ⟨h1, h2⟩
    have hb : b.val < 16 := hb
    have ly : lanes.val.length = 16 := lanes.property
    simp only [steer.row_score_loop1.body, e, bind_tc_ok, lift]
    step as ⟨i, ei⟩
    have hi : i = lanes.val[b.val]! := by rw [ei, getElem!_pos lanes.val _ (by omega)]
    have : i.val < 65536 := i.hBounds
    refine ⟨_, rfl, ?_⟩
    rw [core.num.U32.wrapping_add_val_eq, s32, from32, Finset.sum_range_succ, ← h2, ← hi]
    omega
  · rintro it it' s e ⟨-, h⟩
    simp only [steer.row_score_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem get_take {T : Type} [Inhabited T] (l : List T) {n i : ℕ} (h : i < n) : (l.take n)[i]! = l[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt h]
theorem get_drop {T : Type} [Inhabited T] (l : List T) (n i : ℕ) : (l.drop n)[i]! = l[n + i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
theorem row_score_spec (h : IsRow x ρ) (u t : Slice U16) (hu : 256 ≤ u.val.length) (ht : 256 ≤ t.val.length) :
    steer.row_score x u t ⦃ r => r.val = ∑ i ∈ range 256, spot ρ ((u.val[i]!).val + (t.val[i]!).val) ⦄ := by
  obtain ⟨hc, hd, -⟩ := rows_scores ρ h.1
  have hL := (h.sizes).L
  have hl := h.l
  unfold steer.row_score
  step as ⟨u1, eu, lu⟩
  step as ⟨t1, et, lt⟩
  simp only [lift, bind_tc_ok]
  step as ⟨i, ei⟩
  have hh : 32768 / ρ.L ≤ 32768 := Nat.div_le_self _ _
  have W : Words ρ (x.l &&& 255#u32) (UScalar.cast .U16 i) (UScalar.cast .U16 x.d0) (UScalar.cast .U16 x.cap) :=
    ⟨by rw [Scalar.and_low (k := 8) rfl, hl]; omega, by rw [cast16' _ (by rw [ei, hl]; omega), ei, hl],
      by rw [cast16' _ (by rw [h.d0]; omega), h.d0], by rw [cast16' _ (by rw [h.cap]; omega), h.cap], ⟨by omega, by omega⟩, hc⟩
  step with lanes_spec W u1 t1 (by simpa using lu) (by simpa using lt) as ⟨y, ey⟩
  refine spec_mono (total_spec y) fun r hr => ?_
  rw [hr, show 256 = 16 * 16 from rfl, sum_grid, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb := Finset.mem_range.1 hb
  rw [(ey b hb).2]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha := Finset.mem_range.1 ha
  rw [eu, et, List.slice, List.slice, List.drop_zero, List.drop_zero, get_take _ (by simp; omega), get_take _ (by simp; omega)]
theorem rows_le (ρ : Row) (f : ℕ → ℕ) (n : ℕ) : ∑ i ∈ range n, spot ρ (f i) ≤ n * ρ.cap :=
  (Finset.sum_le_card_nsmul _ _ _ fun _ _ => spot_le ρ _).trans (by simp)
/-- The score at place p, where u holds the phases before the image is turned. -/
def turned (ρ : Row) (s : steer.Steering) (u : List U16) (e p : ℕ) : ℕ :=
  spot ρ ((u[p]!).val + ((s.first.val[p / 256]!).val[512 - e + p % 256]!).val)
theorem one_row (h : IsRow x ρ) {Q s} (S : IsSteering ρ Q s) (u : Slice U16) (hu : u.val.length = ρ.nP - 256) (e : Usize) (he : e.val < 512)
    (sum : U32) (k : Usize) (hk : k.val < ρ.k - 1) (hs : sum.val = ∑ p ∈ range (256 * k.val), turned ρ s u.val e.val p) : (do
      let i ← 256#usize * k
      let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U16) u { start := i }
      let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U16)) s.first k
      let i1 ← 512#usize - e
      let s2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U16) v { start := i1 }
      let i2 ← steer.row_score x s1 s2
      let sum1 ← sum + i2
      let s3 ← k + 1#usize
      ok (ControlFlow.cont (sum1, s3)) : Result (ControlFlow (U32 × Usize) (U32 × Usize))) ⦃ r =>
      ∃ sum' k', r = .cont (sum', k') ∧ k'.val = k.val + 1 ∧ sum'.val = ∑ p ∈ range (256 * k'.val), turned ρ s u.val e.val p ⦄ := by
  obtain ⟨hc, -⟩ := rows_scores ρ h.1
  have lf := S.first.1
  have zk := h.sizes.k
  have zP := h.sizes.nP
  have := usize_big
  step as ⟨i, ei⟩
  step as ⟨s1, e1, l1⟩
  step as ⟨v, ev⟩
  have hv : v = s.first.val[k.val]! := by rw [ev, getElem!_pos s.first.val _ (by omega)]
  have lv : v.val.length = 768 := hv ▸ (S.first.2 _ hk).1
  step as ⟨i1, ei1⟩
  step as ⟨s2, e2, l2⟩
  step with row_score_spec h s1 s2 (by rw [e1, List.length_drop]; omega) (by rw [e2, List.length_drop]; omega) as ⟨i2, ei2⟩
  have row : i2.val = ∑ i ∈ range 256, turned ρ s u.val e.val (256 * k.val + i) := by
    rw [ei2]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [turned, e1, e2, get_drop, get_drop, ei, ei1, hv, show (256 * k.val + j) / 256 = k.val by omega,
      show (256 * k.val + j) % 256 = j by omega]
  have b1 : i2.val ≤ 256 * ρ.cap := ei2 ▸ rows_le ρ _ 256
  have b2 : sum.val ≤ 256 * k.val * ρ.cap := hs ▸ rows_le ρ _ _
  have b3 : 256 * k.val * ρ.cap ≤ 256 * 8 * 1024 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨sum1, es⟩
  step as ⟨k', ek⟩
  exact ⟨_, _, rfl, ek, by rw [es, ek, Nat.mul_succ, Finset.sum_range_add, hs, row]⟩
theorem passes_spec (h : IsRow x ρ) {Q s} (S : IsSteering ρ Q s) (u : Slice U16) (hu : u.val.length = ρ.nP - 256) (e : Usize)
    (he : e.val < 512) : steer.Steering.passes s x u e ⦃ b => (b = true ↔
      ∀ r ∈ Icc 1 (ρ.k - 1), ∑ p ∈ range (256 * r), turned ρ s u.val e.val p ≤ screenOf ρ r) ⦄ := by
  have zk := h.sizes.k
  have lb := S.bounds.1
  unfold steer.Steering.passes steer.Steering.passes_loop
  have k2 : s.bounds.len.val = ρ.k - 1 := lb
  generalize s.bounds.len = n at k2
  dsimp only
  let P (r : ℕ) := ∑ p ∈ range (256 * r), turned ρ s u.val e.val p
  refine spec_bind (loop.spec_decr_nat (fun y : U32 × Usize => ρ.k - 1 - y.2.val)
    (fun y => y.2.val ≤ ρ.k - 1 ∧ y.1.val = P y.2.val ∧ ∀ r, 1 ≤ r → r < y.2.val → P r ≤ screenOf ρ r)
    (fun z => z.2.val ≤ ρ.k - 1 ∧ z.1.val = P z.2.val ∧ (∀ r, 1 ≤ r → r < z.2.val → P r ≤ screenOf ρ r) ∧
      (z.2.val < ρ.k - 1 → 1 ≤ z.2.val ∧ ¬ P z.2.val ≤ screenOf ρ z.2.val)) _ _ ?_ ⟨by simp, by simp [P], by simp⟩) ?_
  · rintro ⟨sum, k⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold steer.Steering.passes_loop.body
    split <;> rename_i c
    · have hk : k.val < ρ.k - 1 := k2 ▸ c
      have next (hp : 1 ≤ k.val → P k.val ≤ screenOf ρ k.val) (r : ControlFlow (U32 × Usize) (U32 × Usize))
          (hr : ∃ sum' k', r = .cont (sum', k') ∧ k'.val = k.val + 1 ∧ sum'.val = P k'.val) : ∃ sum' k', r = .cont (sum', k') ∧
          (k'.val ≤ ρ.k - 1 ∧ sum'.val = P k'.val ∧ ∀ r, 1 ≤ r → r < k'.val → P r ≤ screenOf ρ r) ∧
            ρ.k - 1 - k'.val < ρ.k - 1 - k.val := by
        obtain ⟨sum', k', rfl, a, b⟩ := hr
        refine ⟨_, _, rfl, ⟨by omega, b, fun r r1 r2 => ?_⟩, by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 (a ▸ r2) with d | rfl
        exacts [h3 r r1 d, hp r1]
      split <;> rename_i c0
      · refine spec_mono (one_row h S u hu e he sum k hk h2) fun r hr => ?_
        obtain ⟨_, _, rfl, a⟩ := next (by scalar_tac) r hr
        exact a
      · have k0 : 1 ≤ k.val := by scalar_tac
        step as ⟨i, ei⟩
        refine spec_bind (Basics.vec_index s.bounds i (by omega)) fun i1 e1 => ?_
        have a1 : i1.val = screenOf ρ k.val := by rw [e1, S.bounds.2 _ (by omega), ei, Nat.sub_add_cancel k0]
        split <;> rename_i c1
        · refine spec_mono (one_row h S u hu e he sum k hk h2) fun r hr => ?_
          obtain ⟨_, _, rfl, a⟩ := next (fun _ => by rw [← h2, ← a1]; exact c1) r hr
          exact ⟨a.1.1, a.1.2.1, a.1.2.2, a.2⟩
        · exact (spec_ok _).2 ⟨h1, h2, h3, fun _ => ⟨k0, by rw [← h2, ← a1]; exact c1⟩⟩
    · exact (spec_ok _).2 ⟨h1, h2, h3, fun hk => absurd (show k.val < n.val from k2 ▸ hk) c⟩
  · rintro ⟨sum, k⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [uncurry_apply_pair]
    split <;> rename_i c
    · have hk : k.val = ρ.k - 1 := by rw [c, k2]
      step as ⟨i, ei⟩
      refine spec_bind (Basics.vec_index s.bounds i (by omega)) fun i1 e1 => (spec_ok _).2 ?_
      have a1 : i1.val = screenOf ρ (ρ.k - 1) := by
        rw [e1, S.bounds.2 _ (by omega), show i.val + 1 = ρ.k - 1 by omega]
      rw [decide_eq_true_iff]
      show sum.val ≤ i1.val ↔ _
      rw [a1, h2, hk]
      refine ⟨fun a r hr => ?_, fun a => a _ (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)⟩
      obtain ⟨r1, r2⟩ := Finset.mem_Icc.1 hr
      rcases Nat.lt_or_eq_of_le r2 with d | rfl
      exacts [h3 r r1 (by omega), a]
    · have hk : k.val < ρ.k - 1 := by scalar_tac
      refine (spec_ok _).2 ⟨nofun, fun a => absurd (a _ (Finset.mem_Icc.2 ⟨(h4 hk).1, h1⟩)) (h4 hk).2⟩
end Steer
end Refine.RimeEarned
