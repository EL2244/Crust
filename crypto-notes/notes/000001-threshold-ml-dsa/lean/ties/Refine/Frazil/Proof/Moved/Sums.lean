import Refine.Frazil.Proof.Moved.Read
/-! # The sums over all sets -/
noncomputable section
namespace Refine.Frazil.Moved
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open frazil.profile (Profile)
open frazil.keygen.moved (Masks)
open Refine.SeedEngine.Large (P IsP pointP Fp RedP resP)
open Refine.Frazil.Sources (get_set)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Residue (at_spec slice_at_spec)
variable {σ : Source} {p : Profile}

theorem add_spec (W : Words64) (s : keygen.moved.Sums) {n m : ℕ} (hn : 3 ≤ n) (hb : n + m < 2 ^ 20) (hx : s.x.val.val.length = 11) (hw : s.w.val.length = n + m)
    (h1 : s.wide.val.val.length = 2816 * n) (h2 : s.narrow.val.val.length = 2816 * m) :
    keygen.moved.Sums.add s ⦃ r => r.words = s.words ∧ r.x = s.x ∧ r.w = s.w ∧ r.large = s.large ∧
      r.wide.val.val.length = 2816 * n ∧ r.narrow.val.val.length = 2816 * m ∧ ∀ v, ∀ i < 2816,
      (v < (if i < 1280 then n else 3) → (r.wide.val.val[2816 * v + i]!).val =
        ((s.wide.val.val[2816 * v + i]!).val + dot s.x.val.val[i / 256]! s.w.val[v]! (i % 256)) % 2 ^ 64) ∧
      (v < m → (r.narrow.val.val[2816 * v + i]!).val =
        ((s.narrow.val.val[2816 * v + i]!).val + dot s.x.val.val[i / 256]! s.w.val[n + v]! (i % 256)) % 2 ^ 32) ⦄ := by
  have both_is := BOTH_val; have side_is := side_val; have tile_is := tile_val
  have := usize_max W
  unfold keygen.moved.Sums.add keygen.moved.Sums.add_loop
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨wide, hwide⟩
  have hwide : wide.val = n := by rw [hwide, vec_len_val, h1, BOTH_val]; omega
  step as ⟨c, hc⟩
  have hc : c.val = 11 := by rw [hc, BOTH_val, tile_val]
  refine spec_bind (index_loop _ (fun t (r : zeroize.Zeroizing (alloc.vec.Vec U64) × zeroize.Zeroizing (alloc.vec.Vec U32)) =>
    r.1.val.val.length = 2816 * n ∧ r.2.val.val.length = 2816 * m ∧ ∀ v, ∀ i < 2816,
      (v < (if i < 1280 then n else 3) → (r.1.val.val[2816 * v + i]!).val = if i < 256 * t then
        ((s.wide.val.val[2816 * v + i]!).val + dot s.x.val.val[i / 256]! s.w.val[v]! (i % 256)) % 2 ^ 64 else (s.wide.val.val[2816 * v + i]!).val) ∧
      (v < m → (r.2.val.val[2816 * v + i]!).val = if i < 256 * t then
        ((s.narrow.val.val[2816 * v + i]!).val + dot s.x.val.val[i / 256]! s.w.val[n + v]! (i % 256)) % 2 ^ 32 else (s.narrow.val.val[2816 * v + i]!).val))
    (fun r => r.1.val.val.length = 2816 * n ∧ r.2.val.val.length = 2816 * m ∧ ∀ v, ∀ i < 2816,
      (v < (if i < 1280 then n else 3) → (r.1.val.val[2816 * v + i]!).val =
        ((s.wide.val.val[2816 * v + i]!).val + dot s.x.val.val[i / 256]! s.w.val[v]! (i % 256)) % 2 ^ 64) ∧
      (v < m → (r.2.val.val[2816 * v + i]!).val =
        ((s.narrow.val.val[2816 * v + i]!).val + dot s.x.val.val[i / 256]! s.w.val[n + v]! (i % 256)) % 2 ^ 32))
    _ _ _ (by simp) ⟨h1, h2, by simp⟩ ?_ ?_) fun ⟨a, b⟩ h => (spec_ok _).2 ⟨rfl, rfl, rfl, rfl, h⟩
  · rintro t it it' ⟨a, b⟩ ht e ⟨l1, l2, q⟩
    dsimp only at l1 l2 q
    simp only [keygen.moved.Sums.add_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i, hi⟩
    rw [tile_val] at hi
    refine spec_bind (places_spec 0#usize (by simp)) fun pl hpl => ?_
    have hpl : pl.val = 1280 := hpl
    refine spec_bind (Pₘ := fun rows : Usize => rows.val = if 256 * t.val < 1280 then n else 3) ?_ fun rows hrows => ?_
    · split <;> rw [spec_ok] <;> split <;> scalar_tac
    have r1 : rows.val ≤ n := by rw [hrows]; split <;> omega
    step as ⟨i2, h2'⟩
    rw [tile_val] at h2'
    step as ⟨x, hx'⟩
    rw [← getElem!_pos] at hx'
    simp only [alloc.vec.Vec.index]
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨rows⟩ s.w.slice (by show rows.val ≤ s.w.val.length; omega) as ⟨w1, hw1, lw1⟩
    have lw1 : w1.val.length = rows.val := lw1
    refine spec_bind (add_rows_spec _ i2 x w1 (by omega) (by show _ ≤ a.val.val.length; omega)) fun a' ⟨la, qa⟩ => ?_
    step as ⟨i3, h3⟩
    rw [tile_val] at h3
    step as ⟨x', hx''⟩
    obtain rfl : x' = x := by rw [hx', getElem!_pos _ _ (by omega)]; exact hx''
    step with core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨wide⟩ s.w.slice (by show wide.val ≤ s.w.val.length; omega) as ⟨w2, hw2, lw2⟩
    have lw2 : w2.val.length = m := by have : w2.val.length = s.w.val.length - wide.val := lw2; omega
    refine spec_bind (add_planes_spec _ i3 x' w2 (by omega) (by show _ ≤ b.val.val.length; omega)) fun b' ⟨lb, qb⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, la.trans l1, lb.trans l2, fun v j hj => ⟨fun hv => ?_, fun hv => ?_⟩⟩
    · have := (q v j hj).1 hv
      show (a'.val[2816 * v + j]!).val = _
      rw [qa v j hj, show a.val.slice.val = a.val.val from rfl, this]
      by_cases c1 : 256 * t.val ≤ j ∧ j < 256 * t.val + 256
      · have hv' : v < rows.val := by rw [hrows]; split at hv <;> split <;> omega
        rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), hx', hw1, List.getElem!_slice _ _ _ _ (by
          exact ⟨by show _ ≤ s.w.val.length; omega, by omega⟩), Nat.zero_add, show j / 256 = t.val by omega, show j % 256 = j - i2.val by omega]
        rfl
      · rw [if_neg (by omega)]; exact if_congr (by omega) rfl rfl
    · have := (q v j hj).2 hv
      show (b'.val[2816 * v + j]!).val = _
      rw [qb v j hj, show b.val.slice.val = b.val.val from rfl, this]
      by_cases c1 : 256 * t.val ≤ j ∧ j < 256 * t.val + 256
      · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), hx', hw2, List.getElem!_drop, hwide, show j / 256 = t.val by omega,
          show j % 256 = j - i3.val by omega]
        rfl
      · rw [if_neg (by omega)]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨a, b⟩ e ⟨l1, l2, q⟩
    simp only [keygen.moved.Sums.add_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l1, l2, fun v i hi => ⟨fun hv => by rw [(q v i hi).1 hv, if_pos (by omega)],
      fun hv => by rw [(q v i hi).2 hv, if_pos (by omega)]⟩⟩

theorem fold_long_spec (s : Slice U64) : keygen.moved.fold_long s ⦃ r => r.val.length = s.val.length ∧
    ∀ j < s.val.length, (r.val[j]!).val = (s.val[j]!).val % q ⦄ := by
  unfold keygen.moved.fold_long keygen.moved.fold_long_loop
  refine Gaps.slice_loop _ (fun j (v : U64) => v.val = (s.val[j]!).val % q) s ?_ ?_
  · intro i it it' y hi e ly hy
    simp only [keygen.moved.fold_long_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (slice_at_spec y i (by omega)) fun u hu => ?_
    refine spec_bind (reduce_word_spec u) fun v hv => ?_
    step as ⟨z, hz⟩
    exact ⟨UScalar.cast .U64 v, by rw [← hy, ← hu, ← hv]; scalar_tac, by rw [hz]⟩
  · intro it it' y e
    simp [keygen.moved.fold_long_loop.body, e]
theorem fold_large_spec (w s : Slice U64) (hw : 5632 ≤ w.val.length) (hs : s.val.length = 2816) (h : ∀ i < 2816, (s.val[i]!).val < P) :
    keygen.moved.fold_large w s ⦃ w' s' => w'.val.length = w.val.length ∧ s'.val.length = 2816 ∧
      (∀ j, (w'.val[j]!).val = if j < 5632 then 0 else (w.val[j]!).val) ∧
      ∀ i < 2816, IsP s'.val[i]! (resP s.val[i]! + ((w.val[i]!).val + 2 ^ 25 * (w.val[2816 + i]!).val : ℕ)) ⦄ := by
  have both_is := BOTH_val; have side_is := side_val; have tile_is := tile_val
  have := usize_big
  unfold keygen.moved.fold_large keygen.moved.fold_large_loop
  refine index_loop _ (fun k (r : Slice U64 × Slice U64) => r.1.val.length = w.val.length ∧ r.2.val.length = 2816 ∧
      (∀ j, (r.1.val[j]!).val = if j < k ∨ 2816 ≤ j ∧ j < 2816 + k then 0 else (w.val[j]!).val) ∧
      ∀ i < 2816, if i < k then IsP r.2.val[i]! (resP s.val[i]! + ((w.val[i]!).val + 2 ^ 25 * (w.val[2816 + i]!).val : ℕ)) else r.2.val[i]! = s.val[i]!)
    _ _ _ _ (by simp) ⟨rfl, hs, fun j => by rw [if_neg (by simp)], by simp⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨l1, l2, q1, q2⟩
    dsimp only at l1 l2 q1 q2
    rw [BOTH_val] at hi
    simp only [keygen.moved.fold_large_loop.body, e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    rw [BOTH_val] at hj
    refine spec_bind (slice_at_spec a j (by omega)) fun x hx => ?_
    step as ⟨y, hy⟩
    refine spec_bind (slice_at_spec a i (by omega)) fun z hz => ?_
    refine spec_bind (slice_at_spec b i (by omega)) fun u hu => ?_
    have bx : x.val < 2 ^ 64 := x.hBounds
    have bz : z.val < 2 ^ 64 := z.hBounds
    have e1 : (core.num.U128.wrapping_add y (UScalar.cast .U128 z)).val = z.val + 2 ^ 25 * x.val := by
      have : (UScalar.cast .U128 x).val = x.val := by scalar_tac
      have : (UScalar.cast .U128 z).val = z.val := by scalar_tac
      rw [core.num.U128.wrapping_add_val_eq, hy, Nat.shiftLeft_eq, Large.size128'', Large.size128']; omega
    refine spec_bind (Large.reduceP _ (by omega)) fun r hr => ?_
    have q2' := q2 i.val hi
    rw [if_neg (by omega)] at q2'
    refine spec_bind (Large.addP u r (Large.isP_self (by rw [hu, q2']; exact h _ hi)) hr) fun t ht => ?_
    step as ⟨b', hb'⟩
    step as ⟨a1, ha1⟩
    step as ⟨j', hj'⟩
    rw [BOTH_val] at hj'
    step as ⟨a2, ha2⟩
    refine ⟨_, rfl, by simp [ha2, ha1, l1], by simp [hb', l2], fun k => ?_, fun k hk => ?_⟩
    · dsimp only
      rw [ha2, Slice.set_val_eq, get_set _ _ _ _ (by simp [ha1]; omega), ha1, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
      by_cases c : k = j'.val ∨ k = i.val
      · rw [if_pos (show k < i.val + 1 ∨ _ by omega)]; split_ifs <;> first | rfl | omega
      · rw [if_neg (by omega), if_neg (by omega), q1]; exact if_congr (by omega) rfl rfl
    · dsimp only
      rw [hb', Slice.set_val_eq, get_set _ _ _ _ (by omega)]
      by_cases c : k = i.val
      · rw [if_pos (by omega), if_pos c, c]
        rwa [e1, hu, q2', hz, hx, q1, q1, if_neg (by omega), if_neg (by omega), hj] at ht
      · have := q2 k hk
        rw [if_neg c]
        by_cases c' : k < i.val
        · rw [if_pos c'] at this; rwa [if_pos (by omega)]
        · rw [if_neg c'] at this; rwa [if_neg (by omega)]
  · rintro it it' ⟨a, b⟩ e ⟨l1, l2, q1, q2⟩
    rw [BOTH_val] at q1 q2
    simp only [keygen.moved.fold_large_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l1, l2, fun j => (q1 j).trans (if_congr (by omega) rfl rfl), fun i hi => by simpa [hi] using q2 i hi⟩

/-- The sum over the first a sets of the piece of place i times weight number v. -/
def total (σ : Source) (p : Profile) (v i a : ℕ) : ℕ := ∑ b ∈ Finset.range a, σ.moving i b * weight σ p v (σ.set b)
/-- The sums after a sets, of which the last n are not folded. -/
structure Summed (σ : Source) (p : Profile) (a n : ℕ) (s : keygen.moved.Sums) : Prop where
  sizes : s.wide.val.val.length = 2816 * (3 + movedLanes p) ∧ s.narrow.val.val.length = 2816 * (σ.deg * p.slots.val) ∧ s.large.val.length = 2816
  large : ∀ i < 2816, (s.large.val[i]!).val < P ∧ (s.wide.val.val[i]!).val ≤ n * 2 ^ 51 ∧ (s.wide.val.val[2816 + i]!).val ≤ n * 2 ^ 51 ∧
    resP s.large.val[i]! + ((s.wide.val.val[i]!).val + 2 ^ 25 * (s.wide.val.val[2816 + i]!).val : ℕ) = (total σ p 0 i a + 2 ^ 25 * total σ p 1 i a : ℕ)
  long : ∀ v, 2 ≤ v → ∀ i < 2816, v < (if i < 1280 then 3 + movedLanes p else 3) →
    (s.wide.val.val[2816 * v + i]!).val < q + n * 2 ^ 51 ∧ ((s.wide.val.val[2816 * v + i]!).val : Fq) = total σ p v i a
  ring : ∀ v < σ.deg * p.slots.val, ∀ i < 2816, (s.narrow.val.val[2816 * v + i]!).val = total σ p (3 + movedLanes p + v) i a % 2 ^ 32
theorem from_mut {T : Type} (v : alloc.vec.Vec T) (a : Usize) (h : a.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨a⟩ ⦃ s back => s.val = v.val.drop a.val ∧
      ∀ s', (back s').val = v.val.setSlice! a.val s'.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨a⟩ v.slice h) fun ⟨s, back⟩ ⟨h1, _, h3⟩ => ?_
  exact (spec_ok _).2 ⟨h1, h3⟩
theorem fold_spec {a n : ℕ} (s : keygen.moved.Sums) (h : Summed σ p a n s) :
    keygen.moved.Sums.fold s ⦃ r => r.words = s.words ∧ r.x = s.x ∧ r.w = s.w ∧ Summed σ p a 0 r ⦄ := by
  have both_is := BOTH_val; have side_is := side_val; have tile_is := tile_val
  have := usize_big
  obtain ⟨l1, l2, l3⟩ := h.sizes
  unfold keygen.moved.Sums.fold
  simp only [bind_tc_ok, lift, alloc.vec.Vec.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
  refine spec_bind (fold_large_spec s.wide.val.slice s.large.slice (by show _ ≤ s.wide.val.val.length; omega) l3 fun i hi => (h.large i hi).1)
    fun ⟨w, t⟩ ⟨m1, m2, q1, q2⟩ => ?_
  have m1 : w.val.length = 2816 * (3 + movedLanes p) := m1.trans l1
  step as ⟨i, hi⟩
  rw [BOTH_val] at hi
  refine spec_bind (from_mut ⟨w⟩ i (by rw [vec_mk_val]; omega)) fun ⟨u, back⟩ ⟨hu, hback⟩ => ?_
  rw [vec_mk_val] at hu hback
  have lu : u.val.length = w.val.length - 5632 := by rw [hu, List.length_drop, hi]
  refine spec_bind (fold_long_spec u) fun y ⟨ly, qy⟩ => ?_
  have g : ∀ j < w.val.length, ((back y).val[j]!).val = if j < 5632 then 0 else (s.wide.val.val[j]!).val % q := fun j hj => by
    rw [hback, put_get _ _ _ (by omega)]
    split
    · rw [qy _ (by omega), hu, List.getElem!_drop, show i.val + (j - i.val) = j by omega, q1, if_neg (by omega), if_neg (by omega)]; rfl
    · rw [q1, if_pos (by omega), if_pos (by omega)]
  refine (spec_ok _).2 ⟨rfl, rfl, rfl, ⟨by simp [hback, m1], l2, m2⟩, fun j hj => ?_, fun v hv j hj c => ?_, h.ring⟩
  · simp only [vec_mk_val]
    rw [g j (by omega), g _ (by omega), if_pos (by omega), if_pos (by omega), ← (h.large j hj).2.2.2, (q2 j hj).2]
    exact ⟨(q2 j hj).1, le_rfl, le_rfl, by simp; rfl⟩
  · simp only [vec_mk_val]
    rw [g _ (by split at c <;> omega), if_neg (by omega), ← (h.long v hv j hj c).2]
    exact ⟨by simpa using Nat.mod_lt _ (by norm_num), ZMod.natCast_mod _ _⟩
theorem dot_eq {a n : ℕ} {x w} (h : Laid σ p a n x w) (hn : n ≤ 8) {v i : ℕ} (hv : v < columns σ p) (hi : i < 2816) :
    total σ p v i a + dot x[i / 256]! w[v]! (i % 256) = total σ p v i (a + n) := by
  rw [total, total, Finset.sum_range_add, dot, show Finset.range 8 = Finset.range (n + (8 - n)) by rw [Nat.add_sub_cancel' hn], Finset.sum_range_add]
  congr 1
  rw [Finset.sum_eq_zero (s := Finset.range (8 - n)) fun k hk => by
    rw [← cell, h.2 v hv _ (by have := Finset.mem_range.1 hk; omega), if_neg (by omega), Nat.mul_zero], Nat.add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  rw [← cell, ← lane, h.1 _ (by omega) k hk _ (by omega), h.2 v hv k (by omega), if_pos hk, Nat.div_add_mod]
theorem dot_le {a n : ℕ} {x w} (h : Laid σ p a n x w) (hn : n ≤ 8) {v i : ℕ} (hv : v < 3 + movedLanes p) (hi : i < 2816) :
    dot x[i / 256]! w[v]! (i % 256) ≤ 8 * 2 ^ 51 := by
  have e := dot_eq h hn (show v < columns σ p by unfold columns; omega) hi
  rw [total, total, Finset.sum_range_add, Nat.add_right_inj] at e
  rw [e]
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ 51) fun k _ => ?_).trans (by simp; omega)
  have : σ.moving i (a + k) < 2 ^ 26 := Nat.mod_lt _ (by norm_num)
  exact (Nat.mul_le_mul this.le (weight_lt σ p _ hv).le).trans (by norm_num)
theorem summed_add (G : Good σ p) {a n c : ℕ} (s : keygen.moved.Sums) (hr : Room σ p s) (h : Summed σ p a n s) (hn : n + 8 ≤ 4096) (hc : c ≤ 8)
    (hl : Laid σ p a c s.x.val.val s.w.val) : keygen.moved.Sums.add s ⦃ r => Room σ p r ∧ Summed σ p (a + c) (n + 8) r ⦄ := by
  have := G.lanes_le
  have := G.listed.sizes
  have hd := G.degree.bounds
  have hb : σ.deg * p.slots.val ≤ 8 * 9 := Nat.mul_le_mul (by omega) (by omega)
  refine spec_mono (add_spec G.words s (n := 3 + movedLanes p) (m := σ.deg * p.slots.val) (by omega) (by omega) hr.x hr.w h.sizes.1 h.sizes.2.1)
    fun r ⟨e1, e2, e3, e4, l1, l2, g⟩ => ⟨⟨e1 ▸ hr.words, e2 ▸ hr.x, e3 ▸ hr.w⟩, ⟨l1, l2, e4 ▸ h.sizes.2.2⟩, fun i hi => ?_, fun v hv i hi c' => ?_,
      fun v hv i hi => ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := h.large i hi
    have g0 := (g 0 i hi).1 (by split <;> omega)
    have g1 := (g 1 i hi).1 (by split <;> omega)
    have d0 := dot_le hl hc (v := 0) (by omega) hi
    have d1 := dot_le hl hc (v := 1) (by omega) hi
    rw [Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at g0
    rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)] at g1
    rw [e4, g0, g1, ← dot_eq hl hc (v := 0) (by unfold columns; omega) hi, ← dot_eq hl hc (v := 1) (by unfold columns; omega) hi]
    refine ⟨b1, by omega, by omega, ?_⟩
    push_cast at b4 ⊢
    linear_combination b4
  · obtain ⟨b1, b2⟩ := h.long v hv i hi c'
    have hv' : v < 3 + movedLanes p := by split at c' <;> omega
    have d := dot_le hl hc hv' hi
    have : q = 8380417 := rfl
    rw [(g v i hi).1 c', Nat.mod_eq_of_lt (by omega), ← dot_eq hl hc (by unfold columns; omega) hi, Nat.cast_add, Nat.cast_add, b2]
    exact ⟨by omega, rfl⟩
  · rw [(g v i hi).2 hv, h.ring v hv i hi, ← dot_eq hl hc (by unfold columns; omega) hi, Nat.mod_add_mod]

end Refine.Frazil.Moved
