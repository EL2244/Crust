import Refine.SeedEngine.Statement.Kernels
import Refine.SeedEngine.Proof.Gr.Scaled
/-! # The kernel for numbers of two and four bytes -/
noncomputable section
namespace Refine.SeedEngine.Proof.Kernels
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Gr
open Roots (set_same set_other sget)

theorem amut {α : Type} [Inhabited α] {n : Usize} (v : Array α n) (i : Usize) (h : i.val < n.val) :
    Array.index_mut_usize v i = ok (v.val[i.val]!, v.set i) := by
  obtain ⟨⟨x, y⟩, e, rfl, rfl⟩ := spec_imp_exists (Array.index_mut_usize_spec v i (by simpa using h))
  rw [e, getElem!_pos]
theorem aset {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α) (h : i.val < n.val) : Array.update v i x = ok (v.set i x) := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (Array.update_spec v i x (by simpa using h))
  exact e
theorem aset_at {α : Type} [Inhabited α] {n : Usize} (v : Array α n) (i : Usize) (x : α) (h : i.val < n.val) (j : ℕ) :
    (v.set i x).val[j]! = if j = i.val then x else v.val[j]! := by
  rw [Array.set_val_eq]
  split
  · subst j; exact set_same (by simpa using h) x
  · exact set_other _ (Ne.symm ‹_›) x
theorem group_val : draw.kernels.GROUP.val = 8 := by simp [draw.kernels.GROUP]
theorem side_val : draw.kernels.SIDE.val = 16 := by simp [draw.kernels.SIDE]
/-- Whole pieces of a slice. -/
theorem chunks_spec {T : Type} [Inhabited T] (N : Usize) (hN : 0 < N.val) (s : Slice T) : ∃ c r, core.slice.Slice.as_chunks N s = ok (c, r) ∧
    c.val.length = s.val.length / N.val ∧ ∀ j < c.val.length, c.val[j]!.val = (s.val.drop (N.val * j)).take N.val := by
  obtain ⟨c, r, e, h⟩ := as_chunks_spec N hN s
  have l : c.val.length = s.val.length / N.val := by simpa using congrArg List.length h
  refine ⟨c, r, e, l, fun j hj => ?_⟩
  have := congrArg (·[j]?) h
  simp only [List.getElem?_map, List.getElem?_range (l ▸ hj), List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos _ j hj, this]
theorem piece_at {T : Type} [Inhabited T] (l : List T) (a : ℕ) {n i : ℕ} (h : i < n) : ((l.drop a).take n)[i]! = l[a + i]! := by
  simp [List.getElem!_eq_getElem?_getD, h]

variable {ty : UScalarTy} {inst : draw.kernels.Number (UScalar ty)} {M W : Usize}
/-- A number modulo its size. -/
abbrev z (x : UScalar ty) : Zn ty.numBits := x.val
theorem z_mod (a : ℕ) : ((a % 2 ^ ty.numBits : ℕ) : Zn ty.numBits) = a := ZMod.natCast_mod ..
theorem val_of_z {x : UScalar ty} {a : ℕ} (h : z x = a) : x.val = a % 2 ^ ty.numBits := by
  rw [← (ZMod.natCast_eq_natCast_iff' _ _ _).1 h, Nat.mod_eq_of_lt x.hBounds]

theorem spread_spec (h : Numbers inst) (hM : M.val ≤ 8) (w : Array (Array U64 8#usize) 8#usize) : draw.kernels.spread M W inst w ⦃ r =>
    ∀ g < 8, ∀ c < M.val, ∀ i < W.val, z r.val[g]!.val[c]!.val[i]! = weightAt w g c ⦄ := by
  obtain ⟨t, ht, -⟩ := h.zero
  unfold draw.kernels.spread draw.kernels.spread_loop0
  simp only [ht, bind_tc_ok]
  refine index_loop _ (fun k (r : Array (Array (Array (UScalar ty) W) M) 8#usize) =>
    ∀ g < k, ∀ c < M.val, ∀ i < W.val, z r.val[g]!.val[c]!.val[i]! = weightAt w g c) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro g it it' x hg nx p
    have hg : g.val < 8 := group_val ▸ hg
    simp only [draw.kernels.spread_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun r => (∀ c < M.val, ∀ i < W.val, z r.val[g.val]!.val[c]!.val[i]! = weightAt w g.val c) ∧
      ∀ k, k ≠ g.val → r.val[k]! = x.val[k]!) ?_ fun r ⟨a, b⟩ => (spec_ok _).2 ⟨_, rfl, fun k hk => ?_⟩
    · unfold draw.kernels.spread_loop0_loop0
      refine index_loop _ (fun j (r : Array (Array (Array (UScalar ty) W) M) 8#usize) =>
        (∀ c < j, ∀ i < W.val, z r.val[g.val]!.val[c]!.val[i]! = weightAt w g.val c) ∧ ∀ k, k ≠ g.val → r.val[k]! = x.val[k]!) _ _ _ _
        (by simp) ⟨by simp, fun _ _ => rfl⟩ ?_ ?_
      · rintro c it it' y hc nx ⟨q1, q2⟩
        simp only [draw.kernels.spread_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget w g hg,
          aget w.val[g.val]! c (by show _ < 8; omega), amut y g hg]
        refine spec_bind (h.cut _) fun v hv => ?_
        simp only [aset y.val[g.val]! c _ hc, bind_tc_ok, spec_ok]
        refine ⟨_, rfl, fun d hd i hi => ?_, fun k hk => by rw [aset_at _ _ _ hg, if_neg hk, q2 k hk]⟩
        rw [aset_at _ _ _ hg, if_pos rfl, aset_at _ _ _ hc]
        split
        · subst d; rw [repeat_at _ _ hi, z, hv, z_mod, weightAt]
        · exact q1 d (by omega) i hi
      · rintro it it' y nx q
        simp only [draw.kernels.spread_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, q⟩
    · by_cases e : k = g.val
      · exact e ▸ a
      · rw [b k e]; exact p k (by omega)
  · rintro it it' x nx p
    simp only [draw.kernels.spread_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [group_val] at p⟩

theorem lanes_spec (h : Numbers inst) (s x w : Array (UScalar ty) W) :
    draw.kernels.add_lanes inst s x w ⦃ r => ∀ i < W.val, z r.val[i]! = z s.val[i]! + z x.val[i]! * z w.val[i]! ⦄ := by
  unfold draw.kernels.add_lanes draw.kernels.add_lanes_loop
  refine spec_mono (fill_loop _ (fun i v => z v = z s.val[i]! + z x.val[i]! * z w.val[i]!) _ _ _ (by simp) le_rfl ?_ ?_)
    fun r p i hi => p.1 i (by simp) hi
  · rintro i it it' y - hi nx - e
    simp only [draw.kernels.add_lanes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget x i hi, aget w i hi, aget y i hi]
    refine spec_bind (h.times_plus _ _ _) fun v hv => ?_
    simp only [aset y i _ hi, bind_tc_ok, spec_ok]
    refine ⟨v, ?_, rfl⟩
    rw [z, hv, z_mod, e _ (.inr le_rfl)]; push_cast; rfl
  · rintro it it' y nx
    simp only [draw.kernels.add_lanes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
theorem seed_spec (h : Numbers inst) (s w : Array (Array (UScalar ty) W) M) (x : Array (UScalar ty) W) : draw.kernels.add_seed inst s x w ⦃ r =>
    ∀ c < M.val, ∀ i < W.val, z r.val[c]!.val[i]! = z s.val[c]!.val[i]! + z x.val[i]! * z w.val[c]!.val[i]! ⦄ := by
  unfold draw.kernels.add_seed draw.kernels.add_seed_loop
  refine spec_mono (fill_loop _ (fun c (v : Array (UScalar ty) W) => ∀ i < W.val, z v.val[i]! = z s.val[c]!.val[i]! + z x.val[i]! * z w.val[c]!.val[i]!)
    _ _ _ (by simp) le_rfl ?_ ?_) fun r p c hc => p.1 c (by simp) hc
  · rintro c it it' y - hc nx - e
    simp only [draw.kernels.add_seed_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, amut y c hc, aget w c hc]
    exact spec_bind (lanes_spec h _ x _) fun v hv => (spec_ok _).2 ⟨v, by rwa [e _ (.inr le_rfl)] at hv, rfl⟩
  · rintro it it' y nx
    simp only [draw.kernels.add_seed_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

theorem row_le {M W c : ℕ} (h : c < M) : W * c + W ≤ M * W := by
  have := Nat.mul_le_mul_left W (Nat.succ_le_of_lt h)
  rwa [Nat.mul_succ, mul_comm W M] at this
theorem in_row {W c d i : ℕ} (hi : i < W) : (W * c ≤ W * d + i ∧ W * d + i < W * c + W) ↔ d = c := by
  have := in_plane (count := W) (c := c) (c' := d) (a := 0) (len := W) hi (by omega)
  rw [mul_comm W c, mul_comm W d]
  omega
theorem write_at {T : Type} [Inhabited T] {l r : List T} {a : ℕ} (h : a + r.length ≤ l.length) (j : ℕ) :
    (l.setSlice! a r)[j]! = if a ≤ j ∧ j < a + r.length then r[j - a]! else l[j]! := by
  split
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega)]
  · by_cases c : j < a
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ c]
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]

theorem block_spec (h : Numbers inst) (s : Slice (UScalar ty)) (all : Slice (Array (UScalar ty) W)) (step : Usize)
    (w : Array (Array (Array (UScalar ty) W) M) 8#usize) (hs : s.val.length = M.val * W.val) (ha : 7 * step.val < all.val.length) :
    draw.kernels.add_block inst s all step w ⦃ r => r.val.length = s.val.length ∧ ∀ c < M.val, ∀ i < W.val,
      z r.val[W.val * c + i]! = z s.val[W.val * c + i]! + ∑ g ∈ range 8, z all.val[g * step.val]!.val[i]! * z w.val[g]!.val[c]!.val[i]! ⦄ := by
  obtain ⟨t, ht, -⟩ := h.zero
  have big := s.property
  have big' := all.property
  unfold draw.kernels.add_block draw.kernels.add_block_loop0 draw.kernels.add_block_loop1 draw.kernels.add_block_loop2
  simp only [ht, bind_tc_ok]
  refine spec_bind (fill_loop _ (fun c (v : Array (UScalar ty) W) => ∀ i < W.val, v.val[i]! = s.val[W.val * c + i]!) _ _ _ (by simp) le_rfl ?_ ?_)
    fun a ⟨p1, _⟩ => ?_
  · rintro c it it' y - hc nx - -
    have := row_le (W := W.val) hc
    simp only [draw.kernels.add_block_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, amut y c hc, lift, Array.to_slice_mut]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    have : W.val * i1.val = W.val * c.val + W.val := by rw [h1, Nat.mul_succ]
    step as ⟨i2, h2⟩
    step as ⟨u, hu, ul⟩
    have ul : u.val.length = W.val := by have : u.val.length = _ := ul; omega
    have : (y.val[c.val]!).to_slice.length = u.length := by show _ = u.val.length; simp [ul]
    step as ⟨v, hv⟩
    refine ⟨_, fun j hj => ?_, rfl⟩
    rw [hv, Array.from_slice_val _ _ ul, hu, List.getElem!_slice _ _ _ _ (by omega), hi]
  · rintro it it' y nx
    simp only [draw.kernels.add_block_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  refine spec_bind (index_loop _ (fun k (r : Array (Array (UScalar ty) W) M) => ∀ c < M.val, ∀ i < W.val, z r.val[c]!.val[i]! =
      z s.val[W.val * c + i]! + ∑ g ∈ range k, z all.val[g * step.val]!.val[i]! * z w.val[g]!.val[c]!.val[i]!)
    (fun r => ∀ c < M.val, ∀ i < W.val, z r.val[c]!.val[i]! =
      z s.val[W.val * c + i]! + ∑ g ∈ range 8, z all.val[g * step.val]!.val[i]! * z w.val[g]!.val[c]!.val[i]!) _ _ _ (by simp)
    (fun c hc i hi => by rw [p1 c (by simp) hc i hi]; simp) ?_ ?_) fun b p2 => ?_
  · rintro g it it' y hg nx p
    have hg : g.val < 8 := group_val ▸ hg
    have : g.val * step.val ≤ 7 * step.val := Nat.mul_le_mul_right _ (by omega)
    simp only [draw.kernels.add_block_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    simp only [sget all i (by omega), aget w g hg, bind_tc_ok]
    refine spec_bind (seed_spec h y _ _) fun r q => (spec_ok _).2 ⟨_, rfl, fun c hc j hj => ?_⟩
    rw [q c hc j hj, p c hc j hj, sum_range_succ, hi, add_assoc]
  · rintro it it' y nx p
    simp only [draw.kernels.add_block_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [group_val] at p⟩
  refine index_loop _ (fun k (r : Slice (UScalar ty)) => r.val.length = s.val.length ∧ ∀ c < k, ∀ i < W.val, r.val[W.val * c + i]! = b.val[c]!.val[i]!)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro c it it' y hc nx ⟨l, p⟩
    have := row_le (W := W.val) hc
    simp only [draw.kernels.add_block_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget b c hc, lift]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    have : W.val * i1.val = W.val * c.val + W.val := by rw [h1, Nat.mul_succ]
    step as ⟨i2, h2⟩
    step as ⟨u, back, hu, ul, hback⟩
    replace hback (s' : Slice (UScalar ty)) : (back s').val = y.val.setSlice! i.val s'.val := by rw [hback]; simp
    have bl : (b.val[c.val]!).val.length = W.val := (b.val[c.val]!).property
    have : u.length = (b.val[c.val]!).to_slice.length := by rw [ul]; simp; omega
    step as ⟨v, hv⟩
    refine ⟨_, rfl, by rw [hback, List.length_setSlice!, l], fun d hd j hj => ?_⟩
    rw [hback, hv, Array.val_to_slice, write_at (by omega), bl, hi]
    simp only [in_row hj]
    split
    · subst d; rw [Nat.add_sub_cancel_left]
    · exact p d (by omega) j hj
  · rintro it it' y nx ⟨l, p⟩
    simp only [draw.kernels.add_block_loop2.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l, fun c hc i hi => by rw [p c hc i hi, p2 c hc i hi]⟩

theorem blocks_spec (h : Numbers inst) (s : Slice (UScalar ty)) (all : Slice (Array (UScalar ty) W)) (step n : Usize)
    (w : Array (Array (Array (UScalar ty) W) M) 8#usize) (hs : M.val * W.val * n.val ≤ s.val.length) (ha : 7 * step.val + n.val ≤ all.val.length)
    (hb : M.val * W.val ≤ Usize.max) : draw.kernels.add_blocks inst s all step w n ⦃ r => r.val.length = s.val.length ∧
      (∀ b < n.val, ∀ c < M.val, ∀ i < W.val, z r.val[M.val * W.val * b + (W.val * c + i)]! = z s.val[M.val * W.val * b + (W.val * c + i)]! +
        ∑ g ∈ range 8, z all.val[b + g * step.val]!.val[i]! * z w.val[g]!.val[c]!.val[i]!) ∧
      ∀ j, M.val * W.val * n.val ≤ j → r.val[j]! = s.val[j]! ⦄ := by
  have big := s.property
  unfold draw.kernels.add_blocks draw.kernels.add_blocks_loop
  refine index_loop _ (fun k (r : Slice (UScalar ty)) => r.val.length = s.val.length ∧
      (∀ b < k, ∀ c < M.val, ∀ i < W.val, z r.val[M.val * W.val * b + (W.val * c + i)]! = z s.val[M.val * W.val * b + (W.val * c + i)]! +
        ∑ g ∈ range 8, z all.val[b + g * step.val]!.val[i]! * z w.val[g]!.val[c]!.val[i]!) ∧
      ∀ j, M.val * W.val * k ≤ j → r.val[j]! = s.val[j]!) _ _ _ _ (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro b it it' y hb' nx ⟨l, p, q⟩
    have top := row_le (W := M.val * W.val) hb'
    rw [mul_comm n.val] at top
    simp only [draw.kernels.add_blocks_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩
    have e0 : i.val * b.val = M.val * W.val * b.val := by rw [hi]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have e1 : i2.val * i3.val = M.val * W.val * b.val + M.val * W.val := by rw [h3, h2, Nat.mul_succ]
    step as ⟨i4, h4⟩
    step as ⟨u, back, hu, ul, hback⟩
    replace hback (s' : Slice (UScalar ty)) : (back s').val = y.val.setSlice! i1.val s'.val := by rw [hback]; simp
    step as ⟨v, hv, vl⟩
    have ul : u.val.length = M.val * W.val := by have : u.val.length = _ := ul; omega
    have vl : v.val.length = all.val.length - b.val := vl
    refine spec_bind (block_spec h u v step w ul (by omega)) fun r ⟨rl, t⟩ => (spec_ok _).2 ⟨_, rfl, by rw [hback, List.length_setSlice!, l],
      fun d hd c hc j hj => ?_, fun j hj => ?_⟩
    · have := row_le (W := W.val) hc
      rw [hback, write_at (by omega), rl, ul, h1, e0]
      simp only [in_row (show W.val * c + j < M.val * W.val by omega)]
      split
      · subst d
        rw [Nat.add_sub_cancel_left, t c hc j hj, hu, List.getElem!_slice _ _ _ _ (by omega), h1, e0, q _ (by omega), hv]
        simp only [List.getElem!_drop]
      · exact p d (by omega) c hc j hj
    · rw [Nat.mul_succ] at hj
      rw [hback, write_at (by omega), if_neg (by omega), q j (by omega)]
  · rintro it it' y nx p
    simp only [draw.kernels.add_blocks_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p⟩

theorem narrow_spec (h : Numbers inst) (M W room count : Usize) (s x : Slice (UScalar ty)) (w : Array (Array U64 8#usize) 8#usize)
    (h0 : 0 < W.val) (hd : W.val ∣ room.val) (hM : M.val ≤ 8) (hc : count.val ≤ room.val) (hb : M.val * W.val ≤ Usize.max)
    (hx : 8 * room.val ≤ x.val.length) (hs : M.val * room.val ≤ s.val.length) :
    draw.kernels.narrow M W inst s x room w count ⦃ r => r.val.length = s.val.length ∧
      (∀ c < M.val, ∀ i < W.val * ((count.val + W.val - 1) / W.val), z r.val[blockAt M.val W.val c i]! = z s.val[blockAt M.val W.val c i]! +
        ∑ g ∈ range 8, z x.val[g * room.val + i]! * (weightAt w g c : ℕ)) ∧
      ∀ j, M.val * (W.val * ((count.val + W.val - 1) / W.val)) ≤ j → r.val[j]! = s.val[j]! ⦄ := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨all, rest, e, al, ap⟩ := chunks_spec W h0 x
  unfold draw.kernels.narrow
  simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨step, h1⟩
  have h1 : step.val = k := by rw [h1, hk, Nat.mul_div_cancel_left _ h0]
  refine spec_bind (spread_spec (W := W) h hM w) fun sp hsp => ?_
  step as ⟨n, hn⟩
  have nk : n.val ≤ k := by
    rw [hn]
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h0).2 (by rw [Nat.succ_mul, mul_comm k]; omega))
  have a8 : 8 * k ≤ all.val.length := by rw [al, Nat.le_div_iff_mul_le h0, mul_assoc, mul_comm k]; omega
  refine spec_mono (blocks_spec h s all step n sp (by rw [mul_assoc]; exact (Nat.mul_le_mul_left _ (hk ▸ Nat.mul_le_mul_left _ nk)).trans hs) (by omega) hb)
    fun r ⟨l, p, q⟩ => ⟨l, fun c hc i hi => ?_, fun j hj => q j (by rwa [mul_assoc, hn])⟩
  have hb : i / W.val < n.val := by rw [Nat.div_lt_iff_lt_mul h0, mul_comm, hn]; exact hi
  rw [blockAt, add_assoc, p _ hb c hc _ (Nat.mod_lt _ h0)]
  congr 1
  refine sum_congr rfl fun g hg => ?_
  have g7 : g * k ≤ 7 * k := Nat.mul_le_mul_right _ (by have := mem_range.1 hg; omega)
  rw [hsp g (mem_range.1 hg) c hc _ (Nat.mod_lt _ h0), ap _ (by rw [h1]; omega), piece_at _ _ (Nat.mod_lt _ h0), h1, hk]
  congr 3
  have := Nat.div_add_mod i W.val
  rw [mul_add, mul_left_comm]; omega

theorem wrap {ty : UScalarTy} (x w s : UScalar ty) :
    (UScalar.wrapping_add s (UScalar.wrapping_mul x w)).val = (s.val + x.val * w.val) % 2 ^ ty.numBits := by
  rw [UScalar.wrapping_add_val_eq, UScalar.wrapping_mul_val_eq, Scalar.size_eq, Nat.add_mod_mod]
theorem numbers16 : Numbers U16.Insts.Seed_engineDrawKernelsNumber := ⟨⟨_, rfl, rfl⟩, fun _ => rfl,
  fun x => (spec_ok _).2 (UScalar.cast_val_eq ..), fun x => (spec_ok _).2 (U16.cast_U64_val_eq x), fun x w s => by
    simp only [U16.Insts.Seed_engineDrawKernelsNumber.times_plus, lift, bind_tc_ok, spec_ok]; exact wrap x w s⟩
theorem numbers32 : Numbers U32.Insts.Seed_engineDrawKernelsNumber := ⟨⟨_, rfl, rfl⟩, fun _ => rfl,
  fun x => (spec_ok _).2 (UScalar.cast_val_eq ..), fun x => (spec_ok _).2 (U32.cast_U64_val_eq x), fun x w s => by
    simp only [U32.Insts.Seed_engineDrawKernelsNumber.times_plus, lift, bind_tc_ok, spec_ok]; exact wrap x w s⟩
theorem numbers64 : Numbers U64.Insts.Seed_engineDrawKernelsNumber := ⟨⟨_, rfl, rfl⟩, fun _ => rfl,
  fun x => (spec_ok _).2 (Nat.mod_eq_of_lt x.hBounds).symm, fun _ => (spec_ok _).2 rfl, fun x w s => by
    simp only [U64.Insts.Seed_engineDrawKernelsNumber.times_plus, lift, bind_tc_ok, spec_ok]; exact wrap x w s⟩

theorem narrow_holds : Narrow := ⟨numbers16, numbers32, numbers64, fun inst h M W room count s x w h0 hd hM hc hb hx hs =>
  spec_mono (narrow_spec h M W room count s x w h0 hd hM hc hb hx hs) fun r ⟨l, p, q⟩ => ⟨l, fun c hc i hi => by
    simp only [nats_at]
    exact val_of_z (by rw [p c hc i hi]; push_cast; rfl), q⟩⟩

end Refine.SeedEngine.Proof.Kernels
