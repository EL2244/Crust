import Refine.FrazilRobust.Proof.Draw.State
/-! # The loops of the draw that are new -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room)
open Refine.Mldsa (read)
open Rust.Scalar Refine.Frazil.Draw Refine.Frazil.Draw.Add
open Refine.SeedEngine.Proof.Roots (sget vget vget' vmut vmut' set_same set_other rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
variable {σ : Source} {p : Profile}

theorem slice_from {T : Type} (v : Slice T) (i : Usize) (h : i.val ≤ v.val.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨i⟩ ⦃ s back =>
      s.val = v.val.drop i.val ∧ ∀ s', (back s').val = v.val.setSlice! i.val s'.val ⦄ := by
  have : i.val ≤ v.length := h
  step as ⟨s, back, h1, h2, h3⟩
  exact ⟨h1, h3⟩
theorem laneStart_mono (L : ℕ) : Monotone (laneStart L) := monotone_nat_of_le_succ fun s => by rw [laneStart_succ]; omega

theorem add_lanes_spec (sums : Slice U64) (x : Slice U32) (L : Usize) (w : Array U32 16#usize) (hL : 2 ≤ L.val ∧ L.val ≤ 11)
    (hs : sums.val.length = 1280) (hx : x.val.length = 1280) (hb : ∀ s < L.val, ∀ t < ceilDiv (1280 - s) L.val,
      nth sums.val (laneStart L.val s + t) + nth x.val (laneStart L.val s + t) * nth w.val (1 + s) < 2 ^ 64) :
    draw.add_lanes sums x L w ⦃ r => r.val.length = 1280 ∧ ∀ s < L.val, ∀ t < ceilDiv (1280 - s) L.val, nth r.val (laneStart L.val s + t) =
      nth sums.val (laneStart L.val s + t) + nth x.val (laneStart L.val s + t) * nth w.val (1 + s) ⦄ := by
  unfold draw.add_lanes draw.add_lanes_loop
  refine index_loop _ (fun k (z : Slice U64 × Usize) => z.1.val.length = 1280 ∧ z.2.val = laneStart L.val k ∧
    (∀ s < k, ∀ t < ceilDiv (1280 - s) L.val, nth z.1.val (laneStart L.val s + t) =
      nth sums.val (laneStart L.val s + t) + nth x.val (laneStart L.val s + t) * nth w.val (1 + s)) ∧
    ∀ j, laneStart L.val k ≤ j → nth z.1.val j = nth sums.val j) _ _ _ _ (by simp) ⟨hs, by simp [laneStart], by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro s it it' ⟨y, f⟩ hi nx ⟨l, e, p1, p2⟩
    dsimp only at l e p1 p2
    have top := laneStart_le L.val (by omega) _ hi hL.1
    rw [laneStart_succ, ← e] at top
    simp only [draw.add_lanes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, places_spec]
    refine spec_bind (lane_len L s hL hi) fun len hl => ?_
    refine spec_bind (slice_from y f (by omega)) fun ⟨z, back⟩ ⟨z1, z2⟩ => ?_
    step as ⟨g, hg⟩
    have : g.val ≤ x.length := by show _ ≤ x.val.length; omega
    step as ⟨u, hu, ul⟩
    have ul : u.val.length = len.val := by simp only [Slice.length] at ul; omega
    step as ⟨i2, e2⟩
    rw [aget w i2 (by simp; omega)]
    simp only [bind_tc_ok, add_scaled_eq]
    have wv : (w.val[i2.val]!).val = nth w.val (1 + s.val) := by rw [nth_eq, e2]
    have uv : ∀ t < len.val, nth u.val t = nth x.val (f.val + t) := fun t ht => by
      rw [nth_eq, nth_eq, hu, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
    have zv : ∀ t, nth z.val t = nth sums.val (f.val + t) := fun t => by rw [z1, nth_drop, p2 _ (by omega)]
    have zl : z.val.length = 1280 - f.val := by rw [z1, List.length_drop, l]
    refine spec_bind (add_scaled_spec z u _ (by omega) fun t ht => ?_) fun r ⟨rl, q'⟩ => ?_
    · rw [wv, uv t (by omega), zv, e]; exact hb _ hi t (by omega)
    step as ⟨f', hf'⟩
    have back' (j : ℕ) := nth_back (l := y.val) (r := r.val) (n := f.val) (by omega) (by omega) j
    refine ⟨_, rfl, by rw [z2, List.length_setSlice!, l], by rw [laneStart_succ, ← e, ← hl]; exact hf', fun a ha t ht => ?_, fun j hj => ?_⟩
    · rw [z2, back']
      by_cases c : a = s.val
      · subst c
        rw [← e, if_neg (by omega), Nat.add_sub_cancel_left, q', if_pos (by omega), zv, uv t (by omega), wv]
      · have := laneStart_mono L.val (show a + 1 ≤ s.val by omega)
        rw [laneStart_succ] at this
        rw [if_pos (by omega), p1 a (by omega) t ht]
    · rw [laneStart_succ] at hj
      rw [z2, back', if_neg (by omega), q', if_neg (by omega), zv, Nat.add_zero, show f.val + (j - f.val) = j by omega]
  · rintro it it' ⟨y, f⟩ nx ⟨l, -, p, -⟩
    simp only [draw.add_lanes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l, p⟩

theorem scale_spec {x : frazil.draw.Modulus} {m : ℕ} (h : IsModulus x m) (a c : U64) : draw.scale x a c ⦃ v s => v.val = a.val % m ∧
    s.val = scaled (2 ^ 22) ((((a.val % m : ℕ) : ZMod m), ((c.val % m : ℕ) : ZMod m))) ∧ s.val ≤ 2 ^ 22 ⦄ := by
  unfold draw.scale
  have hr := h.range
  have la : a.val < 2 ^ 64 := a.hBounds
  have lc : c.val < 2 ^ 64 := c.hBounds
  have c22 : frazil.profile.CIRCLE.val = 22 := by simp [frazil.profile.CIRCLE]
  simp only [lift, bind_tc_ok]
  refine spec_bind (divide_spec h _ (by rw [U64.cast_U128_val_eq]; omega)) ?_
  rintro ⟨_, v⟩ ⟨-, hv⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (divide_spec h _ (by rw [U64.cast_U128_val_eq]; omega)) ?_
  rintro ⟨_, w⟩ ⟨-, hw⟩
  rw [U64.cast_U128_val_eq] at hv hw
  have lv : v.val < m := hv ▸ Nat.mod_lt _ (by omega)
  have lw : w.val < m := hw ▸ Nat.mod_lt _ (by omega)
  simp only [Std.uncurry_apply_pair]
  step as ⟨u, hu⟩
  rw [U64.cast_U128_val_eq, c22, Nat.shiftLeft_eq, show U128.size = 2 ^ 128 by simp [U128.size, U128.numBits], Nat.mod_eq_of_lt (by omega)] at hu
  have e := wadd128 u (UScalar.cast .U128 w) (by rw [U64.cast_U128_val_eq]; omega)
  rw [U64.cast_U128_val_eq, hu] at e
  refine spec_bind (divide_spec h _ (by omega)) ?_
  rintro ⟨s, _⟩ ⟨hs, -⟩
  simp only [Std.uncurry_apply_pair, spec_ok]
  refine ⟨hv, ?_, ?_⟩
  · show s.val = _
    rw [hs, e, scaled, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_mod, ← hv, ← hw, Nat.mul_comm]
  · show s.val ≤ _
    rw [hs, e]
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))

theorem cut_spec (ring : Slice U32) : draw.cut ring ⦃ r => nats r.val = (nats ring.val).map (· % 2 ^ 17) ⦄ := by
  unfold draw.cut draw.cut_loop
  have := BITS_val
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun out ⟨_, ol⟩ => ?_
  refine spec_mono (rewrite_loop _ (fun j v => v.val = (ring.val[j]!).val % 2 ^ 17) _ out ol ?_ ?_) fun r ⟨l, p⟩ =>
    nats_ext (by simpa using l) fun j hj => ?_
  · rintro i it it' y hi nx l -
    have hi' : i.val < ring.val.length := by simpa using hi
    simp only [draw.cut_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget ring i hi', lift]
    refine spec_bind (mask_spec _ (by omega)) fun m hm => ?_
    rw [vmut y i (by omega)]
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, this ▸ low_bits _ m hm, rfl⟩
  · rintro it it' y nx
    simp only [draw.cut_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · have hj' : j < ring.val.length := by simpa [l] using hj
    rw [nth_eq, p j (by simpa using hj'), map_at _ (by simpa using hj'), nats_at]

theorem here_spec (l : Slice Usize) (κ s : Usize) (h : 0 < κ.val) : draw.here l κ s ⦃ r => nats r.val = placesIn (nats l.val) κ.val s.val ⦄ := by
  unfold draw.here draw.here_loop
  have big := l.property
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (List.range k).filter ((nats l.val)[·]! % κ.val = s.val)) _ _ _ _
    (by simp) rfl ?_ ?_
  · intro i it it' v hi nx hv
    have hi : i.val < l.val.length := by simpa using hi
    have hl : v.val.length ≤ i.val := by rw [← nats_length, hv]; exact (List.length_filter_le ..).trans (by simp)
    simp only [draw.here_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget l i hi]
    step as ⟨m, hm⟩
    rw [← nats_at] at hm
    rw [List.range_succ, List.filter_append, List.filter_singleton, ← hm, ← hv]
    split <;> rename_i c
    · step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [hw, nats_append, c]; simp [nats]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [decide_eq_false (mt UScalar.eq_of_val_eq c)]; simp⟩
  · intro it it' v nx hv
    simp only [draw.here_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [placesIn] using hv⟩

theorem weights_spec (G : Good σ p) (t : draw.Task) (ht : Ready σ p t) (ring : frazil.draw.OverRing) (slot a : ℕ)
    (hr : WeighsG σ.keys slot ring) (ha : a < σ.keys.sets.val.length) (U : U32) (hU : U.val = σ.set a) (count : Usize)
    (hc : count.val ≤ lanes p + 1) : draw.Task.weights t ring U count ⦃ IsWeights σ slot a count.val ⦄ := by
  obtain ⟨l2, l9, -, -, -, hs⟩ := G.sizes
  have lt : U.val < 2 ^ σ.keys.terms.n.val := hU ▸ hs a ha
  have eP := Frazil.Proof.P_eq
  have h25 := HALF_val
  have h17 := BITS_val
  unfold draw.Task.weights
  refine spec_bind (ht.large U lt) fun x hx => spec_bind (mask_spec _ (by omega)) fun mask em => ?_
  refine spec_bind Frazil.Proof.largeP_spec fun y ey => ?_
  step as ⟨z, ez⟩
  rw [Nat.shiftRight_eq_div_pow, ey, h17] at ez
  have b : x.val * z.val < 2 ^ 110 := by
    have := Nat.mul_lt_mul'' (show x.val < 2 ^ 49 by have := hx.1; omega) (show z.val < 2 ^ 49 by omega); omega
  refine spec_bind (inP.2.2.2.1 x z b) fun whole hw => ?_
  have ew : whole.val = x.val * (P / 2 ^ 17) % P := by
    have := hw.2
    rw [Large.resP, Large.resP, Large.resP, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hw.1, ez] at this
    exact this
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  refine spec_bind (hr U lt) fun w hw' => ?_
  refine spec_bind (Pₘ := fun r : Array U32 16#usize => ∀ s < count.val, IsQ r.val[s]! (phi pointQ (-(s : Fq)) U.val σ.keys.me.val)) ?_
    fun q hq => (spec_ok _).2 ⟨⟨hw'.1, ?_⟩, ?_, ?_, ?_⟩
  · unfold draw.Task.impl.q draw.Task.impl.q_loop
    refine spec_mono (fill_loop _ (fun s v => IsQ v (phi pointQ (-(s : Fq)) U.val σ.keys.me.val)) _ _ _ (by simp) (by simp; omega) ?_ ?_)
      fun r hr s hs => hr.1 s (by simp) hs
    · intro s it it' x _ hs nx _ _
      have l := ht.q.1
      simp only [draw.Task.impl.q_loop.body, nx, bind_tc_ok]
      step as ⟨w, ew⟩
      refine spec_bind (ew ▸ ht.q.2 s.val (by omega) U lt) fun c hc => ?_
      step as ⟨y, ey⟩
      exact ⟨c, hc, by rw [ey]⟩
    · intro it it' x nx
      simp [draw.Task.impl.q_loop.body, nx]
  · simp only [weightOf, ← hU]; exact hw'.2
  · intro s hs; simp only [weightOf, ← hU]; exact hq s hs
  · simp only [weightOf, ← hU]; exact hx
  · show [i3.val, i4.val, i5.val, i6.val] = _
    rw [e3, e5, and_low em, and_low em, e4, e6, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ew, h25]

end Refine.FrazilRobust.Proof.Values
