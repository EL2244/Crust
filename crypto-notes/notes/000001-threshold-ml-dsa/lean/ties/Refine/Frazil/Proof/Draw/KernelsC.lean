import Refine.Frazil.Proof.Draw.KernelsB
/-! # Weighted sums of numbers of four bytes -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Rust.Scalar
open Refine.SeedEngine.Proof.Roots (sget vget vmut vmut' set_same set_other rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop)

theorem add_scaled_spec (sums : Slice U64) (x : Slice U32) (w : U32) (h : x.val.length ≤ sums.val.length)
    (hb : ∀ i < x.val.length, nth sums.val i + nth x.val i * w.val < 2 ^ 64) : draw.add_scaled sums x w ⦃ r =>
      r.val.length = sums.val.length ∧ ∀ i, nth r.val i = nth sums.val i + if i < x.val.length then nth x.val i * w.val else 0 ⦄ := by
  unfold draw.add_scaled draw.add_scaled_loop
  refine spec_mono (each_loop _ (fun j (v : U64) => v.val = nth sums.val j + nth x.val j * w.val) _ _ (by simpa using h) ?_ ?_)
    fun r ⟨l, p, q⟩ => ⟨l, fun i => ?_⟩
  · rintro i it it' y hi nx l e
    have hi : i.val < x.val.length := by simpa using hi
    have b := hb _ hi
    simp only [nth, nats_at] at b ⊢
    simp only [draw.add_scaled_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget y i (by omega), sget x i hi, lift, e]
    step as ⟨t, ht⟩
    refine ⟨_, ?_, by rw [ht]⟩
    rw [add_mul64 _ _ _ (by rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]; omega), U32.cast_U64_val_eq, U32.cast_U64_val_eq]
  · rintro it it' y nx
    simp only [draw.add_scaled_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · split
    · rw [nth, nats_at]; exact p i (by simpa using ‹_›)
    · rw [nth, nth, nats_at, nats_at, q i (by simpa using Nat.le_of_not_lt ‹_›), Nat.add_zero]

theorem add_lanes_spec (sums : Slice U64) (x : Slice U32) (L : Usize) (w : Array U32 16#usize) (hL : 2 ≤ L.val ∧ L.val ≤ 11)
    (hs : sums.val.length = ceilDiv 1280 L.val) (hx : x.val.length = 1280 ∧ ∀ i < 1280, nth x.val i < q)
    (hw : ∀ s < L.val, nth w.val (1 + s) < q) (hb : ∀ t < sums.val.length, nth sums.val t + 11 * q ^ 2 < 2 ^ 64) :
    draw.add_lanes sums x L w ⦃ r => r.val.length = sums.val.length ∧ ∀ t < sums.val.length, nth r.val t = nth sums.val t +
      ∑ s ∈ Finset.range L.val with L.val * t + s < 1280, nth x.val (laneStart L.val s + t) * nth w.val (1 + s) ⦄ := by
  unfold draw.add_lanes draw.add_lanes_loop
  refine index_loop _ (fun k (z : Slice U64 × Usize) => z.1.val.length = sums.val.length ∧ z.2.val = laneStart L.val k ∧
    ∀ t < sums.val.length, nth z.1.val t = nth sums.val t +
      ∑ s ∈ Finset.range k with L.val * t + s < 1280, nth x.val (laneStart L.val s + t) * nth w.val (1 + s) ∧
      nth z.1.val t ≤ nth sums.val t + k * q ^ 2) _ _ _ _ (by simp) ⟨rfl, by simp [laneStart], fun t _ => by simp⟩ ?_ ?_
  · rintro s it it' ⟨y, f⟩ hi nx ⟨l, e, p⟩
    dsimp only at l e p
    have top := laneStart_le L.val (by omega) _ hi hL.1
    rw [laneStart_succ, ← e] at top
    simp only [draw.add_lanes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, places_spec]
    refine spec_bind (lane_len L s hL hi) fun len hl => ?_
    step as ⟨g, hg⟩
    have : g.val ≤ x.length := by show _ ≤ x.val.length; omega
    step as ⟨u, hu, ul⟩
    have ul : u.val.length = len.val := by simp only [Slice.length] at ul; omega
    step as ⟨i2, e2⟩
    rw [aget w i2 (by simp; omega)]
    simp only [bind_tc_ok]
    have wv : (w.val[i2.val]!).val = nth w.val (1 + s.val) := by rw [nth, nats_at, e2]
    have uv : ∀ t < len.val, nth u.val t = nth x.val (laneStart L.val s.val + t) := fun t ht => by
      rw [nth, nth, nats_at, nats_at, hu, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, e]
    have small : ∀ t < len.val, nth u.val t * nth w.val (1 + s.val) ≤ q ^ 2 := fun t ht => by
      rw [uv t ht, pow_two]
      exact Nat.mul_le_mul (hx.2 _ (by omega)).le (hw _ hi).le
    have fits : len.val ≤ sums.val.length := by
      rw [hl, hs]; exact Nat.div_le_div_right (by omega)
    have steps : s.val * q ^ 2 + q ^ 2 ≤ 11 * q ^ 2 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    refine spec_bind (add_scaled_spec y u _ (by omega) fun t ht => ?_) fun r ⟨rl, q'⟩ => ?_
    · have := small t (by omega)
      have := (p t (by omega)).2
      have := hb t (by omega)
      rw [wv]; omega
    step as ⟨f', hf'⟩
    refine ⟨_, rfl, by rw [rl, l], by rw [laneStart_succ, ← e, ← hl]; exact hf', fun t ht => ?_⟩
    dsimp only
    have iff := in_lane (L := L.val) (s := s.val) (t := t) (by omega) (by omega)
    obtain ⟨p1, p2⟩ := p t ht
    rw [q' t, ul, wv, Finset.sum_filter, Finset.sum_range_succ, ← Finset.sum_filter, Nat.succ_mul]
    by_cases c : t < len.val
    · have := small t c
      rw [if_pos c, if_pos (iff.1 (hl ▸ c)), ← uv t c]
      omega
    · rw [if_neg c, if_neg (fun d => c (hl ▸ iff.2 d))]
      omega
  · rintro it it' ⟨y, f⟩ nx ⟨l, -, p⟩
    simp only [draw.add_lanes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l, fun t ht => (p t ht).1⟩

theorem add_plane_spec (plane x : Slice U32) (w : U32) (h : plane.val.length ≤ x.val.length) : draw.add_plane plane x w ⦃ r =>
    r.val.length = plane.val.length ∧ ∀ i < plane.val.length, nth r.val i = (nth plane.val i + nth x.val i * w.val) % 2 ^ 32 ⦄ := by
  unfold draw.add_plane draw.add_plane_loop
  refine spec_mono (each_loop _ (fun j (v : U32) => v.val = (nth plane.val j + nth x.val j * w.val) % 2 ^ 32) _ _ (by simp) ?_ ?_)
    fun r ⟨l, p, _⟩ => ⟨l, fun i hi => by rw [nth, nats_at]; exact p i (by simpa using hi)⟩
  · rintro i it it' y hi nx l e
    have hi : i.val < plane.val.length := by simpa using hi
    simp only [nth, nats_at]
    simp only [draw.add_plane_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget y i (by omega), sget x i (by omega), lift, e]
    step as ⟨t, ht⟩
    refine ⟨_, ?_, by rw [ht]⟩
    rw [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, size_eq]
    exact Nat.add_mod_mod ..
  · rintro it it' y nx
    simp only [draw.add_plane_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]

theorem add_planes_spec (planes x : Slice U32) (m : Usize) (w : Array U32 8#usize) (hm : m.val ≤ 8) (hp : planes.val.length = m.val * 256)
    (hx : 256 ≤ x.val.length) : draw.add_planes planes x m w ⦃ r => r.val.length = planes.val.length ∧ ∀ c < m.val, ∀ i < 256,
      nth r.val (256 * c + i) = (nth planes.val (256 * c + i) + nth x.val i * nth w.val c) % 2 ^ 32 ⦄ := by
  unfold draw.add_planes draw.add_planes_loop
  have hN := N_val
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = planes.val.length ∧ ∀ c < m.val, ∀ i < 256, nth r.val (256 * c + i) =
    if c < k then (nth planes.val (256 * c + i) + nth x.val i * nth w.val c) % 2 ^ 32 else nth planes.val (256 * c + i)) _ _ _ _ (by simp)
    ⟨rfl, fun _ _ _ _ => by simp⟩ ?_ ?_
  · rintro c it it' y hc nx ⟨l, p⟩
    simp only [draw.add_planes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, e⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [hN] at e e2
    have : i2.val ≤ y.length := by show _ ≤ y.val.length; omega
    step as ⟨s, back, es, sl, hb⟩
    have sl : s.val.length = 256 := by simp only [Slice.length] at sl; omega
    rw [aget w c (by simp; omega)]
    simp only [bind_tc_ok]
    refine spec_bind (add_plane_spec s x _ (by omega)) fun r ⟨rl, q'⟩ => (spec_ok _).2
      ⟨_, rfl, by rw [hb, Slice.setSlice!_val, List.length_setSlice!, l], fun d hd j hj => ?_⟩
    have old := p d hd j hj
    rw [hb, nth, nats_at, Slice.setSlice!_val]
    rcases lt_trichotomy d c.val with g | rfl | g
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), ← nats_at, ← nth, old, if_pos g, if_pos (by omega)]
    · have := q' j (by omega)
      rw [if_neg (by omega)] at old
      rw [nth, nth, nats_at, nats_at, es, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, e, ← nats_at y.val, ← nth, old] at this
      rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, show 256 * c.val + j - i.val = j by omega, this,
        if_pos (by omega), nth, nth, nth, nats_at w.val]
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), ← nats_at, ← nth, old, if_neg (by omega), if_neg (by omega)]
  · rintro it it' y nx ⟨l, p⟩
    simp only [draw.add_planes_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, l, fun c hc i hi => by rw [p c hc i hi, if_pos hc]⟩

end Refine.Frazil.Draw
