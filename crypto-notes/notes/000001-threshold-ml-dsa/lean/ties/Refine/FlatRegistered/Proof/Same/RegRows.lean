-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegCoset
import Refine.Flat203.Proof.Math.RowBits
import Refine.Flat.Proof.Scalars
/-! # The rows of tree 0 -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate Refine.Flat Refine.Registration aggregate_flat_verify_registered
open Refine.Flat203.Reg (valueAt packRow modOf)
open Common (Bytes)
open Aggregate.Flat (Addr addr)
open Aggregate.Flat.Ring (Stream)
open Refine.Flat203.RowBits

theorem column_count_spec : registered.COLUMNS ⦃ r => r.val = 276 ⦄ := by
  have big := Rust.usize_big
  have h1 : registered.RING_COLUMNS.val = 148 := by simp [registered.RING_COLUMNS]
  have h2 : registered.DIGEST_COLUMNS.val = 128 := by simp [registered.DIGEST_COLUMNS]
  unfold registered.COLUMNS
  step as ⟨r, hr⟩
  omega
theorem field_start (c : Usize) (hc : c.val ≤ 276) : registered.field c ⦃ a _ => a.val = startOf c.val ⦄ := by
  have h1 : registered.RING_COLUMNS.val = 148 := by simp [registered.RING_COLUMNS]
  have h2 : registered.RING_BITS.val = 23 := by simp [registered.RING_BITS]
  have h3 : (UScalar.cast .Usize fp.BITS).val = 41 := by simp [fp.BITS]
  unfold registered.field registered.DIGEST_BITS startOf
  split
  · rename_i c0
    have c1 : c.val < 148 := h1 ▸ c0
    step as ⟨i, hi⟩
    rw [if_pos c1, hi, h2]
  · rename_i c0
    have c1 : ¬ c.val < 148 := h1 ▸ c0
    step as ⟨b, hb⟩
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    rw [if_neg c1, hk, hb, hj, hi, h1, h2, h3]

theorem Lists.get {v : List (alloc.vec.Vec U64)} {len f} (h : Lists v len f) : v.length = 276 ∧
    ∀ a (ha : a < v.length), v[a].val.length = len ∧ ∀ y (hy : y < v[a].val.length), v[a].val[y].val = f a y := by
  have hl : v.length = 276 := by simpa using congrArg List.length h
  refine ⟨hl, fun a ha => ?_⟩
  have e : v[a].val.map (·.val) = (List.range len).map (f a) := by
    have := List.getElem_of_eq h (i := a) (by simpa using ha)
    simpa using this
  refine ⟨by simpa using congrArg List.length e, fun y hy => ?_⟩
  have := List.getElem_of_eq e (i := y) (by simpa using hy)
  simpa using this

theorem leaf_row_spec (v : Slice (alloc.vec.Vec U64)) {f : ℕ → ℕ → ℕ} (hv : Lists v.val 8192 f) (hb : ∀ a y, f a y < modOf a)
    (y : Usize) (h : y.val < 8192) : registered.encode.plain.row v y ⦃ w => wds w.val = packRow fun a => f a y.val ⦄ := by
  obtain ⟨hl, hg⟩ := hv.get
  unfold registered.encode.plain.row registered.encode.plain.row_loop
  step with column_count_spec as ⟨n, hn⟩
  refine Rust.range_loop _ 276 (fun c (w : Array U64 136#usize) => Bits w.val (upTo (fun a => f a y.val) c)) _ _ _ hn (by simp)
    (by rw [Array.repeat_val]; exact (Bits.zero _).congr fun k _ => (upTo_zero _ k).symm) ?_ ?_
  · intro c it it' w hc e hw
    have wl : w.val.length = 136 := w.property
    obtain ⟨l1, g1⟩ := hg c.val (by omega)
    have top : startOf c.val / 64 + 1 < 136 := by unfold startOf; split <;> omega
    simp only [registered.encode.plain.row_loop.body, e, bind_tc_ok]
    step with field_start c hc.le as ⟨a, b, ha⟩
    step as ⟨col, hcol⟩
    step as ⟨x, hx⟩
    have ex : x.val = f c.val y.val := by subst hx hcol; exact g1 _ _
    have xl : x.val < 2 ^ 64 := x.hBounds
    step as ⟨x1, hx1⟩
    step as ⟨s, hs⟩
    step as ⟨wide, hwide⟩
    obtain ⟨b1, b2⟩ := shift_lt xl (show s.val < 64 by omega)
    have ew : wide.val = x.val <<< (a.val % 64) := by rw [hwide, hx1, cast128_val, size128, Nat.mod_eq_of_lt b1, hs]
    step as ⟨lo, hlo⟩
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step as ⟨u1, hu1⟩
    step as ⟨w1, hw1⟩
    step as ⟨hi, hhi⟩
    step as ⟨hi1, hhi1⟩
    step as ⟨j1, hj1⟩
    step as ⟨j2, hj2⟩
    step as ⟨t, ht⟩
    step as ⟨t1, ht1⟩
    step as ⟨w2, hw2⟩
    refine ⟨_, rfl, ?_⟩
    have put := hw.put a.val x.val xl (by omega) u1 t1 (by
      rw [hu1, UScalar.val_or, hlo, cast64_val, ew, hu, ← hj, getElem!_pos]) (by
      rw [ht1, UScalar.val_or, hhi1, cast64_val, hhi, ew, Nat.mod_eq_of_lt (hs ▸ b2), ht, getElem!_pos _ _ (by omega)]
      simp only [hw1, Array.set_val_eq, hj2, hj1]
      rw [List.getElem_set_ne (by omega)])
    rw [hw2, hw1, Array.set_val_eq, Array.set_val_eq, hj2, hj1, hj]
    refine put.congr fun k _ => ?_
    rw [ha, ex]
    exact upTo_succ (v := fun a => f a y.val) hc (hb _ _) k
  · intro it w e hw
    have wl : w.val.length = 136 := w.property
    simp only [registered.encode.plain.row_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [packRow, wl]) fun j h1 h2 => ?_⟩
    have hj : j < w.val.length := by simpa using h1
    have := hw.word hj
    simp only [upTo_all] at this
    simp only [wds, packRow, List.getElem_map, List.getElem_range, ← this]
    apply Fin.ext
    rw [getElem!_pos w.val j hj, Fin.val_ofNat, wd_val]
    exact (Nat.mod_eq_of_lt w.val[j].hBounds).symm

theorem rows_spec (v : Slice (alloc.vec.Vec U64)) {f : ℕ → ℕ → ℕ} (hv : Lists v.val 8192 f) (hb : ∀ a y, f a y < modOf a)
    (block : Usize) (h : block.val < 128) : registered.encode.plain.rows v block ⦃ w =>
      wds w.val = (List.range 64).flatMap fun t => packRow fun a => f a (64 * block.val + t) ⦄ := by
  have big := Rust.usize_big
  have hB : registered.encode.BLOCK ⦃ r => r.val = 64 ⦄ := by
    unfold registered.encode.BLOCK
    exact spec_mono (one_shl _ (by simp [registered.LOG_PLACES])) fun r hr => by simpa [registered.LOG_PLACES] using hr
  have hL : registered.LEAF_WORDS.val = 136 := by simp [registered.LEAF_WORDS]
  unfold registered.encode.plain.rows registered.encode.plain.rows_loop
  step with hB as ⟨b, hb1⟩
  step as ⟨c, hc⟩
  step with hB as ⟨n, hn⟩
  refine Rust.range_loop _ 64 (fun t (w : alloc.vec.Vec U64) => w.val.length = 136 * t ∧
    wds w.val = (List.range t).flatMap fun t => packRow fun a => f a (64 * block.val + t)) _ _ _ hn (by simp) (by simp [wds]) ?_ ?_
  · rintro t it it' w ht e ⟨h1, h2⟩
    simp only [registered.encode.plain.rows_loop.body, e, bind_tc_ok]
    step with hB as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    rw [hi] at hi1
    step as ⟨i2, hi2⟩
    step with leaf_row_spec v hv hb i2 (by omega) as ⟨a, ha⟩
    have al : a.val.length = 136 := a.property
    step as ⟨s, hs⟩
    have sv : s.val = a.val := by rw [hs, Rust.to_slice_val]
    step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) w s (by rw [sv]; omega) as ⟨w1, hw1⟩
    refine ⟨_, rfl, by rw [hw1, sv, List.length_append]; omega, ?_⟩
    rw [List.range_succ, List.flatMap_append, ← h2, List.flatMap_singleton, hw1, sv, wds, List.map_append]
    exact congrArg _ (by rw [← hi1, ← hi2]; exact ha)
  · rintro it w e ⟨_, h2⟩
    simp only [registered.encode.plain.rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩

end Refine.FlatRegistered.Code
