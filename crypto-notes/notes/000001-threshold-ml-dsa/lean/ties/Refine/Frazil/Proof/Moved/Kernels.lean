import Refine.Frazil.Statement.Moved
import Refine.Frazil.Proof.Sources.Base
import Refine.Frazil.Proof.Profile.Calls
import Refine.SeedEngine.Proof.Fq
import Refine.SeedEngine.Proof.Gr.Lifts
/-! # The sums of products on tiles -/
noncomputable section
namespace Refine.Frazil.Moved
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical
open frazil.profile (Profile)
open frazil.keygen.moved (Masks)
open Refine.SeedEngine.Large (P IsP pointP Fp RedP resP)
open Refine.Frazil.Sources (get_set)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Residue (at_spec slice_at_spec)

abbrev Column := Array U32 8#usize
abbrev Tile := Array (Array U32 256#usize) 8#usize
@[simp] theorem side_val : keygen.moved.SIDE.val = 8 := by simp [keygen.moved.SIDE]
@[simp] theorem tile_val : keygen.moved.TILE.val = 256 := by simp [keygen.moved.TILE]
/-- Lane i of a tile times a column of weights. -/
def dot (x : Tile) (w : Column) (i : ℕ) : ℕ := ∑ k ∈ Finset.range 8, ((x.val[k]!).val[i]!).val * (w.val[k]!).val
theorem put_get {α : Type} [Inhabited α] (l s : List α) (a : ℕ) (h : a + s.length ≤ l.length) (j : ℕ) :
    (l.setSlice! a s)[j]! = if a ≤ j ∧ j < a + s.length then s[j - a]! else l[j]! := by
  split
  · exact List.getElem!_setSlice!_middle _ _ _ _ (by omega)
  · by_cases c : j < a
    · exact List.getElem!_setSlice!_prefix _ _ _ _ c
    · exact List.getElem!_setSlice!_suffix _ _ _ _ (by omega)

theorem add_wide_inner (x : Tile) (w : Column) (i : Usize) (hi : i.val < 256) (s : U64) :
    keygen.moved.add_wide_loop0_loop0 ⟨0#usize, keygen.moved.SIDE⟩ x w i s ⦃ r => r.val = (s.val + dot x w i.val) % 2 ^ 64 ⦄ := by
  unfold keygen.moved.add_wide_loop0_loop0
  refine index_loop _ (fun k (r : U64) => r.val = (s.val + ∑ j ∈ Finset.range k, ((x.val[j]!).val[i.val]!).val * (w.val[j]!).val) % 2 ^ 64)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e h
    rw [side_val] at hk
    simp only [keygen.moved.add_wide_loop0_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (at_spec x k hk) fun a ha => ?_
    refine spec_bind (at_spec a i hi) fun b hb => ?_
    refine spec_bind (at_spec w k hk) fun c hc => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Finset.sum_range_succ, ← Nat.add_assoc, ← ha, ← hb, ← hc, Nat.add_mod, ← h]
    have : b.val * c.val < 2 ^ 64 := by have := b.hBounds; have := c.hBounds; simp only [UScalarTy.numBits] at *; nlinarith
    simp [Large.size64', U64.size, U64.numBits]
  · intro it it' r e h
    simp only [keygen.moved.add_wide_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h, side_val, dot]⟩
theorem add_wide_spec (sums : Slice U64) (a : Usize) (x : Tile) (w : Column) (h : a.val + 256 ≤ sums.val.length) :
    keygen.moved.add_wide sums a x w ⦃ r => r.val.length = sums.val.length ∧ ∀ j, (r.val[j]!).val =
      if a.val ≤ j ∧ j < a.val + 256 then ((sums.val[j]!).val + dot x w (j - a.val)) % 2 ^ 64 else (sums.val[j]!).val ⦄ := by
  have side_is := side_val; have tile_is := tile_val; have both_is := BOTH_val
  have := sums.property
  unfold keygen.moved.add_wide keygen.moved.add_wide_loop0
  step as ⟨b, hb⟩
  rw [tile_val] at hb
  step as ⟨s, back, hs, hl, hback⟩
  have hl : s.val.length = 256 := by simp only [Slice.length] at hl; omega
  have e : keygen.moved.TILE = s.len := by apply UScalar.eq_of_val_eq; simp [hl, tile_val]
  rw [e]
  refine spec_bind (Gaps.slice_loop _ (fun j (v : U64) => v.val = ((s.val[j]!).val + dot x w j) % 2 ^ 64) s ?_ ?_) fun r ⟨lr, pr⟩ => ?_
  · intro i it it' y hi ee ly hy
    simp only [keygen.moved.add_wide_loop0.body, ee, bind_tc_ok]
    refine spec_bind (slice_at_spec y i (by omega)) fun u hu => ?_
    refine spec_bind (add_wide_inner x w i (by omega) u) fun v hv => ?_
    step as ⟨z, hz⟩
    exact ⟨v, by rw [hv, hu, hy], by rw [hz]⟩
  · intro it it' y ee
    simp [keygen.moved.add_wide_loop0.body, ee]
  refine (spec_ok _).2 ⟨by simp [hback], fun j => ?_⟩
  rw [hback, Slice.setSlice!_val, put_get _ _ _ (by omega) j, lr, hl]
  split
  · rw [pr _ (by omega), hs, List.getElem!_slice _ _ _ _ (by omega)]; congr 4; omega
  · rfl
theorem add_rows_spec (sums : Slice U64) (a : Usize) (x : Tile) (w : Slice Column) (ha : a.val + 256 ≤ 2816)
    (h : 2816 * w.val.length ≤ sums.val.length) : keygen.moved.add_rows sums a x w ⦃ r => r.val.length = sums.val.length ∧
      ∀ v, ∀ i < 2816, (r.val[2816 * v + i]!).val = if v < w.val.length ∧ a.val ≤ i ∧ i < a.val + 256
        then ((sums.val[2816 * v + i]!).val + dot x w.val[v]! (i - a.val)) % 2 ^ 64 else (sums.val[2816 * v + i]!).val ⦄ := by
  have side_is := side_val; have tile_is := tile_val; have both_is := BOTH_val
  have := sums.property
  unfold keygen.moved.add_rows keygen.moved.add_rows_loop
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = sums.val.length ∧ ∀ v, ∀ i < 2816, (r.val[2816 * v + i]!).val =
    if v < k ∧ a.val ≤ i ∧ i < a.val + 256 then ((sums.val[2816 * v + i]!).val + dot x w.val[v]! (i - a.val)) % 2 ^ 64
    else (sums.val[2816 * v + i]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' r hk e ⟨l, q⟩
    have hk : k.val < w.val.length := by simpa using hk
    simp only [keygen.moved.add_rows_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    rw [BOTH_val] at hb
    step as ⟨c, hc⟩
    refine spec_bind (slice_at_spec w k hk) fun u hu => ?_
    refine spec_bind (add_wide_spec r c x u (by omega)) fun y ⟨ly, py⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, ly.trans l, fun v i hi => ?_⟩
    rw [py, q v i hi]
    by_cases c1 : v = k.val ∧ a.val ≤ i ∧ i < a.val + 256
    · obtain ⟨rfl, c2, c3⟩ := c1
      rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), hu]; congr 3; omega
    · rw [if_neg (by omega)]
      exact if_congr (by omega) rfl rfl
  · rintro it it' r e h
    simp only [keygen.moved.add_rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem add_narrow_inner (x : Tile) (w : Column) (i : Usize) (hi : i.val < 256) (s : U32) :
    keygen.moved.add_narrow_loop0_loop0 ⟨0#usize, keygen.moved.SIDE⟩ x w i s ⦃ r => r.val = (s.val + dot x w i.val) % 2 ^ 32 ⦄ := by
  unfold keygen.moved.add_narrow_loop0_loop0
  refine index_loop _ (fun k (r : U32) => r.val = (s.val + ∑ j ∈ Finset.range k, ((x.val[j]!).val[i.val]!).val * (w.val[j]!).val) % 2 ^ 32)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e h
    rw [side_val] at hk
    simp only [keygen.moved.add_narrow_loop0_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (at_spec x k hk) fun a ha => ?_
    refine spec_bind (at_spec a i hi) fun b hb => ?_
    refine spec_bind (at_spec w k hk) fun c hc => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Finset.sum_range_succ, ← Nat.add_assoc, ← ha, ← hb, ← hc, Nat.add_mod, ← h]
    simp [U32.size, U32.numBits]
  · intro it it' r e h
    simp only [keygen.moved.add_narrow_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h, side_val, dot]⟩
theorem add_narrow_spec (sums : Slice U32) (a : Usize) (x : Tile) (w : Column) (h : a.val + 256 ≤ sums.val.length) :
    keygen.moved.add_narrow sums a x w ⦃ r => r.val.length = sums.val.length ∧ ∀ j, (r.val[j]!).val =
      if a.val ≤ j ∧ j < a.val + 256 then ((sums.val[j]!).val + dot x w (j - a.val)) % 2 ^ 32 else (sums.val[j]!).val ⦄ := by
  have side_is := side_val; have tile_is := tile_val; have both_is := BOTH_val
  have := sums.property
  unfold keygen.moved.add_narrow keygen.moved.add_narrow_loop0
  step as ⟨b, hb⟩
  rw [tile_val] at hb
  step as ⟨s, back, hs, hl, hback⟩
  have hl : s.val.length = 256 := by simp only [Slice.length] at hl; omega
  have e : keygen.moved.TILE = s.len := by apply UScalar.eq_of_val_eq; simp [hl, tile_val]
  rw [e]
  refine spec_bind (Gaps.slice_loop _ (fun j (v : U32) => v.val = ((s.val[j]!).val + dot x w j) % 2 ^ 32) s ?_ ?_) fun r ⟨lr, pr⟩ => ?_
  · intro i it it' y hi ee ly hy
    simp only [keygen.moved.add_narrow_loop0.body, ee, bind_tc_ok]
    refine spec_bind (slice_at_spec y i (by omega)) fun u hu => ?_
    refine spec_bind (add_narrow_inner x w i (by omega) u) fun v hv => ?_
    step as ⟨z, hz⟩
    exact ⟨v, by rw [hv, hu, hy], by rw [hz]⟩
  · intro it it' y ee
    simp [keygen.moved.add_narrow_loop0.body, ee]
  refine (spec_ok _).2 ⟨by simp [hback], fun j => ?_⟩
  rw [hback, Slice.setSlice!_val, put_get _ _ _ (by omega) j, lr, hl]
  split
  · rw [pr _ (by omega), hs, List.getElem!_slice _ _ _ _ (by omega)]; congr 4; omega
  · rfl
theorem add_planes_spec (sums : Slice U32) (a : Usize) (x : Tile) (w : Slice Column) (ha : a.val + 256 ≤ 2816)
    (h : 2816 * w.val.length ≤ sums.val.length) : keygen.moved.add_planes sums a x w ⦃ r => r.val.length = sums.val.length ∧
      ∀ v, ∀ i < 2816, (r.val[2816 * v + i]!).val = if v < w.val.length ∧ a.val ≤ i ∧ i < a.val + 256
        then ((sums.val[2816 * v + i]!).val + dot x w.val[v]! (i - a.val)) % 2 ^ 32 else (sums.val[2816 * v + i]!).val ⦄ := by
  have side_is := side_val; have tile_is := tile_val; have both_is := BOTH_val
  have := sums.property
  unfold keygen.moved.add_planes keygen.moved.add_planes_loop
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = sums.val.length ∧ ∀ v, ∀ i < 2816, (r.val[2816 * v + i]!).val =
    if v < k ∧ a.val ≤ i ∧ i < a.val + 256 then ((sums.val[2816 * v + i]!).val + dot x w.val[v]! (i - a.val)) % 2 ^ 32
    else (sums.val[2816 * v + i]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' r hk e ⟨l, q⟩
    have hk : k.val < w.val.length := by simpa using hk
    simp only [keygen.moved.add_planes_loop.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    rw [BOTH_val] at hb
    step as ⟨c, hc⟩
    refine spec_bind (slice_at_spec w k hk) fun u hu => ?_
    refine spec_bind (add_narrow_spec r c x u (by omega)) fun y ⟨ly, py⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, ly.trans l, fun v i hi => ?_⟩
    rw [py, q v i hi]
    by_cases c1 : v = k.val ∧ a.val ≤ i ∧ i < a.val + 256
    · obtain ⟨rfl, c2, c3⟩ := c1
      rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), hu]; congr 3; omega
    · rw [if_neg (by omega)]
      exact if_congr (by omega) rfl rfl
  · rintro it it' r e h
    simp only [keygen.moved.add_planes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

end Refine.Frazil.Moved
