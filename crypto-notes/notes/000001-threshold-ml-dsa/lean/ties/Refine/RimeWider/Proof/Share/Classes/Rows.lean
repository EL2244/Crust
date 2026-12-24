import Refine.RimeWider.Proof.Share.Base
/-! # Rows of 256 words: clearing, adding and moving -/
noncomputable section
namespace Refine.RimeWider.Share
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (get_set slice_index vec_index slice_range range_get splice_get)

theorem slice_range_mut {T : Type} (v : Slice T) (a b : Usize) (h : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩
      ⦃ y back => y.val = (v.val.drop a.val).take (b.val - a.val) ∧
        ∀ z : Slice T, z.val.length = b.val - a.val → (back z).val = v.val.take a.val ++ z.val ++ v.val.drop b.val ⦄ := by
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ v h hb) ?_
  rintro ⟨y, back⟩ ⟨h1, -, h2⟩
  refine ⟨h1, fun z hz => ?_⟩
  show (back z).val = _
  have e : min z.val.length (v.val.length - a.val) = z.val.length := by omega
  rw [h2 z, Slice.setSlice!, Slice.from_val, List.setSlice!]
  show List.take _ v.val ++ List.take (min z.val.length (v.val.length - a.val)) _ ++
    List.drop (a.val + min z.val.length (v.val.length - a.val)) v.val = _
  rw [e, List.take_length, show a.val + z.val.length = b.val by omega]
theorem size_eq : share.SIZE = ok 2816#usize := by
  obtain ⟨n, e, h⟩ := spec_imp_exists SIZE_spec
  rw [e]; congr 1; scalar_tac
theorem wd_set {ty : IScalarTy} (v : List (IScalar ty)) (i j : ℕ) (x : IScalar ty) (h : i < v.length) :
    wd (v.set i x) j = if j = i then x.val else wd v j := by
  unfold wd; rw [get_set _ _ _ _ h]; split_ifs <;> rfl

theorem clear_spec (v : Slice I64) : share.clear v ⦃ y => y.val.length = v.val.length ∧ ∀ c < v.val.length, wd y.val c = 0 ⦄ := by
  unfold share.clear share.clear_loop
  refine index_loop _ (fun k (y : Slice I64) => y.val.length = v.val.length ∧ ∀ c < k, wd y.val c = 0) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' y hi e ⟨hl, hy⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [share.clear_loop.body, e, bind_tc_ok]
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by rw [hs]; simpa using hl, fun c hc => ?_⟩
    rw [hs, Slice.set_val_eq, wd_set _ _ _ _ (by omega)]
    split_ifs with d
    · rfl
    · exact hy c (by omega)
  · rintro it it' y e ⟨hl, hy⟩
    simp only [share.clear_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl, by simpa using hy⟩

theorem add_row_loop_spec (s : Slice I64) (p : Slice I32) (hs : s.val.length = 256) (hp : p.val.length = 256) :
    share.add_row_loop ⟨0#usize, 256#usize⟩ s p
      ⦃ y => y.val.length = 256 ∧ ∀ c < 256, wd y.val c ≡ wd s.val c + wd p.val c [ZMOD 2 ^ 64] ⦄ := by
  unfold share.add_row_loop
  refine index_loop _ (fun k (y : Slice I64) => y.val.length = 256 ∧ (∀ c < k, wd y.val c ≡ wd s.val c + wd p.val c [ZMOD 2 ^ 64]) ∧
    ∀ c, k ≤ c → wd y.val c = wd s.val c) _ _ _ _ (by simp) ⟨hs, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' y hi e ⟨hl, h1, h2⟩
    have hi : i.val < 256 := by simpa using hi
    simp only [share.add_row_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_index y i (by omega)) fun a ha => spec_bind (slice_index p i (by omega)) fun b hb => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨z, hz⟩
    refine ⟨_, rfl, by rw [hz]; simpa using hl, fun c hc => ?_, fun c hc => ?_⟩
    · rw [hz, Slice.set_val_eq, wd_set _ _ _ _ (by omega)]
      split_ifs with d
      · refine (AllLive.Tie.add64 _ _).trans ?_
        rw [d, ← h2 i.val le_rfl, ha, hb]
        simp [wd]
      · exact h1 c (by omega)
    · rw [hz, Slice.set_val_eq, wd_set _ _ _ _ (by omega), if_neg (by omega)]
      exact h2 c (by omega)
  · rintro it it' y e ⟨hl, h1, -⟩
    simp only [share.add_row_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl, by simpa using h1⟩

theorem add_row_spec (sums : Slice I64) (a : Usize) (pieces : Slice I32) (f : Usize) (ha : a.val + 256 ≤ sums.val.length)
    (hf : f.val + 256 ≤ pieces.val.length) : share.add_row sums a pieces f ⦃ y => y.val.length = sums.val.length ∧ ∀ j,
      wd y.val j ≡ wd sums.val j + (if a.val ≤ j ∧ j < a.val + 256 then wd pieces.val (f.val + (j - a.val)) else 0) [ZMOD 2 ^ 64] ⦄ := by
  have b1 := sums.property
  have b2 := pieces.property
  unfold share.add_row
  step as ⟨i, hi⟩
  refine spec_bind (slice_range_mut sums a i (by omega) (by omega)) ?_
  rintro ⟨s, back⟩ ⟨h1, h2⟩
  step as ⟨i1, hi1⟩
  refine spec_bind (slice_range pieces f i1 (by omega) (by omega)) fun p hp => ?_
  have ls : s.val.length = 256 := by rw [h1, List.length_take, List.length_drop]; omega
  have lp : p.val.length = 256 := by rw [hp, List.length_take, List.length_drop]; omega
  refine spec_bind (add_row_loop_spec s p ls lp) fun y ⟨ly, hy⟩ => (spec_ok _).2 ?_
  have e := h2 y (by omega)
  refine ⟨by rw [e]; simp only [List.length_append, List.length_take, List.length_drop]; omega, fun j => ?_⟩
  rw [wd, e, splice_get _ _ (by omega) (by omega)]
  by_cases c : a.val ≤ j ∧ j < a.val + 256
  · rw [if_pos (by omega), if_pos c]
    have k := hy (j - a.val) (by omega)
    rw [wd, wd, wd, h1, hp, range_get _ _ _ _ (by omega), range_get _ _ _ _ (by omega), show a.val + (j - a.val) = j by omega] at k
    exact k
  · rw [if_neg (by omega), if_neg c, add_zero]; rfl

theorem move_rows_spec (out sums : Slice I64) (count l : Usize) (ho : out.val.length = count.val * 2816)
    (hs : sums.val.length = count.val * 256) (hl : l.val < 11) : share.move_rows out sums count l
      ⦃ y => y.val.length = out.val.length ∧ ∀ t < count.val, ∀ c < 2816,
        wd y.val (t * 2816 + c) = if c / 256 = l.val then wd sums.val (t * 256 + c % 256) else wd out.val (t * 2816 + c) ⦄ := by
  have b1 := out.property
  have b2 := sums.property
  unfold share.move_rows share.move_rows_loop
  refine index_loop _ (fun k (y : Slice I64) => y.val.length = out.val.length ∧ ∀ t, ∀ c < 2816,
    wd y.val (t * 2816 + c) = if t < k ∧ c / 256 = l.val then wd sums.val (t * 256 + c % 256) else wd out.val (t * 2816 + c))
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' y hi e ⟨ly, hy⟩
    simp only [share.move_rows_loop.body, e, bind_tc_ok, size_eq]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    refine spec_bind (slice_range_mut y i3 i8 (by omega) (by omega)) ?_
    rintro ⟨s, back⟩ ⟨g1, g2⟩
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    refine spec_bind (slice_range sums i9 i11 (by omega) (by omega)) fun p hp => ?_
    have ls : s.val.length = 256 := by rw [g1, List.length_take, List.length_drop]; omega
    have lp : p.val.length = 256 := by rw [hp, List.length_take, List.length_drop]; omega
    step as ⟨s2, hs2⟩
    subst hs2
    have e2 := g2 s2 (by omega)
    refine ⟨_, rfl, by rw [e2]; simp only [List.length_append, List.length_take, List.length_drop]; omega, fun t c hc => ?_⟩
    rw [wd, e2, splice_get _ _ (by omega) (by omega)]
    by_cases d : t = i.val ∧ c / 256 = l.val
    · rw [if_pos (by omega), if_pos (by omega), hp, range_get _ _ _ _ (by omega), wd]
      congr 2; omega
    · rw [if_neg (by omega)]
      have k := hy t c hc
      rw [wd] at k
      rw [k]
      by_cases d' : t < i.val ∧ c / 256 = l.val
      · rw [if_pos d', if_pos (by omega)]
      · rw [if_neg d', if_neg (by omega)]
  · rintro it it' y e ⟨ly, hy⟩
    simp only [share.move_rows_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ly, fun t ht c hc => ?_⟩
    rw [hy t c hc]; simp only [ht, true_and]
end Refine.RimeWider.Share
