import Refine.RimeWider.Proof.Share.Classes.Rows
/-! # The place of each class, and the sums of one polynomial -/
noncomputable section
namespace Refine.RimeWider.Share
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range)
open AllLive.Tie (get_set slice_index vec_index replicate_get)

/-- Place b of row m lies before row m + 1. -/
theorem cell_lt {m b n H : ℕ} (hm : m < H) (hb : b < n) : m * n + b < H * n :=
  lt_of_lt_of_le (by rw [Nat.succ_mul]; omega : m * n + b < (m + 1) * n) (Nat.mul_le_mul_right _ hm)
theorem cell_inj {m b m' b' n : ℕ} (hb : b < n) (hb' : b' < n) : m * n + b = m' * n + b' ↔ m = m' ∧ b = b' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  rcases lt_trichotomy m m' with c | c | c
  · have := cell_lt c hb; omega
  · subst c; omega
  · have := cell_lt c hb'; omega
/-- The words v give, for each held piece and each set, the place of the class among the sums of one polynomial. -/
def Places (G : ℕ) (list held : List U64) (v : List Usize) : Prop := v.length = held.length * list.length ∧
  ∀ m < held.length, ∀ b < list.length, (v[m * list.length + b]!).val = (b * G + meet held list[b]! m - 1) * 256

theorem places_spec (g : Usize) (list held : Slice U64) (hg : g.val ≤ 9) (hl : list.val.length ≤ 24) (hh : held.val.length ≤ 735471)
    (hm : ∀ m < held.val.length, ∀ b < list.val.length, 1 ≤ meet held.val list.val[b]! m ∧ meet held.val list.val[b]! m ≤ g.val) :
    share.places g list held ⦃ v => Places g.val list.val held.val v.val ⦄ := by
  have big : held.val.length * list.val.length ≤ 735471 * 24 := Nat.mul_le_mul hh hl
  unfold share.places share.places_loop0
  dsimp only
  step as ⟨n, hn⟩
  have hn : n.val = held.val.length * list.val.length := by simpa using hn
  refine spec_bind (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize n rfl) fun p ⟨hp, _⟩ => ?_
  refine index_loop _ (fun k (y : alloc.vec.Vec Usize) => y.val.length = held.val.length * list.val.length ∧
    ∀ m < k, ∀ b < list.val.length, (y.val[m * list.val.length + b]!).val = (b * g.val + meet held.val list.val[b]! m - 1) * 256)
    _ _ _ _ (by simp) ⟨by rw [hp, List.length_replicate, hn], by simp⟩ ?_ ?_
  · rintro m it it' y hm' e ⟨ly, hy⟩
    have hm' : m.val < held.val.length := by simpa using hm'
    simp only [share.places_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun (z : alloc.vec.Vec Usize) => z.val.length = held.val.length * list.val.length ∧
      ∀ m' < m.val + 1, ∀ b < list.val.length,
        (z.val[m' * list.val.length + b]!).val = (b * g.val + meet held.val list.val[b]! m' - 1) * 256) ?_
      fun z hz => (spec_ok _).2 ⟨_, rfl, hz⟩
    unfold share.places_loop0_loop0
    refine index_loop _ (fun k (z : alloc.vec.Vec Usize) => z.val.length = held.val.length * list.val.length ∧
      ∀ m', ∀ b < list.val.length, m' < m.val ∨ m' = m.val ∧ b < k →
        (z.val[m' * list.val.length + b]!).val = (b * g.val + meet held.val list.val[b]! m' - 1) * 256)
      _ _ _ _ (by simp) ⟨ly, fun m' b hb c => hy m' (by simpa using c) b hb⟩ ?_ ?_
    · rintro b it it' z hb e ⟨lz, hz⟩
      have hb : b.val < list.val.length := by simpa using hb
      have ⟨k1, k2⟩ := hm m.val hm' b.val hb
      have c1 := cell_lt hm' hb
      have c2 : b.val * g.val ≤ 24 * 9 := Nat.mul_le_mul (by omega) hg
      simp only [share.places_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (slice_index held m hm') fun u hu => spec_bind (slice_index list b hb) fun s hs => ?_
      simp only [lift, bind_tc_ok]
      refine spec_bind (count_ones_spec _) fun k hk => ?_
      have hk : (UScalar.cast .Usize k).val = meet held.val list.val[b.val]! m.val := by
        rw [setOf_and, hu, hs] at hk
        rw [meet, ← hk]; simp
      generalize UScalar.cast .Usize k = k' at hk
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step as ⟨a, ha⟩
      step as ⟨i7, h7⟩
      have h7 : i7.val = m.val * list.val.length := by simpa using h7
      step as ⟨i8, h8⟩
      step as ⟨w, back, _, hback⟩
      refine ⟨_, rfl, by rw [hback]; simpa using lz, fun m' b' hb' c => ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
      split_ifs with d
      · rw [h8, h7, cell_inj hb' hb] at d
        rw [ha, h6, h5, h4, hk, d.1, d.2]
      · rw [h8, h7, cell_inj hb' hb] at d
        exact hz m' b' hb' (by omega)
    · rintro it it' z e ⟨lz, hz⟩
      simp only [share.places_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, lz, fun m' h' b hb => hz m' b hb (by
        have : list.len.val = list.val.length := by simp
        omega)⟩
  · rintro it it' y e ⟨ly, hy⟩
    simp only [share.places_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ly, by simpa using hy⟩

section
variable {G : ℕ} {list held : List U64} (sums : Slice I64) (place : Slice Usize) (count : Usize) (pieces : Slice I32) (l : Usize)
  (hc : count.val = list.length) (hs : sums.val.length = list.length * G * 256) (hp : Places G list held place.val)
  (hq : pieces.val.length = 2816 * held.length) (hl : l.val < 11)
  (hm : ∀ m < held.length, ∀ b < list.length, 1 ≤ meet held list[b]! m ∧ meet held list[b]! m ≤ G)
include hc hs hp hq hl hm
/-- One piece goes to its class in each set. -/
theorem add_piece_rows (m : Usize) (h : m.val < held.length) :
    share.add_rows_loop0_loop0 ⟨0#usize, count⟩ sums place count pieces l m ⦃ y => y.val.length = sums.val.length ∧
      ∀ b < list.length, ∀ k < G, ∀ c < 256, wd y.val ((b * G + k) * 256 + c) ≡ wd sums.val ((b * G + k) * 256 + c) +
        (if meet held list[b]! m.val = k + 1 then wd pieces.val (2816 * m.val + (256 * l.val + c)) else 0) [ZMOD 2 ^ 64] ⦄ := by
  have b1 := place.property
  have b2 := pieces.property
  unfold share.add_rows_loop0_loop0
  refine index_loop _ (fun j (y : Slice I64) => y.val.length = sums.val.length ∧
    ∀ b < list.length, ∀ k < G, ∀ c < 256, wd y.val ((b * G + k) * 256 + c) ≡ wd sums.val ((b * G + k) * 256 + c) +
      (if b < j ∧ meet held list[b]! m.val = k + 1 then wd pieces.val (2816 * m.val + (256 * l.val + c)) else 0) [ZMOD 2 ^ 64])
    _ _ _ _ (by simp) ⟨rfl, fun b _ k _ c _ => by simp⟩ ?_ ?_
  · rintro j it it' y hj e ⟨ly, hy⟩
    have hj : j.val < list.length := hc ▸ hj
    have c1 := cell_lt h hj
    have ⟨k1, k2⟩ := hm m.val h j.val hj
    have c2 := cell_lt (m := j.val) (b := meet held list[j.val]! m.val - 1) (n := G) hj (by omega)
    have lp := hp.1
    simp only [share.add_rows_loop0_loop0.body, e, bind_tc_ok, size_eq]
    refine spec_bind (Usize.mul_spec (x := m) (y := count) (by rw [hc]; omega)) fun i hi => ?_
    rw [hc] at hi
    step as ⟨i1, h1⟩
    refine spec_bind (slice_index place i1 (by omega)) fun a ha => ?_
    have ha : a.val = (j.val * G + (meet held list[j.val]! m.val - 1)) * 256 := by
      rw [ha, h1, hi, hp.2 m.val h j.val hj]; congr 1; omega
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    refine spec_bind (add_row_spec y a pieces i6 (by omega) (by omega)) fun z ⟨lz, hz⟩ =>
      (spec_ok _).2 ⟨_, rfl, by omega, fun b hb k hk c hc' => ?_⟩
    refine (hz _).trans (((hy b hb k hk c hc').add_right _).trans ?_)
    rw [add_assoc]
    refine Int.ModEq.add_left _ ?_
    have inj := cell_inj (m := b) (m' := j.val) hk (show meet held list[j.val]! m.val - 1 < G by omega)
    by_cases d : b = j.val ∧ meet held list[j.val]! m.val = k + 1
    · have e1 : b * G + k = j.val * G + (meet held list[j.val]! m.val - 1) := inj.2 ⟨d.1, by omega⟩
      rw [if_neg (by omega), if_pos (by omega), if_pos ⟨by omega, d.1 ▸ d.2⟩, zero_add]
      congr 2; omega
    · have e1 : b * G + k ≠ j.val * G + (meet held list[j.val]! m.val - 1) := fun e1 => d ⟨(inj.1 e1).1, by have := (inj.1 e1).2; omega⟩
      rw [if_neg (c := a.val ≤ _ ∧ _) (by omega), add_zero]
      by_cases d' : b < j.val ∧ meet held list[b]! m.val = k + 1
      · rw [if_pos d', if_pos ⟨by omega, d'.2⟩]
      · rw [if_neg d', if_neg]
        rintro ⟨u, v⟩
        by_cases w : b = j.val
        · exact d ⟨w, w ▸ v⟩
        · exact d' ⟨by omega, v⟩
  · rintro it it' y e ⟨ly, hy⟩
    simp only [share.add_rows_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ly, fun b hb k hk c hc' => ?_⟩
    have := hy b hb k hk c hc'
    simpa only [hc, hb, true_and] using this

theorem add_rows_spec (n : Usize) (hn : n.val = held.length) (h0 : ∀ c < sums.val.length, wd sums.val c = 0) :
    share.add_rows sums place count n pieces l ⦃ y => y.val.length = sums.val.length ∧ ∀ b < list.length, ∀ k < G, ∀ c < 256,
      wd y.val ((b * G + k) * 256 + c) ≡ classSum held pieces.val list[b]! (k + 1) (256 * l.val + c) [ZMOD 2 ^ 64] ⦄ := by
  unfold share.add_rows share.add_rows_loop0
  refine index_loop _ (fun j (y : Slice I64) => y.val.length = sums.val.length ∧
    ∀ b < list.length, ∀ k < G, ∀ c < 256, wd y.val ((b * G + k) * 256 + c) ≡
      ∑ m ∈ range j with meet held list[b]! m = k + 1, wd pieces.val (2816 * m + (256 * l.val + c)) [ZMOD 2 ^ 64])
    _ _ _ _ (by simp) ⟨rfl, fun b hb k hk c hc' => ?_⟩ ?_ ?_
  · have := cell_lt hb hk
    rw [h0 _ (by omega)]; simp
  · rintro m it it' y hj e ⟨ly, hy⟩
    simp only [share.add_rows_loop0.body, e, bind_tc_ok]
    refine spec_bind (add_piece_rows y place count pieces l hc (ly.trans hs) hp hq hl hm m (hn ▸ hj)) fun z ⟨lz, hz⟩ =>
      (spec_ok _).2 ⟨_, rfl, by omega, fun b hb k hk c hc' => ?_⟩
    refine (hz b hb k hk c hc').trans (((hy b hb k hk c hc').add_right _).trans ?_)
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ]
  · rintro it it' y e ⟨ly, hy⟩
    simp only [share.add_rows_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ly, fun b hb k hk c hc' => by rw [classSum, ← hn]; exact hy b hb k hk c hc'⟩
end
end Refine.RimeWider.Share
