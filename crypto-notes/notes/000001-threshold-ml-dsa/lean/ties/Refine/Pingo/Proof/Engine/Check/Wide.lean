import Refine.Pingo.Proof.Engine.Check.Right
import Refine.Pingo.Proof.Engine.Gather
/-! # Products of runs -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open ControlFlow Rust.Scalar
variable (τ : Tower)

def pl (p : List Run) (c k : ℕ) : τ.E := plane τ (at2 p c k)
theorem pl_set {M : Usize} (p : Std.Array Run M) (c : Usize) (hc : c.val < M.val) (r : Run) (d k : ℕ) :
    pl τ (p.set c r).val d k = if d = c.val then plane τ (r.val[k]!).val else pl τ p.val d k := by
  rw [pl, at2, Sq.set_get _ _ _ _ hc]; split_ifs <;> rfl
theorem xor_plane (a b : Run) : check.xor a b ⦃ r => ∀ k < 32, plane τ (r.val[k]!).val = plane τ (a.val[k]!).val + plane τ (b.val[k]!).val ⦄ :=
  spec_mono (xor_spec a b) fun r hr k hk => by rw [hr k hk, plane_xor]

theorem last_halving_spec (tw : Std.Array Run 6#usize) (out : Std.Array Run 27#usize) (s : Usize) (hs : s.val ≤ 18) :
    check.last_halving tw out s ⦃ r => ∀ l, ∀ k < 32, pl τ r.val l k = if s.val ≤ l ∧ l < s.val + 9 then
      half τ 1 ((l - s.val) % 3) (fun i => pl τ tw.val (2 * ((l - s.val) / 3) + i) k) 0 else pl τ out.val l k ⦄ := by
  unfold check.last_halving check.last_halving_loop
  refine index_loop _ (fun j (q : Std.Array Run 27#usize) => ∀ l, ∀ k < 32, pl τ q.val l k = if s.val ≤ l ∧ l < s.val + 3 * j then
    half τ 1 ((l - s.val) % 3) (fun i => pl τ tw.val (2 * ((l - s.val) / 3) + i) k) 0 else pl τ out.val l k) _ _ _ _ (by simp)
    (fun l k _ => (if_neg (by simp)).symm) ?_ ?_
  · intro h it it' q hh e g
    replace hh : h.val < 3 := hh
    obtain ⟨i, e1, v1⟩ := mulU 2#usize h (by simp; omega)
    obtain ⟨i1, e2, v2⟩ := mulU 3#usize h (by simp; omega)
    replace v1 : i.val = 2 * h.val := v1
    replace v2 : i1.val = 3 * h.val := v2
    obtain ⟨i2, e3, v3⟩ := addU s i1 (by omega)
    obtain ⟨i4, e4, v4⟩ := addU i 1#usize (by simp; omega)
    obtain ⟨i7, e5, v5⟩ := addU i2 1#usize (by simp; omega)
    obtain ⟨i11, e6, v6⟩ := addU i2 2#usize (by simp; omega)
    replace v4 : i4.val = i.val + 1 := v4
    replace v5 : i7.val = i2.val + 1 := v5
    replace v6 : i11.val = i2.val + 2 := v6
    have b2 : i2.val < (27#usize).val := by simp; omega
    have b7 : i7.val < (27#usize).val := by simp; omega
    have b11 : i11.val < (27#usize).val := by simp; omega
    simp only [check.last_halving_loop.body, e, bind_tc_ok, uncurry_apply_pair, e1, e2, e3, e4, e5, e6, getA tw i (by simp; omega),
      getA tw i4 (by simp; omega), updA _ _ _ b2, updA _ _ _ b7, updA _ _ _ b11, mutA _ _ b11]
    step with xor_plane τ as ⟨u, hu⟩
    refine ⟨_, rfl, fun l k hk => ?_⟩
    rw [pl_set τ _ _ b11, pl_set τ _ _ b11, pl_set τ _ _ b7, pl_set τ _ _ b2, hu k hk, Sq.set_get _ _ _ _ b11, if_pos rfl, g l k hk]
    by_cases c : l = i11.val
    · rw [if_pos c, if_pos (by omega), show (l - s.val) % 3 = 2 by omega, show (l - s.val) / 3 = h.val by omega]
      simp [half, pl, at2, v1, v4]
    · rw [if_neg c, if_neg c]
      by_cases c' : l = i7.val
      · rw [if_pos c', if_pos (by omega), show (l - s.val) % 3 = 1 by omega, show (l - s.val) / 3 = h.val by omega]
        simp [half, pl, at2, v1, v4]
      · rw [if_neg c']
        by_cases c'' : l = i2.val
        · rw [if_pos c'', if_pos (by omega), show (l - s.val) % 3 = 0 by omega, show (l - s.val) / 3 = h.val by omega]
          simp [half, pl, at2, v1]
        · rw [if_neg c'']; simp only [show s.val ≤ l ∧ l < s.val + 3 * (h.val + 1) ↔ s.val ≤ l ∧ l < s.val + 3 * h.val by omega]
  · intro it it' q e g
    simp only [check.last_halving_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, g⟩

theorem runs_expand_spec (x : Runs) : check.expand x ⦃ r => ∀ l < 27, ∀ k < 32, pl τ r.val l k = leafOf τ (fun c => pl τ x.val c k) l ⦄ := by
  have l0 (four : Std.Array Run 12#usize) (h : ∀ j < 8, four.val[j]! = x.val[j]!) : check.expand_loop0 ⟨0#usize, 4#usize⟩ x four ⦃ r =>
      ∀ j < 12, ∀ k < 32, pl τ r.val j k = half τ 4 (j / 4) (fun c => pl τ x.val c k) (j % 4) ⦄ := by
    unfold check.expand_loop0
    refine index_loop _ (fun n (q : Std.Array Run 12#usize) => ∀ j < 8 + n, ∀ k < 32,
      pl τ q.val j k = half τ 4 (j / 4) (fun c => pl τ x.val c k) (j % 4)) _ _ _ _ (by simp) (fun j hj k _ => ?_) ?_ ?_
    · replace hj : j < 8 := hj
      rw [pl, at2, h j hj]; interval_cases j <;> simp [half, pl, at2]
    · intro i it it' q hi e g
      replace hi : i.val < 4 := hi
      obtain ⟨i1, e1, v1⟩ := addU 8#usize i (by simp; omega)
      obtain ⟨i3, e3, v3⟩ := addU 4#usize i (by simp; omega)
      replace v1 : i1.val = 8 + i.val := v1
      replace v3 : i3.val = 4 + i.val := v3
      have b1 : i1.val < (12#usize).val := by simp; omega
      simp only [check.expand_loop0.body, e, bind_tc_ok, uncurry_apply_pair, e1, e3, getA x i (by simp; omega), getA x i3 (by simp; omega),
        updA _ _ _ b1, mutA _ _ b1]
      step with xor_plane τ as ⟨u, hu⟩
      refine ⟨_, rfl, fun j hj k hk => ?_⟩
      rw [pl_set τ _ _ b1, pl_set τ _ _ b1, hu k hk, Sq.set_get _ _ _ _ b1, if_pos rfl]
      split_ifs with c
      · rw [show j / 4 = 2 by omega, show j % 4 = i.val by omega]; simp [half, pl, at2, v3]
      · exact g j (by omega) k hk
    · intro it it' q e g
      simp only [check.expand_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, g⟩
  unfold check.expand
  step as ⟨s, back, s1, s2, s3⟩
  simp only [lift, bind_tc_ok]
  step as ⟨u, hu⟩
  step with l0 (back u) (fun j hj => by
    rw [s3, hu, setSlice_bang _ _ _ _ (by simp), if_pos (by simp; omega)]; simp) as ⟨four, h4⟩
  unfold check.expand_loop1
  refine index_loop _ (fun n (q : Std.Array Run 27#usize) => ∀ l < 9 * n, ∀ k < 32, pl τ q.val l k = leafOf τ (fun c => pl τ x.val c k) l)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro g it it' q hg e h
    replace hg : g.val < 3 := hg
    obtain ⟨i, e1, v1⟩ := mulU 4#usize g (by simp; omega)
    replace v1 : i.val = 4 * g.val := v1
    obtain ⟨i2, e2, v2⟩ := addU i 1#usize (by simp; omega)
    obtain ⟨i4, e3, v3⟩ := addU i 2#usize (by simp; omega)
    obtain ⟨i6, e4, v4⟩ := addU i 3#usize (by simp; omega)
    obtain ⟨i14, e5, v5⟩ := mulU 9#usize g (by simp; omega)
    replace v2 : i2.val = i.val + 1 := v2
    replace v3 : i4.val = i.val + 2 := v3
    replace v4 : i6.val = i.val + 3 := v4
    replace v5 : i14.val = 9 * g.val := v5
    have b4 : (4#usize).val < (6#usize).val := by decide
    have b5 : (5#usize).val < (6#usize).val := by decide
    simp only [check.expand_loop1.body, e, bind_tc_ok, uncurry_apply_pair, e1, e2, e3, e4, e5, getA four i (by simp; omega),
      getA four i2 (by simp; omega), getA four i4 (by simp; omega), getA four i6 (by simp; omega), mutA _ _ b4]
    step with xor_plane τ as ⟨a8, h8⟩
    simp only [mutA _ _ b5, bind_tc_ok, uncurry_apply_pair]
    step with xor_plane τ as ⟨a11, h11⟩
    step with last_halving_spec τ _ q i14 (by omega) as ⟨r, hr⟩
    refine ⟨_, rfl, fun l hl k hk => ?_⟩
    rw [hr l k hk]
    split_ifs with c
    · have f (j) (hj : j < 4) : pl τ four.val (4 * g.val + j) k = half τ 4 g.val (fun c => pl τ x.val c k) j := by
        rw [h4 _ (by omega) k hk, show (4 * g.val + j) / 4 = g.val by omega, show (4 * g.val + j) % 4 = j by omega]
      have t (j) (hj : j < 6) : pl τ (((Array.make 6#usize [four.val[i.val]!, four.val[i2.val]!, four.val[i4.val]!, four.val[i6.val]!, four.val[i.val]!,
          four.val[i2.val]!]).set 4#usize a8).set 5#usize a11).val j k = half τ 2 (j / 2) (half τ 4 g.val fun c => pl τ x.val c k) (j % 2) := by
        rw [pl_set τ _ _ b5, pl_set τ _ _ b4, h11 k hk, h8 k hk, Sq.set_get _ _ _ _ b4]
        rw [half, ← f _ (by omega), ← f _ (by omega)]
        interval_cases j <;> simp [pl, at2, Array.make, v1, v2, v3, v4]
      rw [leafOf, show l / 9 = g.val by omega, show l % 3 = (l - i14.val) % 3 by omega, show l / 3 % 3 = (l - i14.val) / 3 by omega]
      generalize hu : (l - i14.val) / 3 = u
      have : u < 3 := by omega
      simp only [half, t (2 * u + 0) (by omega), t (2 * u + (1 + 0)) (by omega), show (2 * u + 0) / 2 = u by omega, show (2 * u + 0) % 2 = 0 by omega,
        show (2 * u + (1 + 0)) / 2 = u by omega, show (2 * u + (1 + 0)) % 2 = 1 + 0 by omega]
    · exact h l (by omega) k hk
  · intro it it' q e g
    simp only [check.expand_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, g⟩

abbrev Quad := Std.Array (Std.Array U64 4#usize) 4#usize
/-- The sum over the four classes in column k. -/
def clsSum (s : Quad) (k : ℕ) : τ.E := ∑ r ∈ range 4, cls τ r (at2 s.val r k)
theorem clsSum_zero (k) (hk : k < 4) : clsSum τ (Array.repeat 4#usize (Array.repeat 4#usize 0#u64)) k = 0 :=
  Finset.sum_eq_zero fun r hr => by rw [at2_rep _ _ (Finset.mem_range.1 hr) hk]; exact cls_zero ..
theorem quad_len (s : Quad) : s.val.length = 4 := s.property

theorem add_parts_spec (sums : Quad) (x y : Slice U32) (hx : 4 ≤ x.val.length) (hy : 4 ≤ y.val.length) : check.add_parts sums x y ⦃ r =>
    ∀ k < 4, clsSum τ r k = clsSum τ sums k + plane τ (x.val[k]!).val * plane τ (y.val[k]!).val ⦄ := by
  let P (a : Quad) (x : Slice U32) (i k : ℕ) := at2 a.val i k = part (x.val[k]!).val i * 2 ^ i
  have l0 (a b : Quad) : check.add_parts_loop0 ⟨0#usize, 4#usize⟩ x y a b ⦃ a b => ∀ i < 4, ∀ k < 4, P a x i k ∧ P b y i k ⦄ := by
    unfold check.add_parts_loop0
    refine index_loop _ (fun n (q : Quad × Quad) => ∀ i < n, ∀ k < 4, P q.1 x i k ∧ P q.2 y i k) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨a, b⟩ hi e g
      have hi4 : i.val < 4 := hi
      obtain ⟨m0, e1, h1, -⟩ := spec_imp_exists (U64.ShiftRight_IScalar_spec ext.HOLES 32#i32 (by decide) (by decide))
      obtain ⟨m, e2, h2, -⟩ := spec_imp_exists (U64.ShiftLeft_spec m0 i (by omega))
      have hm : Holes m.val i.val 32 := by
        rw [h2, h1, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], ext.HOLES]; exact (holes_all _ hi4).2
      have inner : check.add_parts_loop0_loop0 ⟨0#usize, 4#usize⟩ x y a b i ⦃ a b => ∀ j < i.val + 1, ∀ k < 4, P a x j k ∧ P b y j k ⦄ := by
        unfold check.add_parts_loop0_loop0
        refine index_loop _ (fun n (q : Quad × Quad) => ∀ j k, k < 4 → j < i.val ∨ j = i.val ∧ k < n → P q.1 x j k ∧ P q.2 y j k) _ _ _ _ (by simp)
          (fun j k hk c => g j (by simpa using c) k hk) ?_ ?_
        · rintro k it it' ⟨a, b⟩ hk e g
          have hk4 : k.val < 4 := hk
          simp only [check.add_parts_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, e1, e2, getS x k (by omega), getS y k (by omega),
            mutA _ _ hi, updA _ _ _ hk, spec_ok]
          refine ⟨_, rfl, fun j n hn c => ?_⟩
          simp only [P, Array.set_val_eq]
          rw [at2_set _ _ (by rw [quad_len]; omega) _ hk, at2_set _ _ (by rw [quad_len]; omega) _ hk]
          split_ifs with s
          · rw [wide_part _ _ hi4 hm, wide_part _ _ hi4 hm, s.1, s.2]; exact ⟨rfl, rfl⟩
          · exact g j n hn (by omega)
        · rintro it it' ⟨a, b⟩ e g
          simp only [check.add_parts_loop0_loop0.body, e, bind_tc_ok, spec_ok]
          exact ⟨_, rfl, fun j hj k hk => g j k hk (by simp; omega)⟩
      simp only [check.add_parts_loop0.body, e, bind_tc_ok]
      step with inner as ⟨a1, b1, h⟩
      exact ⟨_, rfl, h⟩
    · rintro it it' ⟨a, b⟩ e g
      simp only [check.add_parts_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, g⟩
  unfold check.add_parts
  step with l0 as ⟨a, b, hab⟩
  let t (k r i : ℕ) := cls τ r (part (x.val[k]!).val i * 2 ^ i * (part (y.val[k]!).val ((r + 4 - i) % 4) * 2 ^ ((r + 4 - i) % 4)))
  have l3 (r i : Usize) (hr : r.val < (4#usize).val) (hi : i.val < (4#usize).val) (s : Quad) :
      check.add_parts_loop1_loop0_loop0 ⟨0#usize, 4#usize⟩ s a b r i ⦃ q => ∀ k < 4, clsSum τ q k = clsSum τ s k + t k r.val i.val ⦄ := by
    have hr4 : r.val < 4 := hr
    have hi4 : i.val < 4 := hi
    obtain ⟨i2, e1, v1⟩ := addU r 4#usize (by simp; omega)
    replace v1 : i2.val = r.val + 4 := v1
    obtain ⟨i3, e2, v2⟩ := subU i2 i (by omega)
    obtain ⟨i4, e3, v3⟩ := spec_imp_exists (Usize.rem_spec i3 (y := 4#usize) (by simp))
    replace v3 : i4.val = (r.val + 4 - i.val) % 4 := by rw [v3, v2, v1]; rfl
    unfold check.add_parts_loop1_loop0_loop0
    refine index_loop _ (fun n (q : Quad) => ∀ k < 4, clsSum τ q k = clsSum τ s k + if k < n then t k r.val i.val else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' q hk e g
      have hk4 : k.val < 4 := hk
      simp only [check.add_parts_loop1_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, e1, e2, e3, getA _ _ hi, getA _ _ hk, getA _ _ hr,
        getA b i4 (by simp; omega), mutA _ _ hr, updA _ _ _ hk, spec_ok]
      refine ⟨_, rfl, fun j hj => ?_⟩
      have pa : ((a.val[i.val]!).val[k.val]!).val = _ := (hab _ hi4 _ hk4).1
      have pb : ((b.val[i4.val]!).val[k.val]!).val = _ := (hab i4.val (by omega) _ hk4).2
      have := at2_xo q.val r.val (by rw [quad_len]; omega) k hk (core.num.U64.wrapping_mul (a.val[i.val]!).val[k.val]! (b.val[i4.val]!).val[k.val]!)
      rw [wmul _ _ (pa ▸ part_lt _ _ hi4) (pb ▸ part_lt _ _ (by omega)), pa, pb] at this
      have e' : clsSum τ (q.set r ((q.val[r.val]!).set k ((q.val[r.val]!).val[k.val]! ^^^
          core.num.U64.wrapping_mul (a.val[i.val]!).val[k.val]! (b.val[i4.val]!).val[k.val]!))) j = clsSum τ q j + if j = k.val then t j r.val i.val else 0 := by
        rw [clsSum, clsSum, Array.set_val_eq]
        refine (Finset.sum_congr rfl fun u _ => congrArg (cls τ u) (this u j)).trans ?_
        split_ifs with c
        · subst c
          rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hr4), ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hr4), if_pos ⟨rfl, rfl⟩, cls_xor,
            Finset.sum_congr rfl fun u hu => by rw [if_neg fun h => (Finset.mem_erase.1 hu).1 h.1], v3]
          ring
        · simp [c]
      rw [e', g j hj, add_assoc]
      congr 1
      split_ifs <;> first | omega | simp
    · intro it it' q e g
      simp only [check.add_parts_loop1_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun k hk => (g k hk).trans (by rw [if_pos (show k < (4#usize).val from hk)])⟩
  have l2 (r : Usize) (hr : r.val < (4#usize).val) (s : Quad) : check.add_parts_loop1_loop0 ⟨0#usize, 4#usize⟩ s a b r ⦃ q =>
      ∀ k < 4, clsSum τ q k = clsSum τ s k + ∑ i ∈ range 4, t k r.val i ⦄ := by
    unfold check.add_parts_loop1_loop0
    refine index_loop _ (fun n (q : Quad) => ∀ k < 4, clsSum τ q k = clsSum τ s k + ∑ i ∈ range n, t k r.val i) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' q hi e g
      simp only [check.add_parts_loop1_loop0.body, e, bind_tc_ok]
      step with l3 r i hr hi q as ⟨u, hu⟩
      exact ⟨_, rfl, fun k hk => by rw [hu k hk, g k hk, Finset.sum_range_succ, add_assoc]⟩
    · intro it it' q e g
      simp only [check.add_parts_loop1_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, g⟩
  unfold check.add_parts_loop1
  refine index_loop _ (fun n (q : Quad) => ∀ k < 4, clsSum τ q k = clsSum τ sums k + ∑ r ∈ range n, ∑ i ∈ range 4, t k r i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro r it it' q hr e g
    simp only [check.add_parts_loop1.body, e, bind_tc_ok]
    step with l2 r hr q as ⟨u, hu⟩
    exact ⟨_, rfl, fun k hk => by rw [hu k hk, g k hk, Finset.sum_range_succ _ r.val, add_assoc]⟩
  · intro it it' q e g
    simp only [check.add_parts_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun k hk => (g k hk).trans (congrArg _ (planes_mul τ _ _))⟩

theorem four_spec (a : Run) (k i : Usize) (hi : i.val = k.val + 4) (hk : k.val + 4 ≤ 32) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨k, i⟩ a.to_slice ⦃ s =>
      s.val.length = 4 ∧ ∀ e < 4, s.val[e]! = a.val[k.val + e]! ⦄ := by
  have l : a.val.length = 32 := a.property
  step as ⟨s, h1, h2⟩
  refine ⟨by simp at h2; omega, fun e he => ?_⟩
  rw [h1, to_slice_val, List.slice, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
theorem shl_holes' (r : Usize) (hk : r.val < 4) : ∃ m : U64, ext.HOLES <<< r = ok m ∧ Holes m.val r.val 64 := by
  obtain ⟨m, e, h, -⟩ := spec_imp_exists (U64.ShiftLeft_spec ext.HOLES r (by omega))
  refine ⟨m, e, ?_⟩
  rw [h, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], ext.HOLES]
  exact (holes_all _ hk).1
theorem leaves_mul (x y : ℕ → ℕ → τ.E) (n : ℕ) : leafSum τ (fun l => ∑ i ∈ range n, leafOf τ (x i) l * leafOf τ (y i) l) =
    ∑ i ∈ range n, (∑ c ∈ range 8, τ.z ^ c * x i c) * ∑ c ∈ range 8, τ.z ^ c * y i c := by
  rw [leafSum_sum]; exact Finset.sum_congr rfl fun i _ => leafSum_mul τ _ _

theorem add_inner_spec (leaves : Std.Array (Std.Array U64 1#usize) 27#usize) (x y : Runs) : check.add_inner leaves x y ⦃ r =>
    leavesAt τ r.val 0 = leavesAt τ leaves.val 0 + ∑ i ∈ range 32, runAt τ x i * runAt τ y i ⦄ := by
  have L : ext.LEAVES.val = 27 := by simp [ext.LEAVES]
  unfold check.add_inner
  step with runs_expand_spec τ x as ⟨a, ha⟩
  step with runs_expand_spec τ y as ⟨b, hb⟩
  unfold check.add_inner_loop0
  refine index_loop _ (fun n (q : Std.Array (Std.Array U64 1#usize) 27#usize) => ∀ l, poly τ (at2 q.val l 0) = poly τ (at2 leaves.val l 0) +
    if l < n then ∑ i ∈ range 32, pl τ a.val l i * pl τ b.val l i else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' q hl e g
    rw [L] at hl
    have hl' : l.val < (27#usize).val := hl
    have first (s : Quad) : check.add_inner_loop0_loop0 ⟨⟨0#usize, check.SIDE⟩, 4#usize⟩ a b l s ⦃ r =>
        ∑ k ∈ range 4, clsSum τ r k = ∑ k ∈ range 4, clsSum τ s k + ∑ i ∈ range 32, pl τ a.val l.val i * pl τ b.val l.val i ⦄ := by
      unfold check.add_inner_loop0_loop0
      refine Sq.step_loop _ (fun n (r : Quad) => 4 ∣ n ∧ ∑ k ∈ range 4, clsSum τ r k = ∑ k ∈ range 4, clsSum τ s k +
        ∑ i ∈ range n, pl τ a.val l.val i * pl τ b.val l.val i) _ _ _ _ _ (by simp) (by simp) (by simp) ?_ ?_
      · rintro k it it' r hk e ⟨d, g⟩
        rw [side] at hk ⊢
        obtain ⟨i, e1, v1⟩ := addU k 4#usize (by simp; omega)
        replace v1 : i.val = k.val + 4 := v1
        simp only [check.add_inner_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, e1, getA _ _ hl']
        step with four_spec _ k i v1 (by omega) as ⟨u, u1, u2⟩
        step with four_spec _ k i v1 (by omega) as ⟨v, w1, w2⟩
        step with add_parts_spec τ r u v u1.ge w1.ge as ⟨r', hr⟩
        rw [show min (k.val + (4#usize).val) 32 = k.val + 4 by simp; omega]
        refine ⟨_, rfl, by omega, ?_⟩
        rw [Finset.sum_congr rfl fun j hj => hr j (Finset.mem_range.1 hj), Finset.sum_add_distrib, g, Finset.sum_range_add, add_assoc]
        congr 2
        exact Finset.sum_congr rfl fun j hj => by rw [u2 j (Finset.mem_range.1 hj), w2 j (Finset.mem_range.1 hj)]; rfl
      · rintro it it' r e ⟨_, g⟩
        simp only [check.add_inner_loop0_loop0.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, by rwa [side] at g⟩
    have second (s : Quad) : check.add_inner_loop0_loop1 ⟨0#usize, 4#usize⟩ q l s ⦃ r => ∀ d,
        poly τ (at2 r.val d 0) = poly τ (at2 q.val d 0) + if d = l.val then ∑ k ∈ range 4, clsSum τ s k else 0 ⦄ := by
      unfold check.add_inner_loop0_loop1
      refine index_loop _ (fun n (u : Std.Array (Std.Array U64 1#usize) 27#usize) => ∀ d, poly τ (at2 u.val d 0) = poly τ (at2 q.val d 0) +
        if d = l.val then ∑ r ∈ range n, ∑ k ∈ range 4, cls τ r (at2 s.val r k) else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro r it it' u hr e g
        obtain ⟨m, e1, h1⟩ := shl_holes' r hr
        simp (disch := decide) only [check.add_inner_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, e1, getA _ _ hl', getA _ _ hr, getA,
          mutA _ _ hl', updA, spec_ok]
        refine ⟨_, rfl, fun d => ?_⟩
        have := fun v => poly_xo τ u.val l.val (by have : u.val.length = 27 := u.property; omega) 0#usize (by decide) v d 0
        unfold xo at this
        rw [Array.set_val_eq, this, g, UScalar.val_and, poly_holes τ _ hr h1, Finset.sum_range_succ, add_assoc]
        simp only [UScalar.val_xor, cls_xor, Finset.sum_range_succ _ 3, Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_one]
        by_cases c : d = l.val
        · rw [if_pos c, if_pos ⟨c, rfl⟩, if_pos c]; rfl
        · simp [c]
      · intro it it' u e g
        simp only [check.add_inner_loop0_loop1.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, fun d => by rw [g d, Finset.sum_comm]; rfl⟩
    simp only [check.add_inner_loop0.body, e, bind_tc_ok, steps check.SIDE 4#usize (by decide)]
    step with first as ⟨s, hs⟩
    step with second as ⟨r, hr⟩
    refine ⟨_, rfl, fun d => ?_⟩
    rw [hr, g, hs, Finset.sum_eq_zero fun k hk => clsSum_zero τ k (Finset.mem_range.1 hk), zero_add, add_assoc]
    by_cases c : d = l.val
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), zero_add, c]
    · rw [if_neg c, add_zero]; simp only [show d < l.val + 1 ↔ d < l.val by omega]
  · intro it it' q e g
    simp only [check.add_inner_loop0.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [leavesAt, leafSum_congr τ (q := fun l => poly τ (at2 leaves.val l 0) + ∑ i ∈ range 32,
      leafOf τ (fun c => pl τ x.val c i) l * leafOf τ (fun c => pl τ y.val c i) l) fun l hl => by
        rw [g, if_pos (L ▸ hl)]
        exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [ha l hl i (Finset.mem_range.1 hi), hb l hl i (Finset.mem_range.1 hi)]),
      leafSum_add, leaves_mul]
    rfl

end Refine.Pingo.Eng
