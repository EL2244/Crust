import Refine.GlazeJoined.Proof.Commit.Flat
import Refine.GlazeJoined.Proof.Commit.Polys
/-! # The columns in a row -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (Reads many sample part Sized sample_fp_runs sample_fps_runs Rows.push reads_map)
attribute [local irreducible] Glaze.Runs
attribute [local simp] zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut

abbrev Coins := mldsa.keccak.Stream
theorem min_spec (a b : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize a b ⦃ m => m.val = min a.val b.val ⦄ := by
  simp only [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body, liftFun2, bind_tc_ok,
    core.cmp.impls.PartialOrdUsize.lt]
  split <;> simp only [spec_ok] <;> simp_all <;> omega
theorem pick_spec (c last down : Usize) : (if c = last then ok down else ok 0#usize : Result Usize) ⦃ d =>
    d.val = if c.val = last.val then down.val else 0 ⦄ := by
  split
  · simp [*]
  · rename_i q; rw [if_neg fun e => q (UScalar.eq_of_val_eq e)]; simp
/-- The polynomials of a block have their lengths. -/
structure Polys (S : Sizes) (v : List Fps) (P : List (List F)) : Prop where
  (rows : Rows v P) (count : P.length = S.rows + 1 + S.mixes) (row : ∀ j ≤ S.rows, (P.getD j []).length = S.layer)
  (mask : ∀ k < S.mixes, (P.getD (S.rows + 1 + k) []).length = S.degree + 1)
theorem Polys.of {S v a b} (h : Rows v (a ++ b)) (s : Sized a (S.rows + 1) S.layer ∧ Sized b S.mixes (S.degree + 1)) : Polys S v (a ++ b) :=
  ⟨h, by simp [s.1.1, s.2.1], fun j hj => by
    have : j < a.length := by have := s.1.1; omega
    rw [List.getD_append _ _ _ _ this, List.getD_eq_getElem _ _ this]; exact s.1.2 _ (List.getElem_mem _), fun k hk => by
    have : k < b.length := by have := s.2.1; omega
    rw [List.getD_append_right _ _ _ _ (by have := s.1.1; omega), s.1.1, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ this]
    exact s.2.2 _ (List.getElem_mem _)⟩

variable {S : Sizes} (fs : S.Facts) {P : List (List F)} {xs : List (List (List F))} (hx : xs.length < S.mixes)
  (width points layer last down first : Usize) (hn : width.val = 17 ∧ points.val = S.points ∧ layer.val = S.layer ∧ last.val = 3 ∧ down.val = S.down ∧
    first.val = (1 + S.rows + 4 * xs.length) * S.layer)
include fs hx hn
theorem lay_spec (polys : Slice Fps) (hp : Polys S polys.val P) (j : Usize) (hj : j.val = S.rows + 1 + xs.length) {it} (hc : Counts nextTo it 0 (S.degree + 1))
    (m : Z Fps) (hm : Flat m.val.val (S.layers * S.across) S.layer (mid S P xs [] [])) :
    argument.columns_loop1_loop0 it polys width layer last down m j first ⦃ r =>
      Flat r.val.val (S.layers * S.across) S.layer (mid S P xs (P.getD j.val []) []) ⦄ := by
  unfold argument.columns_loop1_loop0
  obtain ⟨w, -, vl, vt, vd, vf⟩ := hn
  have := usize_big
  have := fs.down; have := fs.degree; have := fs.points; have := fs.layer; have := fs.fit; have := fs.columns; have := fs.rows; have := fs.mixes
  have lp := List.Forall₂.length_eq hp.rows
  have := hp.count
  have la := hp.mask _ hx
  rw [← hj] at la
  have ha := Rows.at hp.rows (i := j.val) (by omega)
  generalize P.getD j.val [] = a at *
  have := ha.length
  refine hc.spec _ (fun i (m : Z Fps) => Flat m.val.val (S.layers * S.across) S.layer (mid S P xs (a.take i) [])) _ _ hm ?_ ?_
  · rintro i it it' ⟨m⟩ - hi e hm
    have lm := hm.length
    simp only [argument.columns_loop1_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨i2, e2⟩
    step with min_spec i2 last as ⟨c, ec⟩
    rw [e2, w, vt] at ec
    step as ⟨v, ev⟩
    step as ⟨x, ex⟩
    have cx : Canon x := by rw [ex]; subst ev; exact ha.canon _
    have dx : fp x = a.getD i.val 0 := by rw [ex]; subst ev; exact ha.get _
    have b1 : c.val * S.layer ≤ 3 * 23 := Nat.mul_le_mul (by omega) (by omega)
    have b2 : (1 + S.rows + 4 * xs.length) * S.layer ≤ 128 * 23 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i3, e3⟩
    rw [vl] at e3
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    rw [w] at e6
    step as ⟨i7, e7⟩
    step with pick_spec c last down as ⟨d, ed⟩
    rw [vt, vd] at ed
    have : d.val ≤ 19 := by rw [ed]; split <;> omega
    step as ⟨i8, e8⟩
    have hr : i.val - 17 * c.val + d.val < S.layer := by rw [ed]; split <;> omega
    have at' : i8.val = (1 + S.rows + 4 * xs.length + c.val) * S.layer + (i.val - 17 * c.val + d.val) := by rw [add_mul _ c.val]; omega
    have := below (n := S.layers * S.across) (show 1 + S.rows + 4 * xs.length + c.val < _ by omega) hr
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq]
    refine (hm.set hr at' cx).congr fun g _ r _ => ?_
    simp only [mid]
    split_ifs with q1 q2 q3 q2 q3
    · omega
    · rw [cell_take fs a i.val (by omega) la _ _ (by omega), if_pos (by rw [← ec, ← ed]; omega), dx]
    · omega
    · rfl
    · rw [cell_take fs a i.val (by omega) la _ _ (by omega), if_neg (by rw [← ec, ← ed]; omega)]
    · rfl
  · rintro it it' m e hm
    simp only [argument.columns_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hm⟩
theorem cut_runs (a : List F) (ys : List (List F)) (c : Usize) (hc : c.val = ys.length + 1 ∧ c.val ≤ 3) {f j} (s : Coins) (hs : Gives s f j)
    (m : Z Fps) (hm : Flat m.val.val (S.layers * S.across) S.layer (mid S P xs a ys)) :
    Runs (argument.columns_loop1_loop1_loop0 ⟨0#usize, points⟩ s width layer last down m first c) (many S.points (sample f) j) fun r y =>
      Gives r.1 f y.2 ∧ Flat r.2.val.val (S.layers * S.across) S.layer (mid S P xs a (ys ++ [y.1])) := by
  unfold argument.columns_loop1_loop1_loop0
  obtain ⟨w, vp, vl, vt, vd, vf⟩ := hn
  have := usize_big
  have := fs.down; have := fs.points; have := fs.layer; have := fs.fit; have := fs.columns; have := fs.rows; have := fs.mixes
  refine (counts_range 0#usize points (by simp [vp])).many _ _
    (fun zs j (x : Coins × Z Fps) => Gives x.1 f j ∧ Flat x.2.val.val (S.layers * S.across) S.layer (mid S P xs a (ys ++ [zs]))) _ _ _
    ⟨hs, hm.congr fun g _ r _ => by simp only [mid, cell_open]⟩ ?_ ?_
  · rintro i it it' ⟨s, ⟨m⟩⟩ zs j hi hz e ⟨h1, hm⟩
    have hi : i.val = zs.length := by simpa using hi
    have lm := hm.length
    dsimp only at h1 hm lm
    simp only [argument.columns_loop1_loop1_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine Runs.last (sample_fp_runs s h1) ?_
    rintro ⟨x, s'⟩ y - ⟨cx, ex, g⟩
    dsimp only at cx ex g ⊢
    have b1 : c.val * S.layer ≤ 3 * 23 := Nat.mul_le_mul (by omega) (by omega)
    have b1' : ys.length * S.layer ≤ 3 * 23 := Nat.mul_le_mul (by omega) (by omega)
    have b2 : (1 + S.rows + 4 * xs.length) * S.layer ≤ 128 * 23 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i2, e2⟩
    have v2 : i2.val = ys.length := by omega
    step as ⟨i3, e3⟩
    rw [vl, v2] at e3
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    have r1 : 17 + zs.length < S.layer := by omega
    have a1 : i6.val = (1 + S.rows + 4 * xs.length + ys.length) * S.layer + (17 + zs.length) := by rw [add_mul _ ys.length]; omega
    have := below (n := S.layers * S.across) (show 1 + S.rows + 4 * xs.length + ys.length < _ by omega) r1
    step as ⟨u, back, eu, eb⟩
    obtain ⟨cu, du⟩ := hm.get r1 a1 (by omega)
    rw [← eu] at cu du
    step as ⟨u1, c1, d1⟩
    have m1 := hm.set r1 a1 c1
    step as ⟨i7, e7⟩
    rw [vl] at e7
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step with pick_spec c last down as ⟨d, ed⟩
    rw [vt, vd] at ed
    have : d.val + S.points ≤ 19 := by rw [ed]; split <;> omega
    step as ⟨i10, e10⟩
    have r2 : d.val + zs.length < S.layer := by omega
    have a2 : i10.val = (1 + S.rows + 4 * xs.length + c.val) * S.layer + (d.val + zs.length) := by rw [add_mul _ c.val]; omega
    have := below (n := S.layers * S.across) (show 1 + S.rows + 4 * xs.length + c.val < _ by omega) r2
    have l1 := m1.length
    rw [eb]
    step as ⟨t, back', et, eb'⟩
    obtain ⟨ct, dt⟩ := m1.get r2 a2 (by omega)
    simp only [alloc.vec.Vec.set_val_eq] at et
    rw [← et] at ct dt
    step as ⟨t1, c2, d2⟩
    refine ⟨(s', _), rfl, g, ?_⟩
    simp only [eb', alloc.vec.Vec.set_val_eq]
    refine (m1.set r2 a2 c2).congr fun g _ r _ => ?_
    have low : (if ys.length + 2 < 4 then 0 else S.down) = d.val := by rw [ed]; split <;> split <;> omega
    rw [d2, dt, d1, du, ex, if_neg (c := _ + c.val = _ ∧ _) (by omega)]
    rw [mid_cut S P xs a ys zs y.1 (by omega) low, hc.1]
    refine ite_congr rfl (fun q => by rw [q.1, q.2]) fun _ => ite_congr rfl (fun q => by rw [q.1, q.2]) fun _ => rfl
  · rintro it it' ⟨s, m⟩ zs j e - h
    simp only [argument.columns_loop1_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem cuts_runs (a : List F) {it} (hc : Counts nextTo it 1 3) {f j} (s : Coins) (hs : Gives s f j)
    (m : Z Fps) (hm : Flat m.val.val (S.layers * S.across) S.layer (mid S P xs a [])) :
    Runs (argument.columns_loop1_loop1 it s width points layer last down m first) (many 3 (many S.points (sample f)) j) fun r y =>
      Gives r.1 f y.2 ∧ Flat r.2.val.val (S.layers * S.across) S.layer (mid S P xs a y.1) := by
  unfold argument.columns_loop1_loop1
  refine hc.many _ _ (fun ys j (x : Coins × Z Fps) => Gives x.1 f j ∧ Flat x.2.val.val (S.layers * S.across) S.layer (mid S P xs a ys)) _ _ _
    ⟨hs, hm⟩ ?_ ?_
  · rintro c it it' ⟨s, m⟩ ys j hi hz e ⟨h1, hm⟩
    simp only [argument.columns_loop1_loop1.body, e, bind_tc_ok]
    refine Runs.last (cut_runs fs hx width points layer last down first hn a ys c (by omega) s h1 m hm) ?_
    rintro ⟨s', m'⟩ y - h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro it it' ⟨s, m⟩ zs j e - h
    simp only [argument.columns_loop1_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.GlazeJoined
