import NistP.Small.Aeneas.Extra.Sum
import NistP.Small.Aeneas.Glue.Pick
/-! # One group of claims -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase Finset Batch Expect.Batch
variable {C : Curve} {K : Kit C} {L : Usize} {p : curve.public.Plan} {words : Slice U64}

def Compares (K : Kit C) (e : curve.public.Extra L) : Prop := ∀ m (pt : Std.Array Nine 2#usize) a b (Q A : C.Point) v E, pt.val = [a, b] → num a.val < C.p → num b.val < C.p → IsAff Q (num a.val : C.F) (num b.val) →
  Constant K.D m K.free → Summed K m v E → Arrived A E v → curve.public.Extra.equal_to e m pt ⦃ y => (y.1 = .Same → A = Q) ∧ (y.1 = .Different → A ≠ Q) ⦄
def Generates (C : Curve) (L : Usize) : Prop := curve.public.generator L ⦃ y => ∃ a b, y.val = [a, b] ∧ num a.val < C.p ∧ num b.val < C.p ∧ IsAff C.G (num a.val : C.F) (num b.val) ⦄

theorem group_spec {e : curve.public.Extra L} (x : Extended K e) (k : Kitted K L e.plan e.programs) (pk : Picky K.D) (w : Weighs K L e.plan e.programs) (t : Tables K L e.plan e.programs) (b : Bands K L e.plan e.programs)
    (c : Compares K e) (g : Generates C L) : Groups C e := by
  intro p room claims random lr lc ln
  obtain ⟨tb, bg, tl⟩ := x.curve.public'
  obtain ⟨s0, s1, s2, s3, es, sh, -⟩ := x.curve.params.shapes
  have tabs : (K.D.comb 0).at'.length - 1 = (K.D.comb 0).shape.count + 1 := by simpa [show (K.D.comb 0).shape.join = 0 from (k.good.ok.of false).joins.1] using k.fine.tables (i := 0) (by decide)
  have st := pk.start
  have cn := pk.count
  have lp : Seam.words K.D 0 ≤ e.of.public.val.length := tl.1
  unfold curve.public.Extra.group comb.PUBLIC
  refine spec_bind (memory_spec k.fine x.curve.params p) fun ⟨m, back⟩ ⟨hc, _⟩ => ?_
  step as ⟨s, hs⟩
  obtain rfl : s0 = s := by simp [hs, es]
  refine spec_bind (sh.at_spec (k.good.ok.of false).joins.1 s0.count (by rw [sh.count]; omega)) fun a ha => ?_
  rw [sh.count] at ha
  step as ⟨u, hu⟩
  obtain ⟨q, eq⟩ := List.length_eq_one_iff.1 bg.2.1
  have r := tl.2 (K.D.comb 0).shape.count (by rw [tabs]; omega) 0 (by rw [bg.2.1]; decide)
  have o := bg.2.2 0 (by rw [bg.2.1]; decide)
  simp only [eq, List.getElem_cons_zero] at r o
  have at' (h) (hh : h < 2) : words (wl u.val) (List.range' (h * K.D.form.limbs) K.D.form.limbs) = Seam.entry K.D K.split 0 (wl e.of.public.val) ((K.D.comb 0).shape.count, 0, h) := by
    simp only [Seam.entry, ne_eq, not_true, and_false, if_false, Seam.cells, if_true, Nat.mul_zero, Nat.add_zero, hu, ha, words, List.range'_eq_map_range, List.map_map]
    exact List.map_congr_left fun j _ => by simp [wl, List.getD_eq_getElem?_getD, Nat.add_assoc]
  refine spec_bind (sum_spec k w t b (q := q) hc lr lc ln (by rw [Slice.length, hu, List.length_drop, ha]; omega) ⟨by simpa [← at' 0 (by decide)] using r.1, by simpa [← at' 1 (by decide), k.twice] using r.2⟩ o) fun ⟨y, m1, room1⟩ ⟨l, h⟩ => ?_
  cases y with
  | Err _ => simpa [core.result.Result.is_err] using ⟨l, h⟩
  | Ok _ =>
  obtain ⟨c1, v, E, sm, n0, n1⟩ := h
  simp only [core.result.Result.is_err, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false]
  step as ⟨i0, e0⟩; step as ⟨a0, h0⟩; step as ⟨z0, d0⟩
  rw [h0, e0] at d0
  split <;> rename_i t0; swap
  · exact (spec_ok _).2 ⟨l, nofun, fun _ => n0 (by simpa [d0] using t0)⟩
  step as ⟨i1, e1⟩; step as ⟨a1, h1⟩; step as ⟨z1, d1⟩
  rw [h1, e1] at d1
  split <;> rename_i t1
  · exact (spec_ok _).2 ⟨l, nofun, nofun⟩
  obtain ⟨S, ar, y, n⟩ := n1 (by simpa [d0] using t0) (by simpa [d1] using t1)
  refine spec_bind g fun pt ⟨a, b, ep, la, lb, af⟩ => spec_bind (c m1 pt a b _ _ v E ep la lb af c1 sm ar) fun ⟨o, m2⟩ ⟨s, d⟩ => ?_
  exact (spec_ok _).2 ⟨l, fun h => y (add_eq_left.1 (s h)), fun h => n fun z => d h (by rw [z, add_zero])⟩

end NistP.Small.Aeneas
