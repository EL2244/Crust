import Refine.StatelessKeygen.Proof.EngineBaseShares
import Refine.StatelessKeygen.Proof.EngineProofMath
import Refine.Stateless.Proof.Wipes
/-! # Lines, folds, levels and sums on the crate's elements -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP Halving Finset

abbrev AllLow (l : List extension.Fq16) : Prop := ∀ x ∈ l, Low x.val
theorem AllLow.at {l : List extension.Fq16} (h : AllLow l) {i : ℕ} (hi : i < l.length) {x} (e : x = l[i]) : Low x.val :=
  e ▸ h _ (List.getElem_mem hi)
theorem AllLow.snoc {l : List extension.Fq16} (h : AllLow l) {x : extension.Fq16} (hx : Low x.val) : AllLow (l ++ [x]) :=
  fun y hy => (List.mem_append.1 hy).elim (h y) fun e => List.mem_singleton.1 e ▸ hx
theorem AllLow.set {l : List extension.Fq16} (h : AllLow l) (i : ℕ) {x : extension.Fq16} (hx : Low x.val) : AllLow (l.set i x) :=
  fun y hy => (List.mem_or_eq_of_mem_set hy).elim (h y) fun e => e ▸ hx
theorem elem_at {l : List extension.Fq16} {i : ℕ} (hi : i < l.length) {x} (e : x = l[i]) : elem x = (l.map elem)[i]! := by
  rw [map_get elem l hi, e]

@[step] theorem at_two_spec (a b : extension.Fq16) (ha : Low a.val) (hb : Low b.val) :
    engine.at_two a b ⦃ r => Low r.val ∧ elem r = elem a + 2 * (elem b - elem a) ⦄ := by
  unfold engine.at_two
  step as ⟨f, lf, ef⟩
  step as ⟨g, lg, eg⟩
  exact ⟨lg, by rw [eg, ef]; ring⟩
@[step] theorem line_spec (a b r : extension.Fq16) (ha : Low a.val) (hb : Low b.val) (hr : Low r.val) :
    engine.line a b r ⦃ y => Low y.val ∧ elem y = elem a + elem r * (elem b - elem a) ⦄ := by
  unfold engine.line
  step as ⟨f, lf, ef⟩
  step as ⟨g, lg, eg⟩
  step as ⟨y, ly, ey⟩
  exact ⟨ly, by rw [ey, eg, ef]⟩
@[step] theorem quad_spec (a b d r : extension.Fq16) (ha : Low a.val) (hb : Low b.val) (hd : Low d.val) (hr : Low r.val) :
    engine.quad a b d r ⦃ y => Low y.val ∧ elem y = quad (elem a) (elem b) (elem d) (elem r) ⦄ := by
  unfold engine.quad
  have one := elem_one
  step with fq_sub_spec r _ hr one.2 as ⟨r1, l1, e1⟩
  step with fq_base_spec 2#u32 (by simp [q]) as ⟨f, lf, ef, _⟩
  step as ⟨r2, l2, e2⟩
  step as ⟨f1, lf1, ef1⟩
  step as ⟨f2, lf2, ef2⟩
  step as ⟨f3, lf3, ef3⟩
  step as ⟨f4, lf4, ef4⟩
  step as ⟨f5, lf5, ef5⟩
  step as ⟨i, li, ei⟩
  step as ⟨o, lo, eo⟩
  step as ⟨f6, lf6, ef6⟩
  step as ⟨f7, lf7, ef7⟩
  step as ⟨y, ly, ey⟩
  refine ⟨ly, ?_⟩
  have two : K.of ((2 : ℕ) : Fq) = 2 := (map_natCast (AdjoinRoot.of modulus) 2).trans Nat.cast_ofNat
  rw [ey, eo, ef7, ef6, ef5, ef4, ef3, ef2, ef1, e2, e1, ef, ei, one.1, two, quad]; ring

@[step] theorem fold_spec (v : alloc.vec.Vec extension.Fq16) (r : extension.Fq16) (hv : AllLow v.val) (hr : Low r.val) :
    engine.fold v r ⦃ y => AllLow y.val ∧ y.val.map elem = fold (elem r) (v.val.map elem) ⦄ := by
  unfold engine.fold
  step as ⟨half, eh⟩
  have eh' : half.val = v.val.length / 2 := by simpa using eh
  have : engine.fold_loop ⟨0#usize, half⟩ v r half ⦃ y => y.val.length = v.val.length ∧ AllLow y.val ∧
      ∀ j < half.val, elem y.val[j]! = elem v.val[j]! + elem r * (elem v.val[half.val + j]! - elem v.val[j]!) ⦄ := by
    unfold engine.fold_loop
    refine index_loop _ (fun k (y : alloc.vec.Vec extension.Fq16) => y.val.length = v.val.length ∧ AllLow y.val ∧
      (∀ j < k, elem y.val[j]! = elem v.val[j]! + elem r * (elem v.val[half.val + j]! - elem v.val[j]!)) ∧
      (∀ j, k ≤ j → j < half.val → y.val[j]! = v.val[j]!) ∧ ∀ j, k ≤ j → y.val[half.val + j]! = v.val[half.val + j]!)
      _ _ _ _ (by simp) ⟨rfl, hv, by simp, fun _ _ _ => rfl, fun _ _ => rfl⟩ ?_ ?_
    · rintro i it it' y hi e ⟨hl, hy, h1, h2, h3⟩
      unfold engine.fold_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨f, ef⟩
      step as ⟨i1, ei1⟩
      step as ⟨f1, ef1⟩
      step with line_spec f f1 r (hy.at _ ef) (hy.at _ ef1) hr as ⟨f2, l2, e2⟩
      step as ⟨_, b1, _, eb1⟩
      step as ⟨i2, ei2⟩
      step with alloc.vec.Vec.index_mut_usize_spec (b1 f2) i2 (by simp [eb1]; omega) as ⟨_, b2, _, eb2⟩
      have a1 : f = v.val[i.val]! := by rw [← h2 _ le_rfl hi, ef, getElem!_pos]
      have a2 : f1 = v.val[half.val + i.val]! := by rw [← h3 _ le_rfl, ef1, ← ei1, getElem!_pos]
      have val : (b2 extension.Fq16.ZERO).val = (y.val.set i.val f2).set (half.val + i.val) extension.Fq16.ZERO := by
        simp [eb1, eb2, ei2]
      refine ⟨_, rfl, by simp [val, hl], val ▸ (hy.set _ l2).set _ elem_zero.2, fun j hj => ?_, fun j h4 h5 => ?_, fun j h4 => ?_⟩
      · rw [val]
        by_cases c : j = i.val
        · subst c; rw [← a1, ← a2, ← e2]; congr 1
          simp_lists
        · rw [← h1 j (by omega)]; congr 1
          simp_lists
      · rw [val, ← h2 j (by omega) h5]; simp_lists
      · rw [val, ← h3 j (by omega)]; simp_lists
    · rintro it it' y e ⟨hl, hy, h1, -⟩
      unfold engine.fold_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hl, hy, h1⟩
  step with this as ⟨y, hl, hy, h⟩
  step as ⟨z, ez⟩
  refine ⟨fun x hx => hy x (List.mem_of_mem_take (ez ▸ hx)), ?_⟩
  rw [fold_eq, ez, List.length_map, ← eh']
  refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
  have hj : j < half.val := by simpa using h2
  have := h j hj
  rw [getElem!_pos y.val j (by omega), getElem!_pos v.val j (by omega), getElem!_pos v.val _ (by omega)] at this
  simp only [first, List.getElem_map, List.getElem_take, List.getElem_range]
  rw [this, map_get elem v.val (by omega), map_get elem v.val (by omega)]

/-- The crate's claims hold the vectors X and Y. -/
def IsPair (c : engine.Claims) (X Y : List K) : Prop :=
  AllLow c.x.val ∧ AllLow c.y.val ∧ c.x.val.map elem = X ∧ c.y.val.map elem = Y ∧ X.length = Y.length
theorem claims_fold_spec (c : engine.Claims) (r : extension.Fq16) {X Y} (h : IsPair c X Y) (hr : Low r.val) :
    engine.Claims.fold c r ⦃ d => IsPair d (fold (elem r) X) (fold (elem r) Y) ∧ d.linear = c.linear ⦄ := by
  obtain ⟨lx, ly, rfl, rfl, l⟩ := h
  unfold engine.Claims.fold
  step as ⟨v, lv, ev⟩
  step as ⟨w, lw, ew⟩
  exact ⟨lv, lw, ev, ew, by rw [fold_length, fold_length, l]⟩
theorem level_spec (c : engine.Claims) {X Y} (h : IsPair c X Y) : engine.Claims.level c ⦃ a b =>
    Low a.val ∧ Low b.val ∧ elem a = dot (fold 0 X) (fold 0 Y) ∧ elem b = dot (fold 2 X) (fold 2 Y) ⦄ := by
  obtain ⟨lx, ly, ex, ey, l⟩ := h
  have l1 : c.x.val.length = X.length := by simp [← ex]
  have l2 : c.y.val.length = X.length := by simp [l, ← ey]
  unfold engine.Claims.level
  step as ⟨half, eh⟩
  have eh' : half.val = X.length / 2 := by simpa [l1] using eh
  unfold engine.Claims.level_loop
  refine index_loop _ (fun k (s : extension.Fq16 × extension.Fq16) => Low s.1.val ∧ Low s.2.val ∧
    elem s.1 = ∑ i ∈ range k, X[i]! * Y[i]! ∧
    elem s.2 = ∑ i ∈ range k, (X[i]! + 2 * (X[half.val + i]! - X[i]!)) * (Y[i]! + 2 * (Y[half.val + i]! - Y[i]!)))
    _ _ _ _ (by simp) ⟨elem_zero.2, elem_zero.2, by simp [elem_zero.1], by simp [elem_zero.1]⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨la, lb, ea, eb⟩
    unfold engine.Claims.level_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨f, ef⟩
    step as ⟨f1, ef1⟩
    step with fq_mul_spec f f1 (lx.at _ ef) (ly.at _ ef1) as ⟨f2, lf2, ef2⟩
    step as ⟨a1, la1, ea1⟩
    step as ⟨f3, ef3⟩
    step as ⟨i1, ei1⟩
    step as ⟨f4, ef4⟩
    step with at_two_spec f3 f4 (lx.at _ ef3) (lx.at _ ef4) as ⟨f5, lf5, ef5⟩
    step as ⟨f6, ef6⟩
    step as ⟨i2, ei2⟩
    step as ⟨f7, ef7⟩
    step with at_two_spec f6 f7 (ly.at _ ef6) (ly.at _ ef7) as ⟨f8, lf8, ef8⟩
    step as ⟨f9, lf9, ef9⟩
    step as ⟨b1, lb1, eb1⟩
    refine ⟨_, rfl, la1, lb1, ?_, ?_⟩
    · rw [sum_range_succ, ← ea, ea1, ef2, elem_at _ ef, elem_at _ ef1, ex, ey]
    · rw [sum_range_succ, ← eb, eb1, ef9, ef5, ef8, elem_at _ ef3, elem_at _ ef4, elem_at _ ef6, elem_at _ ef7, ex, ey, ei1, ei2]
  · rintro it it' ⟨a, b⟩ e ⟨la, lb, ea, eb⟩
    unfold engine.Claims.level_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, la, lb, ?_, ?_⟩
    · rw [ea, fold_eq, fold_eq, ← l, dot_first, eh']; simp
    · rw [eb, fold_eq, fold_eq, ← l, dot_first, eh']
theorem sum_spec (c : engine.Claims) {X Y} (h : IsPair c X Y) (hl : Low c.linear.val)
    (hb : ∀ y ∈ c.y.val, elem y = K.of (y.val[0]!).val) :
    engine.Claims.sum c ⦃ s => Low s.val ∧ elem s = elem c.linear + dot X Y ⦄ := by
  obtain ⟨lx, ly, ex, ey, l⟩ := h
  have l1 : c.x.val.length = X.length := by simp [← ex]
  have l2 : c.y.val.length = X.length := by simp [l, ← ey]
  unfold engine.Claims.sum engine.Claims.sum_loop
  refine index_loop _ (fun k (s : extension.Fq16) => Low s.val ∧ elem s = elem c.linear + ∑ i ∈ range k, X[i]! * Y[i]!)
    _ _ _ _ (by simp) ⟨hl, by simp⟩ ?_ ?_
  · rintro i it it' a hi e ⟨la, ea⟩
    have hi' : i.val < X.length := by simpa [l1] using hi
    unfold engine.Claims.sum_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨f, ef⟩
    step as ⟨f1, ef1⟩
    step as ⟨i1, ei1⟩
    have e0 : i1 = f1.val[0]! := by rw [ei1, getElem!_pos]
    step with fq_scale_spec f i1 (lx.at _ ef) (e0 ▸ (ly.at _ ef1).get 0) as ⟨f2, lf2, ef2⟩
    step as ⟨a1, la1, ea1⟩
    refine ⟨_, rfl, la1, ?_⟩
    rw [sum_range_succ, ← add_assoc, ← ea, ea1, ef2, e0, ← hb f1 (ef1 ▸ List.getElem_mem _), elem_at _ ef, elem_at _ ef1, ex, ey]
  · rintro it it' a e ⟨la, ea⟩
    unfold engine.Claims.sum_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, la, ?_⟩
    rw [ea, dot_eq X Y l]; simp [l1]

end Refine.StatelessKeygen
