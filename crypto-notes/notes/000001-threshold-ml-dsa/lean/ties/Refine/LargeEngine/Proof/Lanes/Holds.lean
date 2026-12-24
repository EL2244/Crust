import Refine.LargeEngine.Proof.Lanes.Words
/-! Planes as one list of words, and the parts of grids and matrices. -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.text (Text)
open seed_engine (Abort)

/-! ## Sizes and values of grids and matrices -/
section
variable (ρ : Ring) (x y : Grid) (m : Mat) (a b c i n : ℕ) (s : ℤ)
@[simp] theorem zero_planes : (Grid.zero a b).planes = a := rfl
@[simp] theorem zero_count : (Grid.zero a b).count = b := rfl
@[simp] theorem zero_val : (Grid.zero a b).val c i = 0 := rfl
@[simp] theorem addScaled_planes : (x.addScaled y s).planes = x.planes := rfl
@[simp] theorem addScaled_count : (x.addScaled y s).count = x.count := rfl
@[simp] theorem addScaled_val : (x.addScaled y s).val c i = x.val c i + s * y.val c i := rfl
@[simp] theorem addAt_planes : (x.addAt a y).planes = x.planes := rfl
@[simp] theorem addAt_count : (x.addAt a y).count = x.count := rfl
@[simp] theorem addAt_val : (x.addAt a y).val c i = x.val c i + if a ≤ i ∧ i < a + y.count then y.val c (i - a) else 0 := rfl
@[simp] theorem rows_planes : (x.rows a b).planes = b := rfl
@[simp] theorem rows_count : (x.rows a b).count = x.count := rfl
@[simp] theorem rows_val : (x.rows a b).val c = x.val (a + c) := rfl
@[simp] theorem part_planes : (x.part a b).planes = x.planes := rfl
@[simp] theorem part_count : (x.part a b).count = b := rfl
@[simp] theorem part_val : (x.part a b).val c i = x.val c (a + i) := rfl
@[simp] theorem setPlane_planes (f : ℕ → ℤ) : (x.setPlane c f).planes = x.planes := rfl
@[simp] theorem setPlane_count (f : ℕ → ℤ) : (x.setPlane c f).count = x.count := rfl
theorem setPlane_val (f : ℕ → ℤ) : (x.setPlane c f).val a = if a = c then f else x.val a := by
  simp only [Grid.setPlane, Function.update_apply]
@[simp] theorem setPlane_self (f : ℕ → ℤ) : (x.setPlane c f).val c = f := by simp [setPlane_val]
@[simp] theorem ofPoints_planes (p : ℕ → Pt ρ) : (Grid.ofPoints ρ n p).planes = coords ρ := rfl
@[simp] theorem ofPoints_count (p : ℕ → Pt ρ) : (Grid.ofPoints ρ n p).count = n := rfl
@[simp] theorem ofPoints_val (p : ℕ → Pt ρ) : (Grid.ofPoints ρ n p).val c i = coord ρ (p i) c := rfl
@[simp] theorem ofLists_planes (l : List (List ℕ)) : (Grid.ofLists n l).planes = l.length := rfl
@[simp] theorem ofLists_count (l : List (List ℕ)) : (Grid.ofLists n l).count = n := rfl
@[simp] theorem ofLists_val (l : List (List ℕ)) : (Grid.ofLists n l).val c i = ((l.getD c []).getD i 0 : ℕ) := rfl
@[simp] theorem matZero_rows : (Mat.zero a b).rows = a := rfl
@[simp] theorem matZero_cols : (Mat.zero a b).cols = b := rfl
@[simp] theorem matZero_val : (Mat.zero a b).val c i = 0 := rfl
@[simp] theorem keep_rows : (m.keep a).rows = a := rfl
@[simp] theorem keep_cols : (m.keep a).cols = m.cols := rfl
@[simp] theorem keep_val : (m.keep a).val = m.val := rfl
@[simp] theorem times_planes : (m.times x).planes = m.rows := rfl
@[simp] theorem times_count : (m.times x).count = x.count := rfl
@[simp] theorem times_val : (m.times x).val c i = ∑ k ∈ range m.cols, m.val c k * x.val k i := rfl
@[simp] theorem apply_planes : (m.apply x y).planes = y.planes := rfl
@[simp] theorem apply_count : (m.apply x y).count = y.count := rfl
@[simp] theorem apply_val : (m.apply x y).val c i = y.val c i + ∑ k ∈ range m.cols, m.val c k * x.val k i := by simp [Mat.apply]
@[simp] theorem inverse_rows : (m.inverse n).rows = m.rows := rfl
@[simp] theorem inverse_cols : (m.inverse n).cols = m.rows := rfl
@[simp] theorem expand_rows (p : List (Pt ρ)) : (expand ρ p n).rows = p.length / n * coords ρ := rfl
@[simp] theorem expand_cols (p : List (Pt ρ)) : (expand ρ p n).cols = n * coords ρ := rfl
@[simp] theorem length_shown : (x.shown ρ b c).length = x.count := by simp [Grid.shown]
end

/-! ## Holds -/
variable {ρ : Ring} {ty : UScalarTy} {Self : Type} {x x' : Planes Self (UScalar ty)} {g g' : Grid}
/-- Each place under a * n is c * n + i. -/
theorem split_index {a n j : ℕ} (h : j < a * n) : ∃ c < a, ∃ i < n, j = c * n + i := by
  have p : 0 < n := Nat.pos_of_mul_pos_left (by omega : 0 < a * n)
  exact ⟨j / n, (Nat.div_lt_iff_lt_mul p).2 h, j % n, Nat.mod_lt _ p, by rw [Nat.mul_comm, Nat.div_add_mod]⟩
theorem index_lt {a n c i : ℕ} (hc : c < a) (hi : i < n) : c * n + i < a * n := by nlinarith
theorem succ_mul_le {a n c : ℕ} (hc : c < a) : c * n + n ≤ a * n := by nlinarith
theorem see_plane (l : List (UScalar ty)) (w c : ℕ) {i : ℕ} (hi : i < per ρ * w) :
    see ρ ((l.drop (c * w)).take w) i = see ρ l (c * (per ρ * w) + i) := by
  rw [see_take, if_pos hi, see_drop]; congr 2; ring
theorem _root_.Refine.LargeEngine.Holds.see (h : Holds ρ x g) {c i : ℕ} (hc : c < g.planes) (hi : i < per ρ * wordsFor ρ g.count) :
    see ρ x.data.val (c * (per ρ * wordsFor ρ g.count) + i) = if i < g.count then (g.val c i : ZMod (size ρ)) else 0 := by
  rw [← see_plane _ _ _ hi, (h.plane c hc).see]
theorem _root_.Refine.LargeEngine.Holds.reduced (h : Holds ρ x g) : Reduced ρ x.data.val := reduced_of_lt fun j hj => by
  rw [h.length, Nat.mul_left_comm] at hj
  obtain ⟨c, hc, i, hi, rfl⟩ := split_index hj
  have := (h.plane c hc).reduced i
  rwa [lane_take, if_pos hi, lane_drop, Nat.mul_left_comm] at this
/-- Holds from one statement on all words. -/
theorem holds_of_see (hp : x.planes.val = g.planes) (hc : x.count.val = g.count) (caps : g.planes < 2 ^ 16 ∧ g.count < 2 ^ 44)
    (hl : x.data.val.length = g.planes * wordsFor ρ g.count) (hr : Reduced ρ x.data.val)
    (e : ∀ c < g.planes, ∀ i < per ρ * wordsFor ρ g.count,
      see ρ x.data.val (c * (per ρ * wordsFor ρ g.count) + i) = if i < g.count then (g.val c i : ZMod (size ρ)) else 0) : Holds ρ x g :=
  ⟨hp, hc, caps, hl, fun c h => plane_of_see (by have := succ_mul_le (n := wordsFor ρ g.count) h; simp; omega) ((hr.drop _).take _)
    fun i hi => by rw [see_plane _ _ _ hi, e c h i hi]⟩
theorem holds_iff : Holds ρ x g ↔ x.planes.val = g.planes ∧ x.count.val = g.count ∧ (g.planes < 2 ^ 16 ∧ g.count < 2 ^ 44) ∧
    x.data.val.length = g.planes * wordsFor ρ g.count ∧ Reduced ρ x.data.val ∧ ∀ c < g.planes, ∀ i < per ρ * wordsFor ρ g.count,
      see ρ x.data.val (c * (per ρ * wordsFor ρ g.count) + i) = if i < g.count then (g.val c i : ZMod (size ρ)) else 0 :=
  ⟨fun h => ⟨h.planes, h.count, h.caps, h.length, h.reduced, fun _ hc _ hi => h.see hc hi⟩, fun ⟨a, b, c, d, e, f⟩ => holds_of_see a b c d e f⟩
/-- Only the values inside count, and only modulo the size. -/
theorem _root_.Refine.LargeEngine.Holds.congr (h : Holds ρ x g) (hp : g'.planes = g.planes) (hc : g'.count = g.count)
    (e : ∀ c < g.planes, ∀ i < g.count, (g.val c i : ZMod (size ρ)) = g'.val c i) : Holds ρ x g' :=
  ⟨h.planes.trans hp.symm, h.count.trans hc.symm, hp ▸ hc ▸ h.caps, hp ▸ hc ▸ h.length, fun c k =>
    hc ▸ (h.plane c (hp ▸ k)).congr (e c (hp ▸ k))⟩
theorem _root_.Refine.LargeEngine.Holds.congr_int (h : Holds ρ x g) (hp : g'.planes = g.planes) (hc : g'.count = g.count)
    (e : ∀ c < g.planes, ∀ i < g.count, g.val c i = g'.val c i) : Holds ρ x g' := h.congr hp hc fun c k i hi => by rw [e c k i hi]
/-- A change of all words. -/
theorem _root_.Refine.LargeEngine.Holds.became {f : ℕ → ZMod (size ρ)} (h : Holds ρ x g) (hb : Became ρ x.data.val x'.data.val f)
    (p : x'.planes = x.planes) (c : x'.count = x.count) (hp : g'.planes = g.planes) (hc : g'.count = g.count)
    (e : ∀ c < g.planes, ∀ i < per ρ * wordsFor ρ g.count,
      f (c * (per ρ * wordsFor ρ g.count) + i) = if i < g.count then (g'.val c i : ZMod (size ρ)) else 0) : Holds ρ x' g' :=
  holds_of_see (by rw [p, hp, h.planes]) (by rw [c, hc, h.count]) (hp ▸ hc ▸ h.caps) (by rw [hb.length, hp, hc, h.length]) hb.reduced
    fun k hk i hi => by
      rw [hp] at hk; rw [hc] at hi ⊢
      rw [hb.see (by rw [h.length, Nat.mul_left_comm (per ρ)]; exact index_lt hk hi), e k hk i hi]
/-- One plane replaced. -/
theorem _root_.Refine.LargeEngine.Holds.setSlice {y : List (UScalar ty)} {f : ℕ → ℤ} {c : ℕ} (h : Holds ρ x g) (hc : c < g.planes)
    (hy : Plane ρ g.count y f) (p : x'.planes = x.planes) (k : x'.count = x.count)
    (e : x'.data.val = x.data.val.setSlice! (c * wordsFor ρ g.count) y) : Holds ρ x' (g.setPlane c f) := by
  have room : c * wordsFor ρ g.count + y.length ≤ x.data.val.length := by rw [hy.length, h.length]; exact succ_mul_le hc
  refine holds_of_see (by rw [p]; exact h.planes) (by rw [k]; exact h.count) h.caps (by rw [e, List.length_setSlice!]; exact h.length)
    (e ▸ h.reduced.setSlice hy.reduced _) fun a ha i hi => ?_
  simp only [setPlane_count, setPlane_planes] at ha hi ⊢
  rw [e, see_setSlice _ _ room, hy.length, setPlane_val, Nat.mul_add, Nat.mul_left_comm]
  by_cases z : a = c
  · subst z
    rw [if_pos ⟨by omega, by omega⟩, if_pos rfl, Nat.add_sub_cancel_left, hy.see]; rfl
  · rw [if_neg (by rcases Nat.lt_or_gt_of_ne z with u | u <;> have := succ_mul_le (n := per ρ * wordsFor ρ g.count) u <;> omega),
      if_neg z, h.see ha hi]
    rfl
theorem holds_zeros {z : UScalar ty} (hz : z.val = 0) {a n : ℕ} (p : x.planes.val = a) (k : x.count.val = n) (ha : a < 2 ^ 16)
    (hn : n < 2 ^ 44) (e : x.data.val = List.replicate (a * wordsFor ρ n) z) : Holds ρ x (.zero a n) :=
  holds_of_see p k ⟨ha, hn⟩ (by simp [e]) (e ▸ reduced_zeros hz _) fun c _ i _ => by simp [e, see_zeros hz]
theorem _root_.Refine.LargeEngine.Holds.small (h : Holds ρ x g) : x.data.val.length < 2 ^ 60 := by
  have := h.caps
  have := wordsFor_le ρ g.count
  rw [h.length]; nlinarith
theorem _root_.Refine.LargeEngine.Holds.unique (k : ty = wordOf ρ) (h : Holds ρ x g) (h' : Holds ρ x' g) : x = x' := by
  have e : x.data = x'.data := alloc.vec.Vec.ext _ _ <| see_ext k (h.length.trans h'.length.symm) h.reduced h'.reduced fun j hj => by
    rw [h.length, Nat.mul_left_comm] at hj
    obtain ⟨c, hc, i, hi, rfl⟩ := split_index hj
    rw [h.see hc hi, h'.see hc hi]
  have p : x.planes = x'.planes := UScalar.eq_of_val_eq (h.planes.trans h'.planes.symm)
  have c : x.count = x'.count := UScalar.eq_of_val_eq (h.count.trans h'.count.symm)
  cases x; cases x'; simp_all
/-- Two grids that the same planes hold agree inside. -/
theorem _root_.Refine.LargeEngine.Holds.agree (h : Holds ρ x g) (h' : Holds ρ x g') : g'.planes = g.planes ∧ g'.count = g.count ∧
    ∀ c < g.planes, ∀ i < g.count, (g.val c i : ZMod (size ρ)) = g'.val c i := by
  have p := h'.planes.symm.trans h.planes
  have k := h'.count.symm.trans h.count
  refine ⟨p, k, fun c hc i hi => ?_⟩
  rw [← (h.plane c hc).inside i hi, ← (h'.plane c (p ▸ hc)).inside i (k ▸ hi), k]
theorem _root_.Refine.LargeEngine.Holds.shown (h : Holds ρ x g) {c : ℕ} (hc : c < g.planes) (bits : ℕ) : g.shown ρ bits c =
    (List.range g.count).map fun i => lane ρ ((x.data.val.drop (c * wordsFor ρ g.count)).take (wordsFor ρ g.count)) i % 2 ^ bits :=
  List.map_congr_left fun _ hi => (h.plane c hc).low (List.mem_range.1 hi) bits
theorem _root_.Refine.LargeEngine.Plane.shown {l : List (UScalar ty)} {c : ℕ} (h : Plane ρ g.count l (g.val c)) (bits : ℕ) :
    g.shown ρ bits c = (List.range g.count).map fun i => lane ρ l i % 2 ^ bits :=
  List.map_congr_left fun _ hi => h.low (List.mem_range.1 hi) bits

/-! ## Data -/
theorem isData_none {d : base.Data} : IsData d none ↔ d = .None := by cases d <;> simp [IsData]
theorem isData_None {v : Vector} : IsData .None v ↔ v = none := by rcases v with _ | ⟨ρ, g⟩ <;> simp [IsData]
theorem _root_.Refine.LargeEngine.IsData.caps {d : base.Data} (h : IsData d (some (ρ, g))) : g.planes < 2 ^ 16 ∧ g.count < 2 ^ 44 := by
  cases d <;> cases ρ <;> first | exact h.elim | exact Holds.caps h
theorem _root_.Refine.LargeEngine.IsData.congr {d : base.Data} (h : IsData d (some (ρ, g))) (hp : g'.planes = g.planes)
    (hc : g'.count = g.count) (e : ∀ c < g.planes, ∀ i < g.count, (g.val c i : ZMod (size ρ)) = g'.val c i) : IsData d (some (ρ, g')) := by
  cases d <;> cases ρ <;> first | exact h.elim | exact Holds.congr h hp hc e
theorem _root_.Refine.LargeEngine.IsData.unique {d d' : base.Data} {v : Vector} (h : IsData d v) (h' : IsData d' v) : d = d' := by
  rcases v with _ | ⟨ρ, g⟩
  · rw [isData_none.1 h, isData_none.1 h']
  · cases ρ <;> cases d <;> first | exact h.elim | (cases d' <;> first | exact h'.elim | rw [Holds.unique rfl h h'])

end Refine.LargeEngine.Proof
