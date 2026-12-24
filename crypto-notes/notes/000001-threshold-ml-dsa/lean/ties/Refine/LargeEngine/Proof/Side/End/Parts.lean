import Refine.LargeEngine.Proof.Side.Terms
import Refine.LargeEngine.Proof.Side.Whole
/-! # The parts of X against the opened slots -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof
variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) {ρ : Ring}
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
include K
variable {P : Plan} {d : Slice base.Data} {pts : List Vector} {me test : ℕ} {x : check.side.Side Self L T S G U R (UScalar ty)} {Z : Sided ρ}

omit K in
theorem dual_add (τ a b : Ten ρ) : dual τ (a + b) = dual τ a + dual τ b := funext fun _ => by simp [dual, add_mul, sum_add_distrib]
omit K in
theorem dual_zero (τ : Ten ρ) : dual τ 0 = 0 := funext fun _ => by simp [dual]
omit K in
theorem zero_dual (a : Ten ρ) : dual 0 a = 0 := funext fun _ => by simp [dual, applied, pairing]
omit K in
/-- Terms with one way to read may be added up first. -/
theorem by_reads {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (F : Read → M → N) (h0 : ∀ r, F r 0 = 0)
    (h1 : ∀ r a b, F r (a + b) = F r a + F r b) {reads : List Read} (nd : reads.Nodup) (l : List (Read × M)) (h : ∀ t ∈ l, t.1 ∈ reads) :
    (reads.map fun r => F r (l.map fun t => if t.1 = r then t.2 else 0).sum).sum = (l.map fun t => F t.1 t.2).sum := by
  induction l with
  | nil => simp [h0]
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, h1, List.sum_map_add]
    rw [ih fun u hu => h u (List.mem_cons_of_mem _ hu), ← List.sum_toFinset _ nd,
      sum_eq_single_of_mem t.1 (List.mem_toFinset.2 (h t List.mem_cons_self)) fun r _ ne => by rw [if_neg ne.symm, h0], if_pos rfl]

theorem read_plane (s : Slice (UScalar ty)) {n : ℕ} {f : ℕ → ℤ} (h : Plane ρ n s.val f) (hn : degreeOf ρ ≤ n) :
    C.read s 0#usize ⦃ r => I.one r (ofCoefs ρ f) ⦄ :=
  spec_mono (K.read s 0#usize (by have := h.room; simp; omega) (by simp) h.reduced) fun r p => by
    rwa [ofCoefs_congr K.computes (g := f) fun i hi => by simpa [see] using h.inside i (by omega)] at p
theorem whole_all (p : Planes Self (UScalar ty)) (g : Grid) (n : Usize) (hp : Holds ρ p g) (hg : g.planes = coords ρ) (hn : g.count = n.val)
    (hc : n.val ≤ degreeOf ρ) : check.side.whole C p 0#usize n ⦃ r => I.ten r (tensor ρ g) ⦄ :=
  spec_mono (whole_spec C p g 0#usize n hp hg (by simp [hn]) hc) fun _ h =>
    K.ten_congr _ _ _ (fun c _ => ofCoefs_same fun t _ => by simp [hn]) h
theorem slot_spec (p : Planes Self (UScalar ty)) (g : Grid) (s : Usize) {n : ℕ} (hp : Holds ρ p g) (hg : g.planes = n * coords ρ)
    (hc : g.count = degreeOf ρ) (hs : s.val < n) :
    check.side.slot C p s ⦃ r => I.ten r fun c => ofCoefs ρ (g.val (coords ρ * s.val + c)) ⦄ := by
  have := w64 C
  have := hp.caps
  have m : s.val * coords ρ + coords ρ ≤ n * coords ρ := succ_mul_le hs
  rw [mul_comm] at m
  unfold check.side.slot
  rw [K.ring]
  simp only [bind_tc_ok]
  refine spec_bind (Ring.planes_spec ρ) fun w hw => spec_bind K.none fun y hy => ?_
  unfold check.side.slot_loop
  refine index_loop _ (fun k (u : T) => I.ten u fun c => if c < k then ofCoefs ρ (g.val (coords ρ * s.val + c)) else 0) _ _ _ _ (by simp)
    (K.ten_congr _ _ _ (fun _ _ => by simp) hy) ?_ ?_
  · rintro i it it' u hi nx hu
    simp only [check.side.slot_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hw] at hi
    refine spec_bind (mul_is w s (by rw [hw]) (by omega)) fun a ea => spec_bind (add_is a i (by rw [ea]) (by omega)) fun b eb =>
      spec_bind (Calls.Planes.plane_spec _ p g hp b (by omega)) fun q hq => spec_bind (read_plane C q hq hc.ge) fun t ht =>
      spec_bind (K.set_lane _ _ _ _ _ hu hi ht) fun u' h => (spec_ok _).2 ⟨_, rfl, K.ten_congr _ _ _ (fun c _ => ?_) h⟩
    by_cases e : c = i.val
    · simp [e, eb]
    · rw [Function.update_of_ne e]; exact if_congr (by omega) rfl rfl
  · rintro it it' u nx hu
    simp only [check.side.slot_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, K.ten_congr _ _ _ (fun c hc => if_pos (hw ▸ hc)) hu⟩

theorem opened_spec (v : Valid P.terms) (h : IsSide I P me test x Z) (hl : Z.values.length = P.terms.slots.val * coords ρ) (r : Read)
    (hr : ReadOk ρ r) (shown : Slice T) {f : ℕ → Ten ρ} (hs : Are I.ten shown.val P.terms.slots.val f) :
    check.side.Side.opened C x r shown ⦃ c x' => Columns I c.val (∑ s ∈ range P.terms.slots.val, dual (readAt P Z.values r s) (f s)) ∧
      IsSide I P me test x' Z ∧ x'.rows = x.rows ⦄ := by
  have hn : (Slice.len shown).val = P.terms.slots.val := by simpa using hs.1
  have := v.slots
  have := v.apart
  unfold check.side.Side.opened
  refine spec_bind K.sum fun s h0 => spec_bind (Pₘ := fun (i : Usize) => i.val ≤ P.terms.slots.val ∧
    ∀ s, i.val ≤ s → s < P.terms.slots.val → readAt P Z.values r s = 0) ?_ fun i ⟨h1, h2⟩ =>
    spec_bind (Pₘ := fun (u : check.side.Side Self L T S G U R (UScalar ty) × S) => (IsSide I P me test u.1 Z ∧ u.1.rows = x.rows) ∧
      I.sum u.2 (∑ s ∈ range i.val, dual (readAt P Z.values r s) (f s))) ?_ fun ⟨y, u⟩ ⟨h3, h4⟩ =>
    spec_bind (K.take _ _ h4) fun ⟨t, _⟩ ⟨h5, _⟩ => spec_bind (columns_spec C _ _ h5) fun c h6 => (spec_ok _).2 ⟨?_, h3⟩
  · cases r <;> refine (spec_ok _).2 ⟨by first | omega | (simp; omega), fun s h1 h2 => ?_⟩
    case Lane => exact funext fun c => if_neg (by simp at h1; omega)
    all_goals omega
  · unfold check.side.Side.opened_loop
    refine index_loop _ (fun k (u : check.side.Side Self L T S G U R (UScalar ty) × S) => (IsSide I P me test u.1 Z ∧ u.1.rows = x.rows) ∧
      I.sum u.2 (∑ s ∈ range k, dual (readAt P Z.values r s) (f s))) _ _ _ _ (by simp) ⟨⟨h, rfl⟩, by simpa using h0⟩ ?_ ?_
    · rintro j it it' ⟨y, u⟩ hj nx ⟨⟨q1, q2⟩, q3⟩
      simp only [check.side.Side.opened_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (functional_spec C r _ Z.values _ j hr (deref_val y.rows.values ▸ q1.values) (hn ▸ hl) (by omega) (by omega)) fun τ hτ =>
        spec_bind (columns_spec C _ _ hτ) fun c hc => spec_bind (hs.index (by omega)) fun t ht =>
        spec_bind (add_dual_spec C u _ t y.room _ _ _ q3 (deref_val c ▸ hc) ht q1.room) fun ⟨u', m⟩ ⟨p1, p2⟩ =>
        (spec_ok _).2 ⟨_, rfl, ⟨with_room q1 p2, q2⟩, ?_⟩
      rw [hn] at p1
      rwa [sum_range_succ]
    · rintro it it' ⟨y, u⟩ nx q
      simp only [check.side.Side.opened_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, q⟩
  · rwa [sum_subset (range_subset_range.2 h1) fun s p1 p2 => by rw [h2 s (by simpa using p2) (mem_range.1 p1), zero_dual]] at h6

/-- Part i of X: its way to read, its factor and its element. -/
def partAt (Z : Sided ρ) (reads : List Read) (g : Grid) (i : ℕ) : Read × Chk ρ × Ten ρ :=
  if i < reads.length then
    (reads.getD i .Out, (Z.extra.getD 0 (0, 0, 0)).2.2, (Z.rows.terms.map fun t => if t.1 = reads.getD i .Out then t.2 else 0).sum)
  else if reads.length < i then (.Out, 1, Z.s.getD 0 0) else (.Unit, (Z.extra.getD 1 (0, 0, 0)).2.2, tensor ρ g)
theorem side_part_spec (h : IsSide I P me test x Z) (he : Z.extra.length = 2) (hs : 1 ≤ Z.s.length) (i : Usize) (p : Planes Self (UScalar ty))
    (g : Grid) (hp : Holds ρ p g) (hg : g.planes = coords ρ) (hc : g.count = degreeOf ρ) :
    check.side.Side.part C x i p ⦃ r a t => let y := partAt Z x.rows.reads.val g i.val
      r = y.1 ∧ ReadOk ρ r ∧ I.one a y.2.1 ∧ I.ten t y.2.2 ⦄ := by
  have := w64 C
  have hl : (alloc.vec.Vec.len x.linear).val = x.rows.reads.val.length := by simpa using h.linear.length_eq
  unfold check.side.Side.part
  dsimp only
  split
  · have lt : i.val < x.rows.reads.val.length := by scalar_tac
    have A : Are (fun a b => a = b ∧ ReadOk ρ a) x.rows.reads.val x.rows.reads.val.length (x.rows.reads.val.getD · .Out) :=
      ⟨rfl, fun j hj => ⟨(List.getD_eq_getElem _ _ hj).symm, h.reads.2.1 _ (List.getElem_mem _)⟩⟩
    rw [partAt, if_pos lt]
    exact spec_bind (A.at lt) fun r hr => spec_bind ((extras h).at (i := 0#usize) (by simp [he])) fun ⟨_, _, a⟩ ⟨_, _, ha⟩ =>
      spec_bind ((Are.of_forall h.linear .Out).at lt) fun t ht => (spec_ok _).2 ⟨hr.1, hr.2, ha, ht⟩
  · split
    · rw [partAt, if_neg (c := i.val < _) (by scalar_tac), if_pos (by scalar_tac)]
      exact spec_bind (K.node 1#usize (by simp)) fun a ha => spec_bind ((Are.of_forall h.s 0).at (i := 0#usize) hs) fun t ht =>
        (spec_ok _).2 ⟨rfl, trivial, knot_one ρ ▸ ha, ht⟩
    · rw [partAt, if_neg (c := i.val < _) (by scalar_tac), if_neg (c := _ < i.val) (by scalar_tac)]
      refine spec_bind rule.X0_spec fun j _ => ?_
      simp only [rule.off, bind_tc_ok, Bool.false_eq_true, if_false, K.ring]
      exact spec_bind ((extras h).at (i := 1#usize) (by simp [he])) fun ⟨_, _, a⟩ ⟨_, _, ha⟩ => spec_bind (Ring.degree_spec ρ) fun n hn =>
        spec_bind (whole_all C p g n hp hg (by omega) hn.le) fun t ht => (spec_ok _).2 ⟨rfl, trivial, ha, ht⟩
theorem add_part_spec (v : Valid P.terms) (h : IsSide I P me test x Z) {l : ℕ} {sent : Prop} (z : Staged P Z l sent) (i : Usize)
    (p : Planes Self (UScalar ty)) (g : Grid) (hp : Holds ρ p g) (hg : g.planes = coords ρ) (hc : g.count = degreeOf ρ) (shown : Slice T)
    {f : ℕ → Ten ρ} (hs : Are I.ten shown.val P.terms.slots.val f) (a b : S) {e : Ten ρ} (ha : I.sum a e) (hb : I.sum b 0) :
    check.side.Side.add_part C x i p shown a b ⦃ x' a' b' => let y := partAt Z x.rows.reads.val g i.val
      (IsSide I P me test x' Z ∧ x'.rows = x.rows) ∧ I.sum b' 0 ∧
      I.sum a' (e + dual (∑ s ∈ range P.terms.slots.val, dual (readAt P Z.values y.1 s) (f s)) (y.2.1 • y.2.2)) ⦄ := by
  unfold check.side.Side.add_part
  refine spec_bind (side_part_spec C h z.extra.1 z.entries.2.1 i p g hp hg hc) fun ⟨r, y, t⟩ ⟨h1, h2, h3, h4⟩ =>
    spec_bind (K.add_scaled_by _ _ _ _ _ _ _ hb h3 h4 h.room) fun ⟨b1, m⟩ ⟨h5, h6⟩ => spec_bind (K.take _ _ h5) fun ⟨t1, b2⟩ ⟨h7, h8⟩ =>
    spec_bind (opened_spec C v (with_room h h6) z.values r h2 shown hs) fun ⟨c, x1⟩ ⟨h9, p1, p2⟩ =>
    spec_bind (add_dual_spec C a _ t1 x1.room _ _ _ ha (deref_val c ▸ h9) h7 p1.room) fun ⟨a1, m1⟩ ⟨p3, p4⟩ =>
    spec_bind (wiped K.wipes.2.1 t1) fun _ _ => (spec_ok _).2 ⟨⟨with_room p1 p4, p2⟩, h8, ?_⟩
  rwa [zero_add, h1] at p3

end Refine.LargeEngine.Sides
