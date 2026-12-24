import Refine.LargeEngine.Proof.Rows.Of
/-! # The state after the notes -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof

section
variable {ρ : Ring}
theorem dual_plus (τ a b : Ten ρ) : dual τ (a + b) = dual τ a + dual τ b := funext fun d => by simp [dual, add_mul, sum_add_distrib]
theorem dual_nought (τ : Ten ρ) : dual τ 0 = 0 := funext fun d => by simp [dual]
/-- A sum over the ways to read is a sum over the terms. -/
theorem sum_reads (F : Read → Ten ρ → Ten ρ) (add : ∀ r a b, F r (a + b) = F r a + F r b) (zero : ∀ r, F r 0 = 0) {reads : List Read}
    (nd : reads.Nodup) {terms : List (Read × Ten ρ)} (h : ∀ t ∈ terms, t.1 ∈ reads) :
    ∑ i ∈ range reads.length, F (reads.getD i .Out) (termSum terms (reads.getD i .Out)) = (terms.map fun t => F t.1 t.2).sum := by
  induction terms with
  | nil => simp [termSum, zero]
  | cons t terms ih =>
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem (h t List.mem_cons_self)
    simp only [termSum, List.map_cons, List.sum_cons, add, sum_add_distrib] at ih ⊢
    rw [ih fun u hu => h u (List.mem_cons_of_mem _ hu), sum_eq_single k _ fun n => absurd (mem_range.2 hk) n]
    · rw [List.getD_eq_getElem _ _ hk, e, if_pos rfl]
    · intro j hj ne
      rw [List.getD_eq_getElem _ _ (mem_range.1 hj), if_neg, zero]
      rw [← e]
      exact fun q => ne ((List.Nodup.getElem_inj_iff nd).1 q).symm
theorem part_all (g : Grid) {n : ℕ} (h : g.count = n) : g.part 0 n = g := by
  subst h; simp [Grid.part]
end

variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) {ρ : Ring}
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
include K

theorem take_all_spec (v : alloc.vec.Vec S) {n : ℕ} {f : ℕ → Ten ρ} (h : Are I.sum v.val n f) (hn : n < 2 ^ 62) :
    check.side.Side.new_loop C ⟨0#usize, v.len⟩ v (alloc.vec.Vec.new T) ⦃ _ l => Are I.ten l.val n f ⦄ := by
  have W := w64 C
  unfold check.side.Side.new_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec S × alloc.vec.Vec T) => (Are I.sum y.1.val n fun i => if i < k then 0 else f i) ∧
    Are I.ten y.2.val k f) _ _ _ _ (by simp) ⟨by simpa using h, .nil⟩ ?_ ?_
  · rintro i it it' ⟨u, l⟩ hi nx ⟨hu, hl⟩
    have lt : i.val < n := h.1 ▸ hi
    simp only [check.side.Side.new_loop.body, nx, bind_tc_ok]
    step with hu.lend_vec lt as ⟨a, back, ha, hb⟩
    step with Check.take_spec C a _ ha as ⟨t, a', ht, ha'⟩
    step with hl.push (by simpa using ht) (by omega) as ⟨l', hl'⟩
    exact ⟨_, rfl, hb a' ▸ hu.set i.val (by simpa using ha') fun j _ _ => if_congr (by omega) rfl rfl, hl'⟩
  · rintro it it' ⟨u, l⟩ nx ⟨_, hl⟩
    simp only [check.side.Side.new_loop.body, nx, bind_tc_ok]
    exact ⟨_, rfl, h.1 ▸ hl⟩

variable {P : Plan} {me : ℕ} {x : check.side.Side Self L T S G U R (UScalar ty)} {val : List (Chk ρ)} (hP : Valid P.terms)
  (hv : List.Forall₂ I.one x.rows.values.val val) (hl : val.length = P.terms.slots.val * coords ρ)
  (hw : Are (IsElem ρ) x.weights.val P.terms.slots.val (ownWeight P me ρ))
include hP hv hl hw
theorem add_linear_spec {f : Read → Ten ρ} (hr : ∀ r ∈ x.rows.reads.val, ReadOk ρ r)
    (hf : List.Forall₂ (fun a r => I.ten a (f r)) x.linear.val x.rows.reads.val) (hm : I.room x.room) (i : Usize)
    (hi : i.val < x.rows.reads.val.length) (a : S) (e : Ten ρ) (ha : I.sum a e) : check.side.Side.add_linear C x i a ⦃ x' a' =>
      (∃ m, I.room m ∧ x' = { x with room := m }) ∧
        I.sum a' (e + dual (atMe P me val (x.rows.reads.val.getD i.val .Out)) (f (x.rows.reads.val.getD i.val .Out))) ⦄ := by
  unfold check.side.Side.add_linear
  step as ⟨r, hr'⟩
  have er : x.rows.reads.val.getD i.val .Out = r := by rw [hr', List.getD_eq_getElem _ _ hi]
  step with at_me_spec C x val r hP hv hl hw (hr r (hr' ▸ List.getElem_mem _)) as ⟨t, ht⟩
  step with columns_spec C t _ ht as ⟨c, hc⟩
  step with (Are.of_forall hf .Out).vec hi as ⟨u, hu⟩
  step with add_dual_spec C a c.deref u x.room e _ _ ha (by rwa [deref_val]) hu hm as ⟨a', m, ha', hm'⟩
  exact ⟨⟨m, hm', rfl⟩, by rwa [er] at ha' ⊢⟩
theorem linear_all_spec {f : Read → Ten ρ} (hr : ∀ r ∈ x.rows.reads.val, ReadOk ρ r)
    (hf : List.Forall₂ (fun a r => I.ten a (f r)) x.linear.val x.rows.reads.val) (hm : I.room x.room) (a : S) (ha : I.sum a 0) (n : Usize)
    (hn : n.val = x.rows.reads.val.length) : check.side.Side.start_loop C ⟨0#usize, n⟩ x a ⦃ x' a' => (∃ m, I.room m ∧ x' = { x with room := m }) ∧
      I.sum a' (∑ i ∈ range n.val, dual (atMe P me val (x.rows.reads.val.getD i .Out)) (f (x.rows.reads.val.getD i .Out))) ⦄ := by
  unfold check.side.Side.start_loop
  refine index_loop _ (fun k (y : _ × S) => (∃ m, I.room m ∧ y.1 = { x with room := m }) ∧
    I.sum y.2 (∑ i ∈ range k, dual (atMe P me val (x.rows.reads.val.getD i .Out)) (f (x.rows.reads.val.getD i .Out)))) _ _ _ _ (by simp)
    ⟨⟨_, hm, rfl⟩, ha⟩ ?_ ?_
  · rintro i it it' ⟨_, a⟩ hi nx ⟨⟨m, hm, rfl⟩, ha⟩
    simp only [check.side.Side.start_loop.body, nx, bind_tc_ok]
    step with add_linear_spec C (x := { x with room := m }) hP hv hl hw hr hf hm i (hn ▸ hi) a _ ha as ⟨x', a', m', hm', e, ha'⟩
    exact ⟨_, rfl, ⟨m', hm', e⟩, by rwa [sum_range_succ]⟩
  · rintro it it' ⟨y, a⟩ nx p
    simp only [check.side.Side.start_loop.body, nx, bind_tc_ok]
    exact ⟨_, rfl, p⟩
theorem start_spec {d : Slice base.Data} {pts : List Vector} {test : ℕ} (h : Scene P d pts me test ρ) (e : x.test.val = test)
    {terms : List (Read × Ten ρ)} (hr : x.rows.reads.val.Nodup ∧ (∀ r ∈ x.rows.reads.val, ReadOk ρ r) ∧ ∀ t ∈ terms, t.1 ∈ x.rows.reads.val)
    (hf : List.Forall₂ (fun a r => I.ten a (termSum terms r)) x.linear.val x.rows.reads.val) (hm : I.room x.room) (e1 : x.s.val = [])
    (e2 : x.y.val = []) (e3 : x.extra.val = []) : check.side.Side.start C x P d ⦃ r => ∃ theta s y extra room,
      r = { x with theta, s, y, extra, room } ∧ Columns I theta.val (atMe P me val .Out) ∧ List.Forall₂ I.ten s.val [0, 0, 0] ∧
      List.Forall₂ I.ten y.val [fun c => if c = 0 then 1 else 0, 0, tensor ρ (gridAt pts (wiresAt P test).y0.val)] ∧
      List.Forall₂ (fun a b => I.ten a.1 b.1 ∧ a.2.1.val = b.2.1 ∧ I.one a.2.2 b.2.2) extra.val
        [((terms.map fun t => dual (atMe P me val t.1) t.2).sum, 0, 1),
          (dual (atMe P me val .Unit) (tensor ρ (gridAt pts (wiresAt P test).x0.val)), 1, 1)] ∧ I.room room ⦄ := by
  have W := w64 C
  have one : C.node 1#usize ⦃ t => I.one t 1 ⦄ := spec_mono (Check.node_spec C 1#usize (by simp)) fun t ht => knot_one ρ ▸ ht
  have max := @Calls.wide W
  subst e
  unfold check.side.Side.start
  step with at_me_spec C x val .Out hP hv hl hw trivial as ⟨t, ht⟩
  step with columns_spec C t _ ht as ⟨theta, htheta⟩
  step with wires_spec C (P := P) { x with theta } h.rows as ⟨u, e0, e4, e5⟩
  subst u
  have ok := h.formed.tests _ e5
  simp only [TestOk, e4, h.ring] at ok
  obtain ⟨-, -, -, -, x0, y0, -⟩ := ok
  step as ⟨σ, hσ⟩
  subst σ
  step as ⟨n, hn⟩
  step as ⟨a, ha⟩
  step with linear_all_spec C (x := { x with theta }) hP hv hl hw hr.2.1 hf hm a ha x.linear.len hf.length_eq as ⟨x1, a1, m2, hm2, hx1, ha1⟩
  subst x1
  rw [show x.linear.len.val = x.rows.reads.val.length from hf.length_eq,
    sum_reads (fun r => dual (atMe P me val r)) (fun _ => dual_plus _) (fun _ => dual_nought _) hr.1 hr.2.2] at ha1
  step with Check.take_spec C a1 _ ha1 as ⟨u1, a2, hu1, ha2⟩
  step with one as ⟨o1, ho1⟩
  step with push64 x.extra (u1, 0#usize, o1) (by simp [e3]) as ⟨v1, hv1⟩
  step with at_me_spec C { x with theta, room := m2, extra := v1 } val .Unit hP hv hl hw trivial as ⟨t3, ht3⟩
  step with columns_spec C t3 _ ht3 as ⟨c3, hc3⟩
  step as ⟨j⟩
  step as ⟨f, hf⟩
  subst f
  simp only [Bool.false_eq_true, if_false, bind_assoc]
  step with held_within C h.data h.stands (within_of x0.1) as ⟨p, p1, p2, p3⟩
  step with whole_spec C p _ 0#usize n p1 p2 (by simp; omega) (by omega) as ⟨t5, ht5⟩
  step with add_dual_spec C a2 c3.deref t5 m2 _ _ _ ha2 (by rwa [deref_val]) ht5 hm2 as ⟨z, ha3, hm3⟩
  obtain ⟨a3, m3⟩ := z
  step with Check.take_spec C a3 _ ha3 as ⟨u2, _, hu2, _⟩
  step with one as ⟨o2, ho2⟩
  step with push64 v1 (u2, 1#usize, o2) (by simp [hv1, e3]) as ⟨v2, hv2⟩
  step with one as ⟨o3, ho3⟩
  step with first_lane_spec C o3 _ ho3 as ⟨l1, hl1⟩
  step as ⟨j'⟩
  step as ⟨f, hf⟩
  subst f
  simp only [Bool.false_eq_true, if_false, bind_assoc]
  step with held_within C h.data h.stands (within_of y0.1) as ⟨q, q1, q2, q3⟩
  step with whole_spec C q _ 0#usize n q1 q2 (by simp; omega) (by omega) as ⟨t6, ht6⟩
  rw [zero_add, part_all _ (p3.trans hn.symm)] at hu2
  rw [part_all _ (q3.trans hn.symm)] at ht6
  step as ⟨t8, ht8⟩
  step as ⟨s1, hs1⟩
  step with extend_spec' _ K.copies.2 x.s s1 (by simp [e1, hs1]; omega) as ⟨v3, hv3⟩
  step as ⟨t9, ht9⟩
  step as ⟨s2, hs2⟩
  step with extend_spec' _ K.copies.2 x.y s2 (by simp [e2, hs2]; omega) as ⟨v4, hv4⟩
  refine ⟨theta, v3, v4, v2, m3, rfl, htheta, ?_, ?_, ?_, hm3⟩
  · simpa [hv3, e1, hs1, List.replicate] using ht8
  · simpa [hv4, e2, hs2] using ⟨hl1, ht9, ht6⟩
  · simpa [hv2, hv1, e3] using ⟨hu1, ho1, hu2, ho2⟩
omit hP hv hl hw

theorem side_new_spec {P : Plan} {d : Slice base.Data} {pts : List Vector} {me test : Usize} (h : Scene P d pts me.val test.val ρ)
    (g : Array U8 64#usize) (without : U64) (Z : Sided ρ) (e : Sided.start P pts me.val ρ test.val (bytes g.val) = some Z) :
    check.side.Side.new C P d test me g without ⦃ r => IsSide I P me.val test.val r Z ∧ Staged P Z 0 False ⦄ := by
  have W := w64 C
  obtain ⟨⟨⟨val, A⟩, s'⟩, er, rfl⟩ := Option.map_eq_some_iff.1 e
  have B := capped h.formed ρ
  obtain ⟨hv, count⟩ := counted_rows h.formed.toShaped er
  have lay := (Build.layouts_holds W.out P ρ h.formed.toShaped h.formed.mass).1
  have valid := h.formed.terms
  have staged : Staged P (ρ := ρ) ⟨val, A, [0, 0, 0], [fun c => if c = 0 then 1 else 0, 0, tensor ρ (gridAt pts (wiresAt P test.val).y0.val)],
      [((A.terms.map fun t => dual (atMe P me.val val t.1) t.2).sum, 0, 1),
        (dual (atMe P me.val val .Unit) (tensor ρ (gridAt pts (wiresAt P test.val).x0.val)), 1, 1)], [], [], 0⟩ 0 False :=
    ⟨hv, ⟨rfl, by simp, by simp⟩, ⟨rfl, by simp⟩, ⟨by rw [if_pos (by have := B.stay.1; omega)]; exact count.groups.1, count.groups.2⟩, count.sets,
      by simp, nofun⟩
  unfold check.side.Side.new
  step as ⟨σ, hσ⟩
  subst σ
  step with lay as ⟨y, y1, y2, y3, y4, y5⟩
  have isLay : IsLay y (layout P.steps.val ρ) := ⟨y1, y2, y3, y4, y5⟩
  step as ⟨m, hm⟩
  step with weights_spec C P me valid h.rank as ⟨w, hw⟩
  step with coins_spec C "large-engine/weights" (by unfold Label; decide +kernel) g as ⟨st, hst⟩
  step with of_spec C h.formed h.data h.stands y.width y1 st hst without m hm er as ⟨rows, m1, hx, hm1⟩
  have few := reads_small hx.reads.1 hx.reads.2.1
  simp only [alloc.vec.Vec.with_capacity]
  step with take_all_spec C rows.sums (Are.of_forall (r := fun a r => I.sum a (termSum A.terms r)) hx.sums .Out) (by omega) as ⟨v, lin, hlin⟩
  have hlin : List.Forall₂ (fun a r => I.ten a (termSum A.terms r)) lin.val rows.reads.val := Are.forall_getD (d := .Out) hlin
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  have := B.stay
  have := B.sizes
  have := B.width
  have := degree_le ρ
  have up : ∀ a b, 0 < b → upTo a b ≤ a := fun a b hb => by
    rw [upTo, Nat.div_le_iff_le_mul_add_pred hb]
    have := Nat.le_mul_of_pos_left a hb
    omega
  step with (IsLay.blocks isLay).vec (i := 0#usize) (by simp; omega) as ⟨b, hb⟩
  have b2 : 2 ≤ b.val := hb ▸ (B.block _ (by omega)).1
  step with ceil64 y.stars b (by omega) as ⟨i3, hi3⟩
  have := up y.stars.val b.val (by omega)
  step with add64 3#usize i3 (by simp; omega) as ⟨stars, hstars⟩
  have early : (if y.stay = 2#usize then do
        let i4 ← y.blocks.index_usize 1#usize
        core.num.Usize.div_ceil stars i4
      else ok stars) ⦃ r => r.val ≤ stars.val ⦄ := by
    split
    · have two : y.stay.val = 2 := by scalar_tac
      step with (IsLay.blocks isLay).vec (i := 1#usize) (by simp; omega) as ⟨b, hb⟩
      have b2 : 2 ≤ b.val := hb ▸ (B.block _ (by omega)).1
      exact spec_mono (ceil64 stars b (by omega)) fun r hr => hr ▸ up _ _ (by omega)
    · simp
  refine spec_bind early fun i hi => ?_
  have := Nat.mul_le_mul (show y.each.val ≤ 2 ^ 35 by omega) (show y.width.val ≤ 256 by omega)
  step with mul64 y.each y.width (by omega) as ⟨i4, hi4⟩
  step with add64 i i4 (by omega) as ⟨i5⟩
  step as ⟨most⟩
  step as ⟨z, hz⟩
  step as ⟨t1, ht1⟩
  refine spec_mono (start_spec C (x := ⟨test, me, y, { rows with sums := .new S }, lin, w, z, _, _, _, _, _, _, t1, m1, without⟩) valid hx.values hv hw
    h rfl hx.reads hlin hm1 rfl rfl rfl) ?_
  rintro _ ⟨theta, s, y, extra, m, rfl, h1, h2, h3, h4, h5⟩
  exact ⟨⟨⟨rfl, rfl, isLay⟩, hx.values, hx.left, hx.right, hx.weights, hx.sets, hx.reads, hlin, hw.forall, hz, h1.forall, h2, h3, h4, .nil, .nil, ht1,
    h5⟩, staged⟩

end Refine.LargeEngine.Sides
