import Refine.LargeEngine.Proof.Side.Terms
import Refine.LargeEngine.Proof.Rows.Kit
/-! # The test of form in a ring with rows -/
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
theorem filtered {α γ : Type} (p : α → Prop) (f : α → Coins (List γ)) {l : List α} {c c' : Source} {r : List (List γ)}
    (h : (l.filter p).mapM f c = some (r, c')) :
    ∃ r', l.mapM (fun a => if p a then f a else pure []) c = some (r', c') ∧ r'.flatten = r.flatten := by
  induction l generalizing c r with
  | nil => exact ⟨r, h, rfl⟩
  | cons a l ih =>
    by_cases e : p a
    · rw [List.filter_cons_of_pos (by simpa)] at h
      obtain ⟨b, s, r₁, e1, e2, rfl⟩ := cons_some h
      obtain ⟨r', e3, e4⟩ := ih e2
      refine ⟨b :: r', ?_, by simp [e4]⟩
      rw [List.mapM_cons, if_pos e]
      change (f a c).bind _ = _
      rw [e1]
      change ((l.mapM _ : Coins _) s).bind _ = _
      rw [e3]; rfl
    · rw [List.filter_cons_of_neg (by simpa)] at h
      obtain ⟨r', e3, e4⟩ := ih h
      refine ⟨[] :: r', ?_, by simp [e4]⟩
      rw [List.mapM_cons, if_neg e]
      change ((l.mapM _ : Coins _) c).bind _ = _
      rw [e3]; rfl

theorem raised_spec (t : points.Terms) (j : Usize) (h : Valid t) (hj : j.val < t.n.val) :
    check.side.raised C.baseHeldInst.BaseInst t j ⦃ r => IsElem ρ r (pointAt t ρ j.val ^ (t.slots.val - 1)) ⦄ := by
  have := w64 C
  have ⟨a1, a2⟩ := h.apart
  have ⟨s1, s2, s3⟩ := h.slots
  have mono : ∀ k j, j + k < t.n.val → numberAt t j ≤ numberAt t (j + k) := fun k => by
    induction k with
    | zero => exact fun _ _ => le_rfl
    | succ k ih => exact fun j hj => (ih j (by omega)).trans (h.rising _ hj).le
  have := mono (t.n.val - 1 - j.val) j.val (by omega)
  rw [show j.val + (t.n.val - 1 - j.val) = t.n.val - 1 by omega] at this
  unfold check.side.raised check.side.raised_loop
  refine spec_bind (Terms.point_spec _ t j (by omega)) fun own ho => spec_bind (points.constant_spec 1#u64 1 (scalar_one ρ)) fun p hp =>
    span_loop stepsSize _ (fun k (a : Element) => IsElem ρ a (pointAt t ρ j.val ^ (k - 1))) _ _ _ _ (by simpa using hp) ?_ ?_
  · rintro i it it' a h1 hi nx ha
    simp only [check.side.raised_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (points.mul_spec _ K.computes _ _ _ _ ha ho) fun a' h' => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
    rwa [← pow_succ, show i.val - 1 + 1 = i.val + 1 - 1 by simp at h1; omega] at h'
  · rintro it it' a nx ha
    simp only [check.side.raised_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [max_eq_right (by simpa)] at ha⟩

/-- The two sums of the test. -/
abbrev Both (I : Sight ρ L T S G U R) (a : Array S 2#usize) (e f : Ten ρ) : Prop := Are I.sum a.val 2 fun i => if i = 0 then e else f
omit K in
theorem lend_array {α β : Type} {r : α → β → Prop} {f : ℕ → β} {N : Usize} {a : Array α N} {n : ℕ} (h : Are r a.val n f) {i : Usize}
    (hi : i.val < n) : Array.index_mut_usize a i ⦃ x back => r x (f i.val) ∧ ∀ y, (back y).val = a.val.set i.val y ⦄ :=
  spec_mono (Array.index_mut_usize_spec a i (by have := h.1; scalar_tac)) fun x e => by
    obtain ⟨x, b⟩ := x
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h.2 _ _, fun y => by simp⟩
/-- The weights of one run. -/
abbrev weighed (ρ : Ring) (two : Prop) (t : Ten ρ) : Coins (Ten ρ × Ten ρ) := do
  let a ← drawChk ρ
  if two then (fun b => (a • t, b • t)) <$> (drawChk ρ : Coins _) else pure (a • t, 0)
theorem sides_spec (h : IsSide I P me test x Z) (sides : Usize) (two : Prop) (hs : sides.val = if two then 2 else 1) (st : mldsa.keccak.Stream)
    (sums : Array S 2#usize) (p : G) (g : Grid) {e f : Ten ρ} {c c' : Source} {y : Ten ρ × Ten ρ} (hp : I.group p g) (hc : From st c)
    (hb : Both I sums e f) (hy : weighed ρ two (tensor ρ g) c = some (y, c')) :
    check.side.Side.impl.test_loop0_loop0 C ⟨0#usize, sides⟩ x st sums p ⦃ x' st' s' =>
      IsSide I P me test x' Z ∧ From st' c' ∧ Both I s' (e + y.1) (f + y.2) ⦄ := by
  obtain ⟨a, c₁, e1, e2⟩ := bind_some hy
  obtain ⟨b, e3, rfl⟩ : ∃ b, (if two then drawChk ρ c₁ = some (b, c') else c' = c₁ ∧ b = 0) ∧ y = (a • tensor ρ g, b • tensor ρ g) := by
    split at e2
    · obtain ⟨b, e3, rfl⟩ := map_some e2
      exact ⟨b, by rwa [if_pos ‹_›], rfl⟩
    · obtain ⟨rfl, rfl⟩ := pure_some e2
      exact ⟨0, by rw [if_neg ‹_›]; exact ⟨rfl, rfl⟩, by simp⟩
  unfold check.side.Side.impl.test_loop0_loop0
  refine index_loop _ (fun k (u : check.side.Side Self L T S G U R (UScalar ty) × mldsa.keccak.Stream × Array S 2#usize) =>
    IsSide I P me test u.1 Z ∧ From u.2.1 (if k = 0 then c else if k = 1 then c₁ else c') ∧
    Both I u.2.2 (e + if k = 0 then 0 else a • tensor ρ g) (f + if k ≤ 1 then 0 else b • tensor ρ g)) _ _ _ _ (by simp)
    ⟨h, hc, by simpa using hb⟩ ?_ ?_
  · rintro k it it' ⟨z, s, u⟩ hk nx ⟨q1, q2, q3⟩
    simp only [check.side.Side.impl.test_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    have k2 : k.val = 0 ∨ k.val = 1 ∧ two := by split at hs <;> simp [*] <;> omega
    obtain ⟨w, c₂, d1, d2, d3⟩ : ∃ w c₂, drawChk ρ (if k.val = 0 then c else if k.val = 1 then c₁ else c') = some (w, c₂) ∧
        w = (if k.val = 0 then a else b) ∧ c₂ = if k.val = 0 then c₁ else c' := by
      rcases k2 with k0 | ⟨k1, t⟩
      · exact ⟨a, c₁, by simpa [k0] using e1, by simp [k0], by simp [k0]⟩
      · exact ⟨b, c', by simpa [k1, t] using e3, by simp [k1], by simp [k1]⟩
    refine spec_bind (lend_array q3 (by omega)) fun ⟨t, back⟩ ⟨ht, hb⟩ => spec_bind (K.draw_one _ _ _ _ q2 d1) fun ⟨w', s'⟩ ⟨h1, h2⟩ =>
      spec_bind (K.add_group _ _ _ _ _ _ _ ht h1 hp q1.room) fun ⟨t', m⟩ ⟨h3, h4⟩ => (spec_ok _).2 ⟨_, rfl, with_room q1 h4, ?_, ?_⟩
    · rcases k2 with k0 | ⟨k1, -⟩ <;> simpa [*] using h2
    · unfold Both
      dsimp only
      rw [hb]
      refine q3.set _ ?_ fun j hj ne => ?_
      · rcases k2 with k0 | ⟨k1, -⟩ <;> simpa [*] using h3
      · rcases k2 with k0 | ⟨k1, -⟩
        · simp [show j = 1 by omega, k0]
        · simp [show j = 0 by omega, k1]
  · rintro it it' ⟨z, s, u⟩ nx ⟨q1, q2, q3⟩
    simp only [check.side.Side.impl.test_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, q1, ?_⟩
    split at hs
    · exact ⟨by simpa [hs] using q2, by simpa [hs] using q3⟩
    · obtain ⟨rfl, rfl⟩ := (if_neg ‹_› ▸ e3 :)
      exact ⟨by simpa [hs] using q2, by simpa [hs] using q3⟩

theorem test_spec (h : IsSide I P me test x Z) (o : Planes Self (UScalar ty)) (g : Grid) (count sides : Usize) (two : Prop)
    (hs : sides.val = if two then 2 else 1) (st : mldsa.keccak.Stream) (sums : Array S 2#usize) {e f : Ten ρ} {c c' : Source}
    {y : List (Ten ρ × Ten ρ)} (ho : Holds ρ o g) (hp : g.planes = coords ρ) (hn : count.val = g.count) (hc : From st c) (hb : Both I sums e f)
    (hy : (List.range (upTo g.count (degreeOf ρ / coords ρ))).mapM (fun k => weighed ρ two (tensor ρ (g.part (degreeOf ρ / coords ρ * k)
      (min (degreeOf ρ / coords ρ) (g.count - degreeOf ρ / coords ρ * k))))) c = some (y, c')) :
    check.side.Side.impl.test C x o count sides st sums ⦃ x' st' s' =>
      IsSide I P me test x' Z ∧ From st' c' ∧ Both I s' (e + (y.map (·.1)).sum) (f + (y.map (·.2)).sum) ⦄ := by
  have := w64 C
  have := ho.caps
  have pos : 0 < degreeOf ρ / coords ρ := by cases ρ <;> simp [degreeOf, coords]
  have le : degreeOf ρ / coords ρ ≤ degreeOf ρ := Nat.div_le_self _ _
  unfold check.side.Side.impl.test
  rw [K.ring]
  simp only [bind_tc_ok]
  refine spec_bind (Ring.degree_spec ρ) fun n en => spec_bind (Ring.planes_spec ρ) fun w ew =>
    spec_bind (div_is n w (ew ▸ coords_pos ρ)) fun low el => ?_
  rw [en, ew] at el
  refine spec_bind (ceil_is count low (by omega)) fun k ek => ?_
  unfold check.side.Side.impl.test_loop0
  refine coins_loop _ _ _ (fun old c (u : check.side.Side Self L T S G U R (UScalar ty) × mldsa.keccak.Stream × Array S 2#usize) =>
    IsSide I P me test u.1 Z ∧ From u.2.1 c ∧ Both I u.2.2 (e + (old.map (·.1)).sum) (f + (old.map (·.2)).sum)) _ k (by simp [ek, el, hn]) _ hy
    ⟨h, hc, by simpa using hb⟩ ?_ ?_
  · rintro i it it' ⟨z, s, u⟩ old b c₁ c₂ hi nx - - e1 ⟨q1, q2, q3⟩
    simp only [check.side.Side.impl.test_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.getElem_range] at e1
    have lt : degreeOf ρ / coords ρ * i.val < g.count := (lt_upTo pos).1 (by simpa using hi)
    refine spec_bind (mul_is low i (by rw [el]) (by omega)) fun a ea => spec_bind (sub_is count a (by omega)) fun r er =>
      spec_bind (min_is low r) fun len e2 => spec_bind (mul_is low i (by rw [el]) (by omega)) fun a' ea' =>
      spec_bind (K.group o g a' len 0#usize 1#usize len ho hp (by omega) (by simp) (by omega) (by simp)) fun p h1 => ?_
    have h2 : I.group p (g.part (degreeOf ρ / coords ρ * i.val) (min (degreeOf ρ / coords ρ) (g.count - degreeOf ρ / coords ρ * i.val))) := by
      rw [← ea', ← hn, ← el, ea', ← ea, ← er, ← e2, ea, ← ea']
      exact Check.group_congr C h1 ⟨rfl, fun c _ t ht => by simp [spaced, show t < len.val from ht]⟩
    exact spec_bind (sides_spec C q1 sides two hs s u p _ h2 q2 q3 e1) fun ⟨z', s', u'⟩ ⟨p1, p2, p3⟩ =>
      spec_bind (wiped K.wipes.2.2.2.1 p) fun _ _ => (spec_ok _).2 ⟨_, rfl, p1, p2, by simpa [add_assoc] using p3⟩
  · rintro it it' ⟨z, s, u⟩ nx q
    simp only [check.side.Side.impl.test_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q⟩

theorem form_loop_spec (h : Scene P d pts me test ρ) (hx : IsSide I P me test x Z) (blind : Wire) (st : mldsa.keccak.Stream)
    (sums : Array S 2#usize) {c c' : Source} {r : List (List (Ten ρ × Ten ρ))} (hst : From st c) (hb : Both I sums 0 0)
    (e1 : (List.range P.nodes.val.length).mapM (fun i => if Tested P ρ blind i then formTerms P pts ρ i else pure []) c = some (r, c')) :
    check.side.Side.form_loop C ⟨0#usize, alloc.vec.Vec.len P.nodes⟩ x P.terms P.nodes P.steps P.pools P.last P.tests P.groups P.values d blind st sums
      ⦃ x' s' => IsSide I P me test x' Z ∧ Both I s' (r.flatten.map (·.1)).sum (r.flatten.map (·.2)).sum ⦄ := by
  have := w64 C
  have N : Are (· = ·) P.nodes.val P.nodes.val.length (nodeAt P) := ⟨rfl, fun i hi => (node_at hi).symm⟩
  unfold check.side.Side.form_loop
  refine coins_loop _ _ _ (fun old c (u : check.side.Side Self L T S G U R (UScalar ty) × mldsa.keccak.Stream × Array S 2#usize) =>
    IsSide I P me test u.1 Z ∧ From u.2.1 c ∧ Both I u.2.2 (old.flatten.map (·.1)).sum (old.flatten.map (·.2)).sum) _ _ (by simp) _ e1
    ⟨hx, hst, hb⟩ ?_ ?_
  · rintro i it it' ⟨z, s, u⟩ old b c₁ c₂ hi nx - - e1 ⟨q1, q2, q3⟩
    simp only [check.side.Side.form_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, K.ring]
    rw [List.getElem_range] at e1
    rw [List.length_range] at hi
    refine spec_bind (tested_spec P ρ _ i hi) fun w hw => ?_
    split
    · have tt := hw.1 ‹_›
      rw [if_pos tt] at e1
      refine spec_bind (N.at hi) fun n en => spec_bind (Shape.single_spec _) fun b3 e3 => spec_bind
        (Pₘ := fun (v : check.side.Side Self L T S G U R (UScalar ty) × Bool) => v = (z, b3)) ?_ fun _ ev => ?_
      · split
        · step as ⟨i2⟩
          step as ⟨b4, e4⟩
          simp [*]
        · exact (spec_ok _).2 (by simp [*])
      subst ev en
      simp only [Std.uncurry_apply_pair, lift, bind_tc_ok]
      refine spec_bind (held_spec C h.data h.stands i hi tt.1) fun o ⟨g1, g2, g3⟩ => spec_bind (N.at hi) fun n en =>
        spec_bind (add_is 1#usize _ (n := if Single (nodeAt P i.val).shape then 2 else 1) (by cases b3 <;> simp_all) (by split <;> norm_num))
        fun sides es => spec_bind (test_spec C q1 o _ n.count sides _ es s u g1 g2 (by rw [g3, en]; rfl) q2 q3 e1) fun ⟨z', s', u'⟩ ⟨p1, p2, p3⟩ =>
        (spec_ok _).2 ⟨_, rfl, p1, p2, by simpa using p3⟩
    · rw [if_neg fun c => ‹¬ _› (hw.2 c)] at e1
      obtain ⟨rfl, rfl⟩ := pure_some e1
      exact (spec_ok _).2 ⟨_, rfl, q1, q2, by simpa using q3⟩
  · rintro it it' ⟨z, s, u⟩ nx ⟨q1, -, q⟩
    simp only [check.side.Side.form_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q1, q⟩

theorem side_form_spec (h : Scene P d pts me test ρ) (hx : IsSide I P me test x Z) (g : Array U8 64#usize) (y : Grid)
    (e : formOf P pts me ρ test (bytes g.val) = some y) :
    check.side.Side.form C x P d g ⦃ r x' => IsData r (some (ρ, y)) ∧ IsSide I P me test x' Z ⦄ := by
  have := w64 C
  obtain ⟨⟨r₀, c'⟩, e0, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨r, e1, e2⟩ := filtered _ _ e0
  obtain ⟨h1, -⟩ : test < P.tests.val.length ∧ (testAt P test).rows.isSome := by simpa [withRows] using h.rows
  have A : Are (· = ·) P.tests.val P.tests.val.length (testAt P) := ⟨rfl, fun i hi => (List.getD_eq_getElem _ _ hi).symm⟩
  have src := (h.formed.tests (testAt P test) (by rw [testAt, List.getD_eq_getElem _ _ h1]; exact List.getElem_mem _)).1
  rw [h.ring] at src
  unfold check.side.Side.form
  refine spec_bind (A.at (hx.names.1 ▸ h1)) fun t et => spec_bind (coins_spec C _ ⟨by decide, by decide⟩ g) fun st hst => spec_bind K.sum fun t1 h1 =>
    spec_bind K.sum fun t2 h2 => ?_
  rw [hx.names.1] at et
  subst et
  have hb : Both I (Array.make 2#usize [t1, t2]) 0 0 := ⟨rfl, fun i hi => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by simp [Array.make] at hi; omega
    exacts [h1, h2]⟩
  refine spec_bind (form_loop_spec C h hx _ st _ hst hb e1) fun ⟨x1, sums⟩ ⟨q1, q2⟩ => ?_
  rw [e2] at q2
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (raised_spec C P.terms x1.me h.formed.terms (by rw [q1.names.2.1]; exact h.rank)) fun p hp => ?_
  rw [q1.names.2.1] at hp
  refine spec_bind (lend_array q2 (i := 1#usize) (by simp)) fun ⟨t3, back⟩ ⟨h3, hb⟩ => spec_bind (K.take _ _ h3) fun ⟨t4, t5⟩ ⟨h4, h5⟩ =>
    spec_bind (Sides.scale_spec C _ _ _ _ h4 hp) fun all h6 => ?_
  have q3 : Both I (back t5) (r₀.flatten.map (·.1)).sum 0 := by
    unfold Both
    rw [hb]
    exact q2.set _ h5 fun j hj ne => by simp [show j = 0 by simp at ne; omega]
  refine spec_bind (lend_array q3 (i := 0#usize) (by simp)) fun ⟨t6, _⟩ ⟨h7, _⟩ => spec_bind (K.take _ _ h7) fun ⟨t7, _⟩ ⟨h8, _⟩ =>
    spec_bind (K.add_to _ _ _ _ h6 h8) fun all' h9 => ?_
  replace h9 : I.ten all' (scaled ρ (r₀.flatten.map (·.2)).sum (pointAt P.terms ρ me ^ (P.terms.slots.val - 1)) + (r₀.flatten.map (·.1)).sum) := h9
  refine spec_bind (Sides.join_spec C _ _ _ _ q1.z h9 q1.room) fun ⟨t8, m⟩ ⟨k1, k2⟩ => spec_bind (Sides.split_spec C _ _ k1) fun out k3 =>
    spec_bind (held_source C h src) fun o ⟨g1, g2, g3⟩ =>
    spec_bind (Calls.Planes.add_scaled_spec _ _ _ k3 o _ g1 1#u64 1 (scalar_one ρ) g3 g2.ge) fun out' k4 =>
    spec_bind (hold_spec' C _ _ k4) fun r hr => (spec_ok _).2 ⟨hr, with_room q1 k2⟩

end Refine.LargeEngine.Sides
