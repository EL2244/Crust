import Refine.LargeEngine.Proof.Side.End.Parts
/-! # Open, Blind and the verdict -/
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

theorem open_spec (h : IsSide I P me test x Z) (hy : 1 ≤ Z.y.length) : check.side.Side.open C x ⦃ r => IsData r (some (ρ, Z.opened)) ⦄ := by
  have := w64 C
  have := coords_le ρ
  have := degree_le ρ
  unfold check.side.Side.open
  simp only [K.ring, bind_tc_ok]
  refine spec_bind (Ring.planes_spec ρ) fun w hw => spec_bind (Ring.degree_spec ρ) fun n hn =>
    spec_bind (Calls.Planes.new_spec _ w n (by omega) (by omega)) fun o ho =>
    spec_bind (Pₘ := fun (o : Planes Self (UScalar ty)) => Holds ρ o Z.opened) ?_ fun o' h' => hold_spec' C o' _ h'
  have e : o.planes.val = coords ρ := ho.planes.trans hw
  unfold check.side.Side.open_loop
  refine index_loop _ (fun k (u : Planes Self (UScalar ty)) => Holds ρ u ⟨coords ρ, degreeOf ρ, fun c j =>
    if c < k then coef ρ (Z.y.getD 0 0 c) j else 0⟩) _ _ _ _ (by simp) (ho.congr_int hw.symm hn.symm fun _ _ _ _ => by simp) ?_ ?_
  · rintro i it it' u hi nx hu
    simp only [check.side.Side.open_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [e] at hi
    refine spec_bind (Calls.Planes.plane_mut_spec _ u _ hu i hi) fun ⟨s, back⟩ ⟨h1, h2⟩ =>
      spec_bind ((Are.of_forall h.y 0).at (i := 0#usize) hy) fun t ht => spec_bind (K.lane _ _ _ ht hi) fun a ha =>
      spec_bind (K.write s 0#usize a _ (by simpa using h1.room) (by simp) h1.reduced ha) fun s' h3 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    refine (h2 s' (coef ρ (Z.y.getD 0 0 i.val)) (h1.add h3 (fun j hj => ?_) fun j hj _ => ?_)).congr_int rfl rfl fun c _ j _ => ?_
    · simp [show j < degreeOf ρ from hj]
    · exact if_neg (by simp; exact hj)
    · rw [setPlane_val]
      split
      · simp [*]
      · exact if_congr (by omega) rfl rfl
  · rintro it it' u nx hu
    simp only [check.side.Side.open_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hu.congr_int rfl rfl fun c hc _ _ => if_pos (e ▸ hc)⟩

theorem shown_spec (v : alloc.vec.Vec Element) (p : Planes Self (UScalar ty)) (g : Grid) (n : Usize) {w : ℕ → Pt ρ} (hn : n.val ≤ 256)
    (hv : Are (IsElem ρ) v.val n.val w) (hp : Holds ρ p g) (hg : g.planes = n.val * coords ρ) (hc : g.count = degreeOf ρ) :
    check.side.Side.blind_loop0 C ⟨0#usize, n⟩ v p (alloc.vec.Vec.new T) ⦃ r =>
      Are I.ten r.val n.val fun s => scaled ρ (fun c => ofCoefs ρ (g.val (coords ρ * s + c))) (w s) ⦄ := by
  have := w64 C
  unfold check.side.Side.blind_loop0
  refine index_loop _ (fun k (u : alloc.vec.Vec T) => Are I.ten u.val k fun s => scaled ρ (fun c => ofCoefs ρ (g.val (coords ρ * s + c))) (w s))
    _ _ _ _ (by simp) Are.nil ?_ ?_
  · rintro i it it' u hi nx hu
    simp only [check.side.Side.blind_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (slot_spec C p g i hp hg hc hi) fun t ht => spec_bind (hv.at hi) fun a ha => spec_bind (Sides.scale_spec C _ _ _ _ ht ha)
      fun y hy => spec_bind (hu.push hy (by omega)) fun u' h => (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro it it' u nx hu
    simp only [check.side.Side.blind_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hu⟩
theorem parts_spec (v : Valid P.terms) (h : IsSide I P me test x Z) {l : ℕ} {sent : Prop} (z : Staged P Z l sent) (n : Usize)
    (hn : n.val = x.rows.reads.val.length + 2) (p : Planes Self (UScalar ty)) (g : Grid) (hp : Holds ρ p g) (hg : g.planes = coords ρ)
    (hc : g.count = degreeOf ρ) (shown : alloc.vec.Vec T) {f : ℕ → Ten ρ} (hs : Are I.ten shown.val P.terms.slots.val f) (a b : S)
    (ha : I.sum a 0) (hb : I.sum b 0) : let onY := fun r y => dual (∑ s ∈ range P.terms.slots.val, dual (readAt P Z.values r s) (f s)) y
    check.side.Side.blind_loop1 C ⟨0#usize, n⟩ x p shown a b ⦃ x' a' b' => IsSide I P me test x' Z ∧ I.sum b' 0 ∧
      I.sum a' ((Z.rows.terms.map fun t => onY t.1 ((Z.extra.getD 0 (0, 0, 0)).2.2 • t.2)).sum +
        onY .Unit ((Z.extra.getD 1 (0, 0, 0)).2.2 • tensor ρ g) + onY .Out (Z.s.getD 0 0)) ⦄ := by
  intro onY
  unfold check.side.Side.blind_loop1
  refine index_loop _ (fun k (u : check.side.Side Self L T S G U R (UScalar ty) × S × S) => (IsSide I P me test u.1 Z ∧ u.1.rows = x.rows) ∧
    I.sum u.2.2 0 ∧ I.sum u.2.1 (∑ i ∈ range k, let y := partAt Z x.rows.reads.val g i; onY y.1 (y.2.1 • y.2.2))) _ _ _ _ (by simp)
    ⟨⟨h, rfl⟩, hb, by simpa using ha⟩ ?_ ?_
  · rintro i it it' ⟨y, s, t⟩ hi nx ⟨⟨q1, q2⟩, q3, q4⟩
    simp only [check.side.Side.blind_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (add_part_spec C v q1 z i p g hp hg hc _ (deref_val shown ▸ hs) s t q4 q3) fun ⟨y', s', t'⟩ ⟨⟨p1, p2⟩, p3, p4⟩ =>
      (spec_ok _).2 ⟨_, rfl, ⟨p1, p2.trans q2⟩, p3, ?_⟩
    rw [show y.rows = x.rows from q2] at p4
    rwa [sum_range_succ]
  · rintro it it' ⟨y, s, t⟩ nx ⟨⟨q1, -⟩, q3, q4⟩
    simp only [check.side.Side.blind_loop1.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, q1, q3, ?_⟩
    rw [hn, sum_range_succ, sum_range_succ] at q4
    simp only [partAt, lt_irrefl, if_false, Nat.lt_succ_self, if_true, Nat.not_succ_lt_self, one_smul] at q4
    rw [← by_reads (fun r y => onY r ((Z.extra.getD 0 (0, 0, 0)).2.2 • y)) (fun _ => by rw [smul_zero]; exact dual_zero _)
      (fun _ _ _ => by rw [smul_add]; exact dual_add _ _ _) h.reads.1 _ h.reads.2.2, sum_getD _ _ Read.Out]
    refine (congrArg (fun e => I.sum s (e + _ + _)) (sum_congr rfl fun i hi => ?_)).mp q4
    rw [if_pos (mem_range.1 hi)]

theorem blind_spec (c : Scene P d pts me test ρ) (h : IsSide I P me test x Z) {l : ℕ} {sent : Prop} (hs : Staged P Z l sent) (a : base.Data)
    (v : Vector) (ha : IsData a v) (hv : Sized v ρ (P.terms.slots.val * coords ρ) (degreeOf ρ)) : check.side.Side.blind C x P d a ⦃ r x' =>
      IsData r (some (ρ, Z.blind P pts me test v.grid)) ∧ IsSide I P me test x' Z ⦄ := by
  have := w64 C
  obtain ⟨g, rfl, g1, g2⟩ := hv
  obtain ⟨w1, -, -, w2, w3⟩ := drawn_wires c
  have := c.formed.terms.slots
  have := c.formed.terms.apart
  have := degree_le ρ
  have := reads_small h.reads.1 h.reads.2.1
  have hw : (alloc.vec.Vec.len x.weights).val = P.terms.slots.val := by simpa using h.own.length_eq
  have hl : (alloc.vec.Vec.len x.linear).val = x.rows.reads.val.length := by simpa using h.linear.length_eq
  unfold check.side.Side.blind
  simp only [K.ring, bind_tc_ok, rule.off, Bool.false_eq_true, if_false]
  refine spec_bind (Ring.planes_spec ρ) fun w ew => spec_bind (Ring.degree_spec ρ) fun n en =>
    spec_bind (wires_spec C x (h.names.1 ▸ c.rows)) fun W ⟨eW, _⟩ => ?_
  rw [h.names.1] at eW
  subst eW
  refine spec_bind (Sides.seen_spec C a g ha) fun p hp => spec_bind (held_source C c w1) fun x0 ⟨a1, a2, a3⟩ =>
    spec_bind (shown_spec C x.weights p g _ (by omega) (hw ▸ Are.of_map h.own) hp (hw ▸ g1) g2) fun shown h1 =>
    spec_bind K.sum fun s h2 => spec_bind K.sum fun t h3 =>
    spec_bind (add_is _ 2#usize (n := x.rows.reads.val.length + 2) (by rw [hl]; rfl) (by omega)) fun k ek =>
    spec_bind (parts_spec C c.formed.terms h hs k ek x0 _ a1 a2 a3 shown (hw ▸ h1) s t h2 h3) fun ⟨y, s1, t1⟩ ⟨q1, q2, q3⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (held_source C c w2) fun b ⟨b1, b2, b3⟩ => spec_bind (whole_all C b _ n b1 b2 (by omega) en.le) fun β hβ =>
    spec_bind rule.BLIND_spec fun _ _ => spec_bind (K.take _ _ q3) fun ⟨u, _⟩ ⟨h4, _⟩ =>
    spec_bind (K.add_lanewise _ _ _ _ _ _ _ q2 h4 hβ q1.room) fun ⟨t2, m1⟩ ⟨h5, r1⟩ =>
    spec_bind (Sides.join_spec C _ _ _ _ q1.z hβ r1) fun ⟨j1, m2⟩ ⟨h6, r2⟩ => spec_bind (K.times _ _ _ _ h6 q1.claim) fun cl h7 => ?_
  refine spec_bind (held_source C c w3) fun e ⟨e1, e2, e3⟩ => spec_bind (div_is n w (ew ▸ coords_pos ρ)) fun low el =>
    spec_bind (whole_all C e _ low e1 e2 (by rw [e3, el, en, ew]) (by rw [el, en]; exact Nat.div_le_self _ _)) fun t4 h8 =>
    spec_bind ((Are.of_map q1.own).at (i := 0#usize) (by simp; omega)) fun o ho => spec_bind (Sides.scale_spec C _ _ _ _ h8 ho) fun mask h9 =>
    spec_bind (Sides.join_spec C _ _ _ _ q1.z h9 r2) fun ⟨j2, m3⟩ ⟨k1, r3⟩ => spec_bind (K.plus _ _ _ _ h7 k1) fun rest k2 =>
    spec_bind (Calls.Planes.new_spec _ 1#usize n (by simp) (by omega)) fun out k3 => ?_
  obtain ⟨s2, back, f1, f2, f3⟩ := lend_vec out.data
  simp only [f1, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (K.total _ _ h5) fun ⟨t7, _⟩ ⟨k4, _⟩ => spec_bind (Sides.minus_spec C _ _ _ _ k4 k2) fun t8 k5 =>
    spec_bind (write_plane C out _ s2 0#usize t8 _ k3 rfl f2 (by simp [en]) k5) fun s3 k6 => spec_bind (wiped K.wipes.2.1 β) fun _ _ =>
    spec_bind (hold_spec' C _ _ ((k6 _ (f3 s3)).congr_int (g' := Z.blind P pts me test g) rfl (by simp [Sided.blind, laidOut, en])
      fun _ _ j hj => ?_)) fun r hr => (spec_ok _).2 ⟨hr, with_room q1 r3⟩
  have lt : j < degreeOf ρ := en ▸ hj
  simp only [Sided.blind, laidOut, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, List.getD_cons_zero, zero_add, pairing_total, zero_val]
  exact if_pos (by simpa using lt)

theorem passes_spec (h : IsSide I P me test x Z) (a b : base.Data) (v w : Vector) (ha : IsData a v)
    (hv : Sized v ρ (coords ρ) (degreeOf ρ / coords ρ)) (hb : IsData b w) (hw : Sized w ρ 1 (degreeOf ρ)) :
    check.side.Side.passes C x a b ⦃ r => (r = true ↔ Passes ρ v.grid w.grid) ⦄ := by
  obtain ⟨g, rfl, g1, g2⟩ := hv
  obtain ⟨k, rfl, k1, k2⟩ := hw
  unfold check.side.Side.passes
  refine spec_bind (K.view a) fun o ho => spec_bind (K.view b) fun o' ho' => ?_
  rcases o with _ | p
  · exact absurd ha (ho g)
  rcases o' with _ | p'
  · exact absurd hb (ho' k)
  obtain ⟨_, ⟨⟩, hp⟩ := (ho.2 _).1 ha
  obtain ⟨_, ⟨⟩, hp'⟩ := (ho'.2 _).1 hb
  have q : Plane ρ k.count p'.data.deref.val (k.val 0) := by
    have := hp'.plane 0 (by omega)
    rwa [zero_mul, List.drop_zero, List.take_of_length_le (by rw [hp'.length, k1, one_mul]), ← deref_val] at this
  exact spec_bind (whole_all C p g _ hp g1 hp.count.symm (by rw [hp.count, g2]; exact Nat.div_le_self _ _)) fun t ht =>
    spec_bind K.room fun m hm => spec_bind (Sides.join_spec C _ _ _ _ h.z ht hm) fun ⟨y, _⟩ ⟨hy, _⟩ =>
    spec_bind (read_plane C _ q k2.ge) fun z hz => spec_bind (K.plus _ _ _ _ hy hz) fun s hs => Sides.vanishes_spec C _ _ hs

end Refine.LargeEngine.Sides
