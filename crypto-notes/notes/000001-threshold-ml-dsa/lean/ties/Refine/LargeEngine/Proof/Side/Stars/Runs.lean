import Refine.LargeEngine.Proof.Side.Stars.Find
/-! # Runs of the stars -/
noncomputable section
namespace Refine.LargeEngine.Sides.Fold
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
theorem hasSets (b : Bounded P ρ (layout P.steps.val ρ)) (h : IsSide I P me test x Z) {l : ℕ} {sent : Prop} (hs : Staged P Z l sent) :
    HasSets I P x.rows.sets.val Z (layout P.steps.val ρ).stars := ⟨h.sets, hs.sets.1, hs.sets.2, b.stars⟩
variable {n : ℕ} (hd : AreData d.val pts) (st : Stands P pts)
include hd st
theorem right_spec (h : HasSets I P x.rows.sets.val Z n) (e : Usize) (he : e.val < n) :
    check.side.Side.right C x P d e ⦃ r => AreValues ρ r (Z.star P pts e.val).2.2 ⦄ := by
  unfold check.side.Side.right
  refine spec_bind (star_spec C pts h e he) ?_
  rintro ⟨set, a, i, lane⟩ ⟨y, g, c, w, at', -, sp⟩
  have := sp.place
  have := sp.right
  simp only [at', bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (held_spec C hd st _ sp.wires.2.1 sp.wires.2.2) fun p ⟨h1, h2, h3⟩ =>
    spec_mono (point_spec C p _ lane h1 h2 (by omega)) fun r hr => ?_
  rwa [← Nat.add_zero e.val, sp.entry 0 sp.place]
theorem rights_spec (h : HasSets I P x.rows.sets.val Z n) (hn : x.layout.stars.val = n) :
    check.side.Side.rights C x P d ⦃ r => Are (AreValues ρ) r.val n fun e => (Z.star P pts e).2.2 ⦄ := by
  have := h.cap
  unfold check.side.Side.rights check.side.Side.rights_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec Element) => Are (AreValues ρ) s.val k fun e => (Z.star P pts e).2.2) _ _ _ _ (by simp) Are.nil ?_ ?_
  · rintro k it it' s hk nx p
    simp only [check.side.Side.rights_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (right_spec C (x := x) hd st h k (by omega)) fun a ha => spec_bind (p.push ha (by omega)) fun s' p' =>
      (spec_ok _).2 ⟨_, rfl, p'⟩
  · rintro it it' s nx p
    simp only [check.side.Side.rights_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ p⟩
theorem run_spec {β : Type} {f : U → Result β} {post : β → Prop} {e i lane : ℕ} {a : Usize} {y : Star} {w : Chk ρ}
    (sp : Spot P pts Z n e a.val i lane y w) (k : ∀ u, I.turns u (twice (gridAt pts y.x.val) a.val y.period.val) → f u ⦃ post ⦄) :
    (do let p ← check.rows.held C.baseHeldInst d y.x; let u ← C.run p a y.period; f u) ⦃ post ⦄ :=
  spec_bind (held_spec C hd st _ sp.wires.1.1 sp.wires.1.2) fun p ⟨h1, h2, h3⟩ =>
    spec_bind (Check.run_spec C p _ a y.period h1 sp.ring (h2.trans (coords_eq sp.ring)) sp.period (h3 ▸ sp.run)) k

omit hd st
theorem runs_spec (ne : ρ ≠ .Q) (u : U) (g : Grid) (i len p first : Usize) (right : Slice Element) {v : ℕ → ℕ → ℤ} (hu : I.turns u g)
    (hp : p.val = 128 ∨ p.val = 256) (hg : g.count = 2 * p.val) (hi : i.val + len.val ≤ p.val) (hr : Are (AreValues ρ) right.val n v)
    (hf : first.val < 2 ^ 63) : check.side.runs C u (i, len, p) right first ⦃ r => I.ten r (∑ k ∈ range len.val,
      if first.val + k < n then tensor ρ ((g.part (i.val + k) p.val).times ρ (elem ρ (v (first.val + k)))) else 0) ⦄ := by
  unfold check.side.runs check.side.runs_loop
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Check.NONE_spec C) fun o ho => index_loop _ (fun j (s : T) => I.ten s (∑ k ∈ range j,
    if first.val + k < n then tensor ρ ((g.part (i.val + k) p.val).times ρ (elem ρ (v (first.val + k)))) else 0)) _ _ _ _ (by simp)
      (by simpa using ho) ?_ ?_
  · rintro k it it' s hk nx q
    simp only [check.side.runs_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sum_range_succ]
    refine spec_bind (add_ok (by omega)) fun i1 h1 => ?_
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, hr.1, h1]
    split
    · refine spec_bind (add_ok (by omega)) fun i3 h3 => spec_bind (add_ok (by omega)) fun i4 h4 => spec_bind (hr.index (by omega)) fun a ha =>
        spec_bind (Check.add_run_spec C s _ u g i3 p a _ q hu ha ne hp hg (by omega)) fun s' q' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [h3, h4] at q'
    · exact (spec_ok _).2 ⟨_, rfl, by rwa [add_zero]⟩
  · rintro it it' s nx q
    simp only [check.side.runs_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q⟩

/-- The left factor of entry a of the stars times the right factor of entry b. -/
abbrev starTerm (P : Plan) (pts : List Vector) (Z : Sided ρ) (a b : ℕ) : Ten ρ :=
  (Z.star P pts a).1 • tensor ρ ((Z.star P pts a).2.1.times ρ (elem ρ (Z.star P pts b).2.2))

include hd st
theorem cross_run_spec (h : HasSets I P x.rows.sets.val Z n) (hm : I.room x.room) (e last a each : Usize) (right : Slice Element) (sums : Slice S)
    {b : ℕ} {f : ℕ → Ten ρ} (he : e.val < last.val) (hl : last.val ≤ n) (ha : a.val < 2 ^ 40) (hc : each.val < 2 ^ 40) (hb : b ≤ 8)
    (hr : Are (AreValues ρ) right.val n fun e => (Z.star P pts e).2.2) (hs : Are I.sum sums.val b f) :
    check.side.Side.cross_run C x (P, d) (e, last, a, each) right sums ⦃ len x' s => 0 < len.val ∧ e.val + len.val ≤ last.val ∧
      (∃ m, x' = { x with room := m } ∧ I.room m) ∧ Are I.sum s.val b fun o => f o + ∑ k ∈ range len.val,
        if o * each.val + a.val + k < n then starTerm P pts Z (e.val + k) (o * each.val + a.val + k) else 0 ⦄ := by
  unfold check.side.Side.cross_run check.side.Side.cross_run_loop
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (star_spec C pts h e (by omega)) ?_
  rintro ⟨set, a0, i, lane⟩ ⟨y, g, c, w, at', hw, sp⟩
  have := sp.place
  simp only [at', bind_tc_ok, Std.uncurry_apply_pair]
  refine run_spec C hd st sp fun u hu => spec_bind (sub_ok (by omega)) fun i1 h1 => spec_bind (sub_ok (by omega)) fun i2 h2 =>
    spec_bind (min_ok i1 i2) fun len hlen => ?_
  let F := fun o => f o + ∑ k ∈ range len.val,
    if o * each.val + a.val + k < n then starTerm P pts Z (e.val + k) (o * each.val + a.val + k) else 0
  refine spec_bind (Pₘ := fun r : R × Slice S => I.room r.1 ∧ Are I.sum r.2.val b F) (index_loop _
    (fun j (r : R × Slice S) => I.room r.1 ∧ Are I.sum r.2.val b fun o => if o < j then F o else f o) _ _ _ _ (by simp)
      ⟨hm, by simpa using hs⟩ ?_ ?_) ?_
  · rintro o it it' ⟨m, s⟩ ho nx ⟨p, q⟩
    have ho : o.val < b := by simpa [hs.1] using ho
    have : o.val * each.val ≤ 8 * 2 ^ 40 := Nat.mul_le_mul (by omega) (by omega)
    simp only [check.side.Side.cross_run_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (mul_ok (by omega)) fun i2 h2 => spec_bind (add_ok (by omega)) fun i3 h3 =>
      spec_bind (runs_spec C sp.ring u _ i len y.period i3 right hu sp.period rfl (by omega) hr (by omega)) fun t ht =>
      spec_bind (q.lend ho) ?_
    rintro ⟨s1, back⟩ ⟨h4, h5⟩
    refine spec_bind (Check.add_scaled_by_spec C s1 c t m _ _ _ h4 hw ht p) ?_
    rintro ⟨s2, m'⟩ ⟨h6, h7⟩
    refine spec_bind (Check.wipe_ten_spec C t) fun _ _ => (spec_ok _).2 ⟨_, rfl, h7, ?_⟩
    dsimp only
    rw [h5]
    refine q.set _ ?_ fun j _ ne => by simp only [show j < o.val ↔ j < o.val + 1 by omega]
    rw [if_pos (by omega)]
    rw [if_neg (lt_irrefl _), h3, h2, smul_sum] at h6
    convert h6 using 2
    refine sum_congr rfl fun k hk => ?_
    rw [starTerm, sp.entry k (by have := mem_range.1 hk; omega), smul_ite, smul_zero]
  · rintro it it' ⟨m, s⟩ nx ⟨p, q⟩
    simp only [check.side.Side.cross_run_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p, q.congr fun j hj => if_pos (by simpa [hs.1] using hj)⟩
  · rintro ⟨m, s⟩ ⟨p, q⟩
    exact spec_bind (Check.wipe_turns_spec C u) fun _ _ => (spec_ok _).2 ⟨by omega, by omega, ⟨m, rfl, p⟩, q⟩

end Refine.LargeEngine.Sides.Fold
