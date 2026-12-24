import Refine.LargeEngine.Proof.Side.Stars.Runs
/-! # The stars join the whole entries -/
noncomputable section
namespace Refine.LargeEngine.Sides.Fold
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof

section
variable {M : Type} [AddCommMonoid M] {first each b m r : ℕ} {old : ℕ → M} {f : ℕ → ℕ → M}
theorem overBlocks_succ (hm : m < b) (hr : r < each) {r' : ℕ} (hr' : r' < each) : overBlocks (m * each + r + 1) each b r' f =
    overBlocks (m * each + r) each b r' f + if r' = r then f m (m * each + r) else 0 := by
  have e := sum_ite_eq' (range b) m fun _ => if r' = r then f m (m * each + r) else 0
  rw [if_pos (mem_range.2 hm)] at e
  rw [overBlocks, overBlocks, ← e, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases Nat.lt_trichotomy k m with c | rfl | c
  · have := succ_mul_le (n := each) c
    rw [if_pos (by omega), if_pos (by omega), if_neg c.ne, add_zero]
  · rw [if_pos rfl]
    split_ifs <;> first | omega | simp [*]
  · have := succ_mul_le (n := each) c
    rw [if_neg (by omega), if_neg (by omega), if_neg c.ne', add_zero]
/-- The old entries, and then the sums over the first e new ones. -/
def grown (first each b : ℕ) (old : ℕ → M) (f : ℕ → ℕ → M) (e i : ℕ) : M := if i < first then old i else overBlocks e each b (i - first) f
theorem _root_.Refine.LargeEngine.Sides.Are.grow
    {α : Type} {p : α → M → Prop} {l : List α} (h : Are p l (first + each) (grown first each b old f (m * each + r))) (hm : m < b)
    (hr : r < each) {x : α} (hx : p x (grown first each b old f (m * each + r) (first + r) + f m (m * each + r))) :
    Are p (l.set (first + r) x) (first + each) (grown first each b old f (m * each + r + 1)) := by
  refine h.set _ ?_ fun j hj ne => ?_
  · rw [grown, if_neg (by omega), Nat.add_sub_cancel_left] at hx ⊢
    rwa [overBlocks_succ hm hr hr, if_pos rfl]
  · unfold grown
    split
    · rfl
    · rw [overBlocks_succ hm hr (by omega), if_neg (by omega), add_zero]
theorem _root_.Refine.LargeEngine.Sides.Are.forall_grown {α : Type} {p : α → M → Prop} {l : List α} {o : List M} {e : ℕ}
    (h : Are p l (o.length + each) (grown o.length each b (o.getD · 0) f e)) :
    List.Forall₂ p l (o ++ (List.range each).map fun r => overBlocks e each b r f) :=
  h.forall_of (by simp) fun i hi => by
    unfold grown
    split
    · rw [List.getElem_append_left ‹_›]; exact List.getD_eq_getElem ..
    · rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_range]
theorem _root_.Refine.LargeEngine.Sides.Are.resize {α : Type} {p : α → M → Prop} {l : List α} (h : Are p l first old) {z : α} (hz : p z 0) :
    Are p (l.resize (first + each) z) (first + each) (grown first each b old f 0) := by
  rw [List.resize, if_pos (by omega), List.take_of_length_le (by rw [h.1]; omega), h.1, Nat.add_sub_cancel_left]
  exact (h.congr fun i hi => (if_pos hi).symm).append (.replicate fun i _ => by simpa [grown, overBlocks] using hz)
end
variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) {ρ : Ring}
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
include K
variable {P : Plan} {d : Slice base.Data} {pts : List Vector} {me test : ℕ} {x : check.side.Side Self L T S G U R (UScalar ty)} {Z : Sided ρ}

/-- The state x' is x with new whole entries. -/
def Grew (I : Sight ρ L T S G U R) (x x' : check.side.Side Self L T S G U R (UScalar ty)) (n : ℕ) (f g : ℕ → Ten ρ) : Prop :=
  ∃ s y m, x' = { x with s := s, y := y, room := m } ∧ Are I.ten s.val n f ∧ Are I.ten y.val n g ∧ I.room m
/-- What entry i of the stars adds to S and to Y in block m. -/
abbrev starLeft (P : Plan) (pts : List Vector) (Z : Sided ρ) (v : ℕ → Chk ρ) (m i : ℕ) : Ten ρ :=
  ((Z.star P pts i).1 * v m) • tensor ρ (Z.star P pts i).2.1
abbrev starRight (P : Plan) (pts : List Vector) (Z : Sided ρ) (v : ℕ → Chk ρ) (m i : ℕ) : Ten ρ := fun c => v m * (Z.star P pts i).2.2 c

variable {n b : ℕ} (hd : AreData d.val pts) (st : Stands P pts) (h : HasSets I P x.rows.sets.val Z n)
include hd st h
theorem spread_run_spec {x1 : check.side.Side Self L T S G U R (UScalar ty)} (e first each : Usize) (w : Slice L) (s : S) {v : ℕ → Chk ρ}
    {f g : ℕ → Ten ρ} (he : e.val < n) (hf : first.val < 2 ^ 50) (hn : n ≤ b * each.val) (hc : each.val ≤ n) (hw : Are I.one w.val b v)
    (hs : I.sum s 0) (hx : Grew I x x1 (first.val + each.val) (grown first.val each.val b f (starLeft P pts Z v) e.val)
      (grown first.val each.val b g (starRight P pts Z v) e.val)) :
    check.side.Side.spread_run C x1 (P, d) (e, first, each) w s ⦃ len x' s' => 0 < len.val ∧ e.val + len.val ≤ n ∧ I.sum s' 0 ∧
      Grew I x x' (first.val + each.val) (grown first.val each.val b f (starLeft P pts Z v) (e.val + len.val))
        (grown first.val each.val b g (starRight P pts Z v) (e.val + len.val)) ⦄ := by
  obtain ⟨s0, y0, m0, rfl, hs0, hy0, hm0⟩ := hx
  have cap := h.cap
  have pos : 0 < each.val := Nat.pos_of_mul_pos_left (he.trans_le hn).pos
  have dm := Nat.div_add_mod e.val each.val
  have ml := Nat.mod_lt e.val pos
  unfold check.side.Side.spread_run check.side.Side.spread_run_loop
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (star_spec C pts h e he) ?_
  rintro ⟨set, a0, i, lane⟩ ⟨y, _, c, u, at', hu, sp⟩
  have := sp.place
  have := sp.room
  have := sp.right
  have := sp.period
  refine spec_bind (Usize.div_spec _ pos.ne') fun m hm => ?_
  have lt : m.val < b := hm ▸ Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ he.trans_le hn)
  rw [← hm, Nat.mul_comm] at dm
  have low : m.val ≤ e.val := hm ▸ Nat.div_le_self ..
  obtain ⟨t3, at3, h3⟩ := spec_imp_exists (hw.index lt)
  simp only [at', at3, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (Check.times_spec C _ _ _ _ hu h3) fun wt hwt => spec_bind (sub_ok (by omega)) fun i1 h1 =>
    spec_bind (add_ok (by simp; omega)) fun i2 h2 => ?_
  have h2 : i2.val = m.val + 1 := h2
  refine spec_bind (mul_ok (by rw [h2, Nat.add_mul]; omega)) fun i3 h4 => ?_
  rw [h2, Nat.add_mul, Nat.one_mul] at h4
  refine spec_bind (sub_ok (by omega)) fun i4 h5 => spec_bind (min_ok _ _) fun len hlen => run_spec C hd st sp fun run hrun =>
    spec_bind (held_spec C hd st _ sp.wires.2.1 sp.wires.2.2) fun p ⟨p1, p2, p3⟩ => ?_
  have big := p1.caps
  let Q := fun j (r : alloc.vec.Vec T × alloc.vec.Vec T × R × S) =>
    Are I.ten r.1.val (first.val + each.val) (grown first.val each.val b f (starLeft P pts Z v) (e.val + j)) ∧
    Are I.ten r.2.1.val (first.val + each.val) (grown first.val each.val b g (starRight P pts Z v) (e.val + j)) ∧ I.room r.2.2.1 ∧ I.sum r.2.2.2 0
  refine spec_bind (Pₘ := Q len.val) (index_loop _ Q _ _ _ _ (by simp) ⟨hs0, hy0, hm0, hs⟩ ?_ ?_) ?_
  · rintro k it it' ⟨v0, v1, t, s⟩ hk nx ⟨q1, q2, q3, q4⟩
    simp only [check.side.Side.spread_run_loop.body, nx, at3, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (add_ok (by omega)) fun j2 e2 => spec_bind (add_ok (by omega)) fun j3 e3 => spec_bind (mul_ok (by omega)) fun j4 e4 =>
      spec_bind (sub_ok (by omega)) fun a ea => spec_bind (add_ok (by omega)) fun j5 e5 =>
      spec_bind (Check.run_at_spec C run _ j5 y.period hrun sp.ring sp.period rfl (by omega)) fun t1 e6 =>
      spec_bind (Check.add_scaled_by_spec C s wt t1 t _ _ _ q4 hwt e6 q3) ?_
    rintro ⟨s1, t2⟩ ⟨e7, e8⟩
    refine spec_bind (q1.lend_at (by omega)) ?_
    rintro ⟨t3', back⟩ ⟨e9, hback⟩
    refine spec_bind (Check.take_spec C s1 _ e7) ?_
    rintro ⟨t4, s2⟩ ⟨e10, e11⟩
    refine spec_bind (Check.add_to_spec C _ _ _ _ e9 e10) fun t5 e12 => spec_bind (q2.lend_at (by omega)) ?_
    rintro ⟨t6, back1⟩ ⟨e13, hback1⟩
    refine spec_bind (add_ok (by omega)) fun j6 e14 => spec_bind (point_spec C p _ j6 p1 p2 (by omega)) fun o e15 =>
      spec_bind (Check.add_outer_spec C _ _ _ _ _ _ e13 h3 e15) fun t8 e16 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have entry := sp.entry k.val (by omega)
    obtain ⟨r, hr, ea, ek⟩ : ∃ r < each.val, a.val = first.val + r ∧ e.val + k.val = m.val * each.val + r :=
      ⟨e.val + k.val - m.val * each.val, by omega, by omega, by omega⟩
    simp only [Q, hback, hback1, ← Nat.add_assoc]
    rw [ek] at q1 q2 e12 e16 entry ⊢
    rw [ea] at e12 e16 ⊢
    refine ⟨q1.grow lt hr ?_, q2.grow lt hr ?_, e8, e11⟩
    · rwa [starLeft, entry, ← e5, ← zero_add (_ • _)]
    · unfold starRight
      rw [entry, ← e14]
      exact e16
  · rintro it it' ⟨v0, v1, t, s⟩ nx q
    simp only [check.side.Side.spread_run_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
  · rintro ⟨v0, v1, t, s⟩ ⟨q1, q2, q3, q4⟩
    exact spec_bind (Check.wipe_turns_spec C run) fun _ _ => (spec_ok _).2 ⟨by omega, by omega, q4, v0, v1, t, rfl, q1, q2, q3⟩

theorem spread_stars_spec (w : Slice L) {v : ℕ → Chk ρ} {first : ℕ} {f g : ℕ → Ten ρ} (hn : x.layout.stars.val = n) (hf : first < 2 ^ 50)
    (hb : 0 < b) (hw : Are I.one w.val b v) (hs : Are I.ten x.s.val first f) (hy : Are I.ten x.y.val first g) (hm : I.room x.room) :
    check.side.Side.spread_stars C x P d w ⦃ x' => Grew I x x' (first + upTo n b) (grown first (upTo n b) b f (starLeft P pts Z v) n)
      (grown first (upTo n b) b g (starRight P pts Z v) n) ⦄ := by
  have cap := h.cap
  have le := upTo_le n hb
  have e0 : x.s.len.val = first := by simpa using hs.1
  unfold check.side.Side.spread_stars check.side.Side.spread_stars_loop
  refine spec_bind (Check.sum_spec C) fun s hz => spec_bind (up_ok _ _ (by simpa [hw.1])) fun each he => ?_
  simp only [Slice.len_val, Slice.length, hw.1, hn] at he
  refine spec_bind (add_ok (by omega)) fun i1 h1 => spec_bind (Check.NONE_spec C) fun t ht =>
    spec_bind (alloc.vec.Vec.resize_spec _ _ _ _ (K.copies.2 _)) fun s1 e1 => spec_bind (add_ok (by omega)) fun i2 h2 =>
    spec_bind (Check.NONE_spec C) fun t1 ht1 => spec_bind (alloc.vec.Vec.resize_spec _ _ _ _ (K.copies.2 _)) fun y1 e2 => ?_
  rw [← he, ← e0]
  refine loop.spec_decr_nat (fun r => n - r.2.2.val) (fun r => r.2.2.val ≤ n ∧ I.sum r.2.1 0 ∧ Grew I x r.1 (x.s.len.val + each.val)
    (grown x.s.len.val each.val b f (starLeft P pts Z v) r.2.2.val) (grown x.s.len.val each.val b g (starRight P pts Z v) r.2.2.val)) _ _ _ ?_
    ⟨by simp, hz, s1, y1, _, rfl, by rw [e1, h1, e0]; exact hs.resize ht, by rw [e2, h2, e0]; exact hy.resize ht1, hm⟩
  rintro ⟨x1, s, e⟩ ⟨p1, p2, p3⟩
  dsimp only at p1 p2 p3
  simp only [check.side.Side.spread_stars_loop.body, UScalar.lt_equiv, hn]
  split
  · refine spec_bind (spread_run_spec C hd st h e _ each w s ‹_› (by omega) (he ▸ le_upTo n hb) (by omega) hw p2 p3) ?_
    rintro ⟨len, x2, s2⟩ ⟨q1, q2, q3, q4⟩
    exact spec_bind (add_ok (by omega)) fun e' he' => (spec_ok _).2 ⟨⟨by dsimp only; omega, q3, by rwa [← he'] at q4⟩, by dsimp only; omega⟩
  · exact (spec_ok _).2 (by rwa [show e.val = n by omega] at p3)

end Refine.LargeEngine.Sides.Fold
