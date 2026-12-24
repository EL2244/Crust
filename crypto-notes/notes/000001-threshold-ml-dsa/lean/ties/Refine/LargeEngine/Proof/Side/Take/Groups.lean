import Refine.LargeEngine.Proof.Side.Take.Spread
/-! # The groups are weighed, and then join the whole entries -/
noncomputable section
namespace Refine.LargeEngine.Sides.Fold
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof

section
variable {α β γ : Type} {p : α → β → Prop} {l : List α}
theorem _root_.Refine.LargeEngine.Sides.Are.of_parts
    {m : List γ} {g : γ → β} (h : List.Forall₂ p l (m.map g)) (z : γ) : Are p l m.length fun i => g (m.getD i z) := by
  have := Are.of_forall h (g z)
  rw [List.length_map] at this
  exact this.congr fun i _ => List.getD_map ..
theorem map_getD (l : List α) (z : α) : (List.range l.length).map (l.getD · z) = l :=
  List.ext_getElem (by simp) fun i _ h => by simp [List.getElem?_eq_getElem h]
theorem flatMap_range (a n : ℕ) (f : ℕ → ℕ → α) :
    ((List.range a).flatMap fun r => (List.range n).map (f r)) = (List.range (a * n)).map fun k => f (k / n) (k % n) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append, List.map_map]
    congr 1
    rw [List.flatMap_singleton]
    refine List.map_congr_left fun t ht => ?_
    have ht := List.mem_range.1 ht
    rw [Function.comp, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, Nat.add_zero]
/-- The old entries, and then n new ones for each r. -/
def joined (first n : ℕ) (old : ℕ → β) (f : ℕ → ℕ → β) (i : ℕ) : β := if i < first then old i else f ((i - first) / n) ((i - first) % n)
theorem joined_at {first n r t : ℕ} {old : ℕ → β} {f : ℕ → ℕ → β} (ht : t < n) : joined first n old f (first + r * n + t) = f r t := by
  rw [joined, if_neg (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod,
    Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, Nat.add_zero]
theorem _root_.Refine.LargeEngine.Sides.Are.forall_joined
    {o : List β} {z : β} {a n : ℕ} {f : ℕ → ℕ → β} (h : Are p l (o.length + a * n) (joined o.length n (o.getD · z) f)) :
    List.Forall₂ p l (o ++ (List.range a).flatMap fun r => (List.range n).map (f r)) := by
  rw [flatMap_range]
  exact h.forall_of (by simp) fun i hi => by
    unfold joined
    split
    · rw [List.getElem_append_left ‹_›]; exact List.getD_eq_getElem ..
    · rw [List.getElem_append_right (by omega), List.getElem_map, List.getElem_range]
end
variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) {ρ : Ring}
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
include K
variable {P : Plan} {d : Slice base.Data} {pts : List Vector} {me test : ℕ} {x : check.side.Side Self L T S G U R (UScalar ty)} {Z : Sided ρ}

theorem weigh_spec (B : Bounded P ρ (layout P.steps.val ρ)) (h : IsSide I P me test x Z) (l : Usize) (a : Slice L) {w : List (Chk ρ)}
    (hw : List.Forall₂ I.one a.val w) (hb : 0 < w.length) (hn : Z.rows.groups.length = groupsIn ρ P.steps.val) :
    check.side.Side.weigh C x l a ⦃ x' => IsSide I P me test x' (Z.weigh P l.val w) ⦄ := by
  have hw := Are.of_forall hw 0
  have hv := Are.of_parts h.weights (.zero 0 0, .zero 0 0, 0)
  obtain ⟨-, -, e1, e2, -⟩ := id h.names.2.2
  have := B.each
  unfold check.side.Side.weigh check.side.Side.weigh_loop
  refine spec_bind (Pₘ := fun r : Usize => 1 ≤ r.val ∧ r.val ≤ 8 ∧ r.val * x.layout.each.val = farIn (layout P.steps.val ρ)) ?_
    fun inner ⟨h1, h2, h3⟩ => spec_bind (Pₘ := fun r : Usize => x.layout.each.val ≤ r.val ∧ r.val = runIn (layout P.steps.val ρ) l.val) ?_
      fun run ⟨h4, h5⟩ => ?_
  · simp only [UScalar.eq_equiv, e1, e2, farIn, show (2#usize).val = 2 from rfl]
    split
    · have one : 1 < (layout P.steps.val ρ).blocks.length := by have := B.stay; omega
      have := B.blocks 1 one
      exact spec_mono (block_at h.names.2.2 _ one) fun r hr => by rw [hr]; exact ⟨this.1.trans' (by omega), this.2, rfl⟩
    · simp
  · have : inner.val * x.layout.each.val ≤ 8 * 2 ^ 35 := Nat.mul_le_mul h2 (by omega)
    simp only [UScalar.eq_equiv, runIn, show (0#usize).val = 0 from rfl]
    split
    · exact spec_mono (mul_ok (by omega)) fun r hr => ⟨hr ▸ Nat.le_mul_of_pos_left _ h1, hr.trans h3⟩
    · exact (spec_ok _).2 ⟨le_rfl, e2⟩
  let F := fun i => (Z.group i).2.2 * w.getD (i / run.val % w.length) 0
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec L => Are I.one r.val Z.rows.groups.length F) (index_loop _ (fun j (r : alloc.vec.Vec L) =>
    Are I.one r.val Z.rows.groups.length fun i => if i < j then F i else (Z.group i).2.2) _ _ _ _ (by simp) (by simpa [Sided.group] using hv) ?_ ?_) fun v p => ?_
  · rintro i it it' v hi nx p
    have hi : i.val < Z.rows.groups.length := by simpa [hv.1] using hi
    have := B.groups.2 (by omega)
    simp only [check.side.Side.weigh_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (p.at hi) fun t ht => spec_bind (Usize.div_spec _ (by omega)) fun i1 e3 =>
      spec_bind (Usize.rem_spec _ (by rw [Slice.len_val, Slice.length, hw.1]; omega)) fun i3 e4 => ?_
    simp only [Slice.len_val, Slice.length, hw.1, e3] at e4
    refine spec_bind (hw.index (e4 ▸ Nat.mod_lt _ hb)) fun t1 e5 => spec_bind (Check.times_spec C _ _ _ _ ht e5) fun t2 e6 =>
      spec_bind (p.lend_at hi) ?_
    rintro ⟨_, back⟩ ⟨-, hback⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hback]
    refine p.set _ ?_ fun j _ ne => by simp only [show j < i.val ↔ j < i.val + 1 by omega]
    rw [if_neg (lt_irrefl _), e4] at e6
    rwa [if_pos (by omega)]
  · rintro it it' v nx p
    simp only [check.side.Side.weigh_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p.congr fun i hi => if_pos (by simpa [hv.1] using hi)⟩
  refine (spec_ok _).2 { h with left := ?_, right := ?_, weights := p.forall_of (by simp [Sided.weigh]) fun i hi => ?_ }
  · convert h.left using 1
    exact List.ext_getElem (by simp [Sided.weigh]) fun i _ _ => by simp [Sided.weigh]
  · convert h.right using 1
    exact List.ext_getElem (by simp [Sided.weigh]) fun i _ _ => by simp [Sided.weigh]
  · have hi : i < Z.rows.groups.length := by simpa [Sided.weigh] using hi
    simp only [F, Sided.weigh, Sided.group, List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_mapIdx, h5]

theorem pairs_spec (a b : Slice L) {u w : List (Chk ρ)} (ha : List.Forall₂ I.one a.val u) (hb : List.Forall₂ I.one b.val w) (lu : u.length ≤ 8)
    (lw : w.length ≤ 8) : check.side.pairs C a b ⦃ r => List.Forall₂ I.one r.val (u.flatMap fun y => w.map (y * ·)) ⦄ := by
  have ha := Are.of_forall ha 0
  have hb := Are.of_forall hb 0
  have cap : u.length * w.length ≤ 8 * 8 := Nat.mul_le_mul lu lw
  have big : a.len.val * b.len.val < 2 ^ 64 := by simp only [Slice.len_val, Slice.length, ha.1, hb.1]; omega
  unfold check.side.pairs check.side.pairs_loop
  refine spec_bind (mul_ok big) fun _ _ => spec_bind (mul_ok big) fun n hn => ?_
  simp only [Slice.len_val, Slice.length, ha.1, hb.1] at hn
  refine index_loop _ (fun j (r : alloc.vec.Vec L) => Are I.one r.val j fun k => u.getD (k / w.length) 0 * w.getD (k % w.length) 0) _ _ _ _
    (by simp) Are.nil ?_ ?_
  · rintro k it it' v hk nx p
    have pos : 0 < w.length := Nat.pos_of_mul_pos_left (hn ▸ hk.pos)
    simp only [check.side.pairs_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Usize.div_spec _ (by rw [Slice.len_val, Slice.length, hb.1]; omega)) fun i1 e1 => ?_
    simp only [Slice.len_val, Slice.length, hb.1] at e1
    refine spec_bind (ha.index (e1 ▸ Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm, ← hn]))) fun t e2 =>
      spec_bind (Usize.rem_spec _ (by rw [Slice.len_val, Slice.length, hb.1]; omega)) fun i3 e3 => ?_
    simp only [Slice.len_val, Slice.length, hb.1] at e3
    refine spec_bind (hb.index (e3 ▸ Nat.mod_lt _ pos)) fun t1 e4 => spec_bind (Check.times_spec C _ _ _ _ e2 e4) fun t2 e5 =>
      spec_bind (p.push (by rwa [e1, e3] at e5) (by omega)) fun v' p' => (spec_ok _).2 ⟨_, rfl, p'⟩
  · rintro it it' v nx p
    simp only [check.side.pairs_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := p.forall
    rw [hn, ← flatMap_range _ _ fun i j => u.getD i 0 * w.getD j 0] at this
    convert this using 1
    conv_lhs => rw [← map_getD u 0, ← map_getD w 0, List.flatMap_map]
    simp only [List.map_map, Function.comp_def]

/-- The entries of S and Y for lane t of folded group r. -/
abbrev laneLeft (Z : Sided ρ) (each b r t : ℕ) : Ten ρ := fun c =>
  overBlocks Z.rows.groups.length each b r (fun _ i => (Z.group i).2.2 * (Z.group i).1.val c t) * ex ρ ^ t
abbrev laneRight (Z : Sided ρ) (v : ℕ → Chk ρ) (each b r t : ℕ) : Ten ρ := fun c =>
  overBlocks Z.rows.groups.length each b r fun m i => v m * (Z.group i).2.1.val c t

variable (h : IsSide I P me test x Z) (a : Slice L) {b : ℕ} {v : ℕ → Chk ρ} (hw : Are I.one a.val b v) (hb : b ≤ 64)
  (he : x.layout.each.val < 2 ^ 35) (hd : x.layout.width.val ≤ degreeOf ρ)
  (hg : ∀ y ∈ Z.rows.groups, y.1.count = x.layout.width.val ∧ y.2.1.count = y.1.count)
include h hw hb he hd hg
theorem spread_lane_spec {x1 : check.side.Side Self L T S G U R (UScalar ty)} (r t : Usize) {n : ℕ} {f g : ℕ → Ten ρ} (hx : Grew I x x1 n f g)
    (hr : r.val < 2 ^ 35) (ht : t.val < x.layout.width.val) (hn : n < 2 ^ 63) (hf : f n = laneLeft Z x.layout.each.val b r.val t.val)
    (hf' : g n = laneRight Z v x.layout.each.val b r.val t.val) : check.side.Side.spread_lane C x1 a r t ⦃ x' => Grew I x x' (n + 1) f g ⦄ := by
  obtain ⟨s0, y0, m0, rfl, hs0, hy0, hm0⟩ := hx
  have left := Are.of_parts h.left (.zero 0 0, .zero 0 0, 0)
  have right := Are.of_parts h.right (.zero 0 0, .zero 0 0, 0)
  have weights := Are.of_parts h.weights (.zero 0 0, .zero 0 0, 0)
  let Q := fun j (s y : T) => I.ten s (fun c => overBlocks Z.rows.groups.length x.layout.each.val j r.val
    fun _ i => (Z.group i).2.2 * (Z.group i).1.val c t.val) ∧ I.ten y fun c =>
      overBlocks Z.rows.groups.length x.layout.each.val j r.val fun m i => v m * (Z.group i).2.1.val c t.val
  unfold check.side.Side.spread_lane check.side.Side.spread_lane_loop
  refine spec_bind (Check.NONE_spec C) fun s hs => spec_bind (Check.NONE_spec C) fun y hy => spec_bind (Pₘ := fun o : _ × T × T =>
    o.1 = { x with s := s0, y := y0, room := m0 } ∧ Q b o.2.1 o.2.2) (index_loop _ (fun j (o : T × T) => Q j o.1 o.2) _ _ _ _ (by simp)
      ⟨hs, hy⟩ ?_ ?_) ?_
  · rintro m it it' ⟨s, y⟩ hm nx ⟨p, q⟩
    have hm : m.val < b := by simpa [hw.1] using hm
    have : m.val * x.layout.each.val ≤ 64 * 2 ^ 35 := Nat.mul_le_mul (by omega) (by omega)
    simp only [check.side.Side.spread_lane_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Q, overBlocks, sum_range_succ] at p q ⊢
    refine spec_bind (mul_ok (by omega)) fun i e1 => spec_bind (add_ok (by omega)) fun k e2 => ?_
    rw [e1] at e2
    simp only [UScalar.lt_equiv, vec_len_val, left.1, ← e2]
    split
    · rename_i lt
      have := hg _ (List.getElem_mem lt)
      rw [← List.getD_eq_getElem _ (.zero 0 0, .zero 0 0, 0) lt] at this
      exact spec_bind (weights.at lt) fun t1 e3 => spec_bind (left.at lt) fun t2 e4 => spec_bind (Check.point_spec C _ _ t e4 (by omega))
        fun o e5 => spec_bind (Check.add_outer_spec C _ _ _ _ _ _ p e3 e5) fun s1 e6 => spec_bind (hw.index hm) fun t3 e7 =>
        spec_bind (right.at lt) fun t4 e8 => spec_bind (Check.point_spec C _ _ t e8 (by omega)) fun o1 e9 =>
        spec_bind (Check.add_outer_spec C _ _ _ _ _ _ q e7 e9) fun y1 e10 => (spec_ok _).2 ⟨_, rfl, e6, e10⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simpa using p, by simpa using q⟩
  · rintro it it' ⟨s, y⟩ nx p
    simp only [check.side.Side.spread_lane_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [hw.1] using p⟩
  · rintro ⟨_, s, y⟩ ⟨rfl, p, q⟩
    exact spec_bind (Check.shift_spec C _ _ t p (by omega)) fun t1 e1 => spec_bind (hs0.push (hf ▸ e1) hn) fun s' e2 =>
      spec_bind (hy0.push (hf' ▸ q) hn) fun y' e3 => (spec_ok _).2 ⟨s', y', m0, rfl, e2, e3, hm0⟩

theorem spread_groups_spec {first : ℕ} {f g : ℕ → Ten ρ} (hf : first < 2 ^ 50) (hs : Are I.ten x.s.val first f) (hy : Are I.ten x.y.val first g) :
    check.side.Side.spread_groups C x a ⦃ x' => Grew I { x with rows.left := .new _, rows.right := .new _, rows.weights := .new _ } x'
      (first + x.layout.each.val * x.layout.width.val) (joined first x.layout.width.val f (laneLeft Z x.layout.each.val b))
      (joined first x.layout.width.val g (laneRight Z v x.layout.each.val b)) ⦄ := by
  have deg := degree_le ρ
  let Q := fun n x' => Grew I x x' n (joined first x.layout.width.val f (laneLeft Z x.layout.each.val b))
    (joined first x.layout.width.val g (laneRight Z v x.layout.each.val b))
  unfold check.side.Side.spread_groups check.side.Side.spread_groups_loop0
  refine spec_bind (Pₘ := Q (first + x.layout.each.val * x.layout.width.val)) (index_loop _ (fun j => Q (first + j * x.layout.width.val)) _ _ _ _
    (by simp) ⟨x.s, x.y, x.room, rfl, ?_, ?_, h.room⟩ ?_ ?_) ?_
  · simpa using hs.congr (g := joined _ _ _ _) fun i hi => (if_pos hi).symm
  · simpa using hy.congr (g := joined _ _ _ _) fun i hi => (if_pos hi).symm
  · rintro r it it' x1 hr nx p
    have : r.val * x.layout.width.val ≤ 2 ^ 35 * 256 := Nat.mul_le_mul (by omega) (by omega)
    obtain ⟨s, y, m, rfl, -⟩ := id p
    simp only [check.side.Side.spread_groups_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    unfold check.side.Side.spread_groups_loop0_loop0
    refine spec_bind (Pₘ := Q (first + (r.val + 1) * x.layout.width.val)) (index_loop _ (fun j => Q (first + r.val * x.layout.width.val + j))
      _ _ _ _ (by simp) p ?_ ?_) fun x2 p2 => (spec_ok _).2 ⟨_, rfl, p2⟩
    · rintro t it it' x2 ht nx p
      simp only [check.side.Side.spread_groups_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec_bind (spread_lane_spec C h a hw hb he hd hg r t p (by omega) ht (by omega) (joined_at ht) (joined_at ht)) fun x3 p3 =>
        (spec_ok _).2 ⟨_, rfl, p3⟩
    · rintro it it' x2 nx p
      simp only [check.side.Side.spread_groups_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [Nat.succ_mul, ← Nat.add_assoc]⟩
  · rintro it it' x1 nx p
    simp only [check.side.Side.spread_groups_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p⟩
  · rintro _ ⟨s, y, m, rfl, p⟩
    exact spec_bind (Check.wipe_groups_spec C _) fun _ _ => spec_bind (Check.wipe_groups_spec C _) fun _ _ => (spec_ok _).2 ⟨s, y, m, rfl, p⟩

end Refine.LargeEngine.Sides.Fold
