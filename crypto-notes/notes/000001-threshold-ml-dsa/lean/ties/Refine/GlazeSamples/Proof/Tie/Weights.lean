import Refine.GlazeSamples.Statement.Tie
import Refine.GlazeSamples.Proof.Params
import Refine.GlazeSamples.Proof.Tags.Base
import Refine.GlazeLasting.Proof.Setup.Rows.First
import Refine.GlazeLasting.Proof.Matrix.Times
/-! # The sums of step 8 -/
noncomputable section
namespace Refine.GlazeSamples.Tie.Weighing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical Finset
open Glaze (Runs Words64 text)
open GlazeLasting (ZQ AreZ IsZ packZ)
open GlazeLasting.Trees (sec_deref sec_mut sec_new sl_at vec_at vec_mut get_set)
open GlazeLasting.Matrix (widen add64 mul64 sum_le mul_le)
open MoulinUnaided.Ring (big wrap_eq shl_spec big_add big_sub from_i64_spec mul_i64_spec big_zero)
open moulin_mpc.ring.int192 (I192)
set_option exponentiation.threshold 400
attribute [local irreducible] Tags.laneSum First.weighed GlazeLasting.Q

theorem q2_lt : (0 : ℤ) < Q2 ∧ (Q2 : ℤ) < 2 ^ 176 := by
  have p : Moulin.P = 16476570255361 := rfl
  have q := GlazeLasting.Q_eq
  unfold Q2; rw [p, q]; norm_num
theorem lanes4 : params.OWN_LANES.val = 4 := by simp [params.OWN_LANES]
theorem tossed2 : params.TOSSED.val = 2 := by simp [params.TOSSED]
theorem pieces8 : setup.tie.PIECES.val = 8 := by simp [setup.tie.PIECES]
theorem piece22 : setup.tie.PIECE.val = 22 := by simp [setup.tie.PIECE]
theorem held {α β} [Inhabited α] {R : α → β → Prop} {l n f} (h : Tags.Holds R l n f) {i} (hi : i < n) : R l[i]! (f i) := by
  rw [getElem!_pos l i (h.1 ▸ hi)]; exact h.2 i _
theorem part_spec (x row : Slice I32) (n : Usize) (hn : n.val = 9984) (v g : ℕ → ℤ) (hx : Short x.val 9984 v) (lr : row.val.length = 9984)
    (hr : ∀ i < 9984, row.val[i]!.val = g i ∧ |g i| ≤ 2 ^ 22) :
    setup.tie.First.weighed_loop0_loop0_loop0 ⟨0#usize, n⟩ x row 0#i64 ⦃ r => r.val = ∑ i ∈ range 9984, g i * v i ⦄ := by
  have lx := hx.1.1
  unfold setup.tie.First.weighed_loop0_loop0_loop0
  refine index_loop _ (fun k (s : I64) => s.val = ∑ i ∈ range k, g i * v i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e h
    simp only [setup.tie.First.weighed_loop0_loop0_loop0.body, e, bind_tc_ok, Std.lift, sl_at row i (by omega), sl_at x i (by omega), uncurry_apply_pair]
    have u := sum_le (f := fun i => g i * v i) (n := i.val + 1) fun k hk => mul_le (hr k (by omega)).2 (hx.2 k (by omega))
    have p := mul_le (hr i.val (by omega)).2 (hx.2 i.val (by omega))
    have m : (core.num.I64.wrapping_mul (IScalar.cast .I64 row.val[i.val]!) (IScalar.cast .I64 x.val[i.val]!)).val = g i.val * v i.val := by
      rw [mul64] <;> rw [widen _ _ (by decide), widen _ _ (by decide), (hr _ (by omega)).1, held hx.1 (by omega)]; omega
    rw [sum_range_succ] at u
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [sum_range_succ, add64] <;> rw [m, h]; push_cast at u; omega
  · intro it it' s e h
    simp only [setup.tie.First.weighed_loop0_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
theorem horner (a s p : ℤ) (h : s = a % Q2) : ((s * 2 ^ 11 % Q2) * 2 ^ 11 + p) % Q2 = (a * 2 ^ 22 + p) % Q2 := by
  have e1 : s ≡ a [ZMOD Q2] := h ▸ Int.mod_modEq _ _
  have e2 : s * 2 ^ 11 % Q2 ≡ a * 2 ^ 11 [ZMOD Q2] := (Int.mod_modEq _ _).trans (e1.mul_right _)
  have := (e2.mul_right (2 ^ 11)).add_right p
  rwa [mul_assoc, ← pow_add] at this

variable [W : Wide.Laws]
theorem lane_spec {f y} (hf : FirstIs f y) (x : Slice I32) (n l : Usize) (hn : n.val = 9984) (hl : l.val < 4) {v} (hx : Short x.val 9984 v) :
    setup.tie.First.weighed_loop0_loop0 ⟨0#usize, setup.tie.PIECES⟩ f x n l I192.ZERO ⦃ r => r.1 = f ∧
      big r.2 = (∑ i ∈ range 9984, y.chi[9984 * l.val + i]! * v i) % Q2 ⦄ := by
  obtain ⟨c1, c2, c3, c4⟩ := hf.chi
  obtain ⟨q0, q1⟩ := q2_lt
  have := Tags.room; have := pieces8; have := piece22
  have rng i (hi : i < 9984) : 0 ≤ y.chi[9984 * l.val + i]! ∧ y.chi[9984 * l.val + i]! < Q2 := by
    rw [getElem!_pos y.chi _ (by omega)]; exact c2 _ (List.getElem_mem _)
  unfold setup.tie.First.weighed_loop0_loop0
  refine index_loop _ (fun d (s : I192) => big s = (∑ i ∈ range 9984, y.chi[9984 * l.val + i]! / 2 ^ (22 * (8 - d)) * v i) % Q2) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [big_zero, sum_eq_zero fun i hi => ?_]; · rfl
    have := rng i (mem_range.1 hi)
    rw [Int.ediv_eq_zero_of_lt this.1 (this.2.trans (by simpa using q1)), zero_mul]
  · intro d it it' s hd e h
    simp only [setup.tie.First.weighed_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    rw [pieces8, hi] at h1
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have e3 : i3.val = 8 * l.val + (7 - d.val) := by omega
    step as ⟨i4, h4⟩
    rw [e3, hn] at h4
    step as ⟨t, ht, lt⟩
    have lt' : n.val ≤ t.val.length := by simp at lt; omega
    step as ⟨row, hrow, lrow⟩
    have lr : row.val.length = 9984 := by simp at lrow; omega
    step with part_spec x row n hn v (fun i => y.chi[9984 * l.val + i]! / 2 ^ (22 * (7 - d.val)) % 2 ^ 22) hx lr (fun i hi => ⟨by
      rw [← c4 _ hl _ (by omega) i hi, hrow, ht, getElem!_pos _ i (by simp; omega), getElem!_pos f.chi.val _ (by omega)]; simp [h4], by rw [abs_le]; omega⟩) as ⟨part, hp⟩
    have b0 := Int.emod_nonneg (∑ i ∈ range 9984, y.chi[9984 * l.val + i]! / 2 ^ (22 * (8 - d.val)) * v i) q0.ne'
    have b1 := Int.emod_lt_of_pos (∑ i ∈ range 9984, y.chi[9984 * l.val + i]! / 2 ^ (22 * (8 - d.val)) * v i) q0
    rw [← h] at b0 b1
    have done (r : ℤ) (e : r = ((big s * 2 ^ 11 % Q2) * 2 ^ 11 + part.val) % Q2) :
        r = (∑ i ∈ range 9984, y.chi[9984 * l.val + i]! / 2 ^ (22 * (8 - (d.val + 1))) * v i) % Q2 := by
      rw [e, horner _ _ _ h, hp, sum_mul, ← sum_add_distrib]
      refine congrArg (· % (Q2 : ℤ)) (sum_congr rfl fun i _ => ?_)
      rw [show 8 - (d.val + 1) = 7 - d.val by omega, show 22 * (8 - d.val) = 22 * (7 - d.val) + 22 by omega, pow_add, ← Int.ediv_ediv_of_nonneg (by positivity), mul_right_comm, ← add_mul]
      generalize y.chi[9984 * l.val + i]! / 2 ^ (22 * (7 - d.val)) = u
      exact congrArg (· * v i) (by omega)
    clear h hp c4 rng
    replace b1 := b1.trans q1
    step as ⟨k, hk⟩
    have hk : k.val = 11 := by omega
    step with shl_spec s k (by omega) as ⟨a, ha⟩
    rw [hk, wrap_eq (by rw [abs_lt]; clear * - b0 b1; omega)] at ha
    step with W.reduce a (by rw [abs_lt, ha]; clear * - b0 b1; omega) as ⟨b, hb⟩
    have b2 := Int.emod_nonneg (big a) q0.ne'; have b3 := (Int.emod_lt_of_pos (big a) q0).trans q1
    rw [← hb] at b2 b3
    step as ⟨k', hk'⟩
    have hk' : k'.val = 11 := by omega
    step with shl_spec b k' (by omega) as ⟨c, hc⟩
    rw [hk', wrap_eq (by rw [abs_lt]; clear * - b2 b3; omega)] at hc
    step with from_i64_spec part as ⟨w, hw⟩
    have pb : -2 ^ 63 ≤ part.val ∧ part.val < 2 ^ 63 := by clear * -; scalar_tac
    step with big_add c w as ⟨z, hz⟩
    rw [wrap_eq (by rw [abs_lt, hc, hw]; clear * - b2 b3 pb; omega)] at hz
    step with W.reduce z (by rw [abs_lt, hz, hc, hw]; clear * - b2 b3 pb; omega) as ⟨r, hr⟩
    exact ⟨_, rfl, done _ (by rw [hr, hz, hc, hb, ha, hw])⟩
  · intro it it' s e h
    simp only [setup.tie.First.weighed_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [pieces8] using h⟩
theorem weighed_spec {f y} (hf : FirstIs f y) (x : Slice I32) (masks : Slice I192) (out : alloc.vec.Vec I192) {v} {m : ℕ → ℤ} (hx : Short x.val 9984 v)
    (lm : 4 ≤ masks.val.length) (hm : ∀ l < 4, big masks.val[l]! = m l ∧ 0 ≤ m l ∧ m l < Q2) (lo : out.val.length ≤ 1000) :
    f.weighed x masks out ⦃ r => r.val.map big = out.val.map big ++ (List.range 4).map fun l => y.weighed v (m l) l ⦄ := by
  obtain ⟨q0, q1⟩ := q2_lt
  have := Tags.room; have := lanes4
  have ln : (Slice.len x).val = 9984 := by simpa using hx.1.1
  unfold setup.tie.First.weighed setup.tie.First.weighed_loop0
  refine index_loop _ (fun k (s : setup.tie.First × alloc.vec.Vec I192) => s.1 = f ∧ s.2.val.map big = out.val.map big ++ (List.range k).map fun l => y.weighed v (m l) l)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro l it it' ⟨f', o⟩ hl e ⟨ef, h⟩
    dsimp only at ef h; subst f'
    have : o.val.length = out.val.length + l.val := by simpa using congrArg List.length h
    simp only [setup.tie.First.weighed_loop0.body, e, bind_tc_ok, uncurry_apply_pair, sl_at masks l (by omega)]
    refine spec_bind (lane_spec hf x _ l ln (by omega) hx) fun ⟨f', s⟩ ⟨ef, hs⟩ => ?_
    dsimp only at ef hs; subst f'
    simp only [uncurry_apply_pair]
    obtain ⟨m1, m2, m3⟩ := hm l.val (by omega)
    have b0 := Int.emod_nonneg (∑ i ∈ range 9984, y.chi[9984 * l.val + i]! * v i) q0.ne'
    have b1 := Int.emod_lt_of_pos (∑ i ∈ range 9984, y.chi[9984 * l.val + i]! * v i) q0
    rw [← hs] at b0 b1
    replace b1 := b1.trans q1; replace m3 := m3.trans q1
    step with big_add s masks.val[l.val]! as ⟨z, hz⟩
    rw [wrap_eq (by rw [abs_lt, m1]; clear * - b0 b1 m2 m3; omega)] at hz
    step with W.reduce z (by rw [abs_lt, hz, m1]; clear * - b0 b1 m2 m3; omega) as ⟨r, hr⟩
    step as ⟨o', ho⟩
    refine ⟨_, rfl, rfl, ?_⟩
    rw [ho, List.map_append, h, List.range_succ, List.map_append, List.append_assoc, List.map_singleton, List.map_singleton, hr, hz, hs, m1,
      Int.emod_add_emod]
    unfold First.weighed; with_reducible rfl
  · rintro it it' ⟨f', o⟩ e ⟨-, h⟩
    simp only [setup.tie.First.weighed_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, lanes4 ▸ h⟩
omit W in
theorem trees_at (y : First) (t masks) {j a l} (h : j / 4 = a) (h' : j % 4 = l) : y.trees t masks j = y.weighed (fun i => t (9984 * a + i)) (masks j) l := by
  subst h h'; unfold First.trees; with_reducible rfl
theorem trees_spec {f y s t masks g} (hf : FirstIs f y) (hs : SideIs s t masks g) :
    f.over_trees s ⦃ r => r.val.val.map big = (List.range 160).map (y.trees t masks) ⦄ := by
  obtain ⟨h1, h2, h3, -⟩ := hs
  have := Tags.room; have := lanes4; have l1 := h1.1.1; have l2 := h2.1.1
  have c20 : params.COLUMNS.val = 20 := by simp [params.COLUMNS]
  unfold setup.tie.First.over_trees setup.tie.First.over_trees_loop
  simp only [sec_deref, bind_tc_ok, zeroize.Zeroizing.new]
  step as ⟨n, hn⟩
  have hn : n.val = 9984 := by rw [hn, c20]; simp [h3]
  step as ⟨k, hk⟩
  refine index_loop _ (fun j (o : zeroize.Zeroizing (alloc.vec.Vec I192)) => o.val.val.map big = (List.range (4 * j)).map (y.trees t masks)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro x it it' o hx e h
    have lo : o.val.val.length = 4 * x.val := by simpa using congrArg List.length h
    simp only [setup.tie.First.over_trees_loop.body, e, bind_tc_ok, uncurry_apply_pair, sec_deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨i, hi⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [hn] at hi; rw [hn, e1] at e2
    step as ⟨a, ha, la⟩
    step as ⟨i3, e3⟩
    rw [lanes4] at e3
    step as ⟨b, hb, lb⟩
    have lb : b.val.length = 160 - i3.val := by simpa [l2] using lb
    refine spec_bind (weighed_spec hf a b o.val (v := fun i => t (9984 * x.val + i)) (m := fun l => masks (4 * x.val + l))
      ⟨⟨by simp at la; omega, fun j hj => ?_⟩, fun j hj => h1.2 _ (by omega)⟩ (by omega) (fun l hl => ⟨?_, h2.2 _ (by omega)⟩) (by omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · have := h1.1.2 (9984 * x.val + j) (by simp at la; omega)
      simpa [ha, List.slice, hi] using this
    · rw [← held h2.1 (show 4 * x.val + l < 160 by omega), hb, getElem!_pos _ l (by simp; omega), getElem!_pos s.masks.val _ (by omega)]; simp [e3]
    · dsimp only
      rw [hr, h, Nat.mul_succ, List.range_add, List.map_append, List.map_map]
      refine congrArg (_ ++ ·) (List.map_congr_left fun l hl => ?_)
      have := List.mem_range.1 hl
      rw [Function.comp_apply, trees_at y t masks (a := x.val) (l := l) (by omega) (by omega)]
  · intro it it' o e h
    simp only [setup.tie.First.over_trees_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show 4 * k.val = 160 by omega] at h⟩
omit W in
theorem wide_length : ∀ v, (packWide v).length = 22 * v.length
  | [] => rfl
  | x :: v => by have := wide_length v; unfold packWide at this ⊢; rw [List.flatMap_cons, List.length_append, this]; simp [le]; omega
omit W in
theorem zs {l n f} (h : Tags.Holds IsZ l n f) : AreZ l ((List.range n).map f) :=
  List.forall₂_iff_get.2 ⟨by simp [h.1], fun i h1 h2 => by simpa using h.2 i h1⟩
variable [A : GlazeLasting.Arith.Laws]
theorem packed_spec (a : Slice I192) (b : Slice glaze_lasting.zq.Zq) {u v} (ha : a.val.map big = (List.range 160).map u) (hu : ∀ j < 160, 0 ≤ u j ∧ u j < Q2)
    (hb : Tags.Holds IsZ b.val 40 v) : setup.tie.packed a b ⦃ r => text r.val = packed u v ⦄ := by
  have := Tags.room; have := q2_lt; have lb := hb.1
  have la : a.val.length = 160 := by simpa using congrArg List.length ha
  have w22 : wide.BYTES.val = 22 := by simp [wide.BYTES]
  unfold setup.tie.packed
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
  step as ⟨i1, h1⟩
  step with A.size b.len (by simp [lb]; omega) as ⟨i3, h3⟩
  have : i1.val = 22 * 160 := by rw [h1, w22]; simp [la]
  have : i3.val = 660 := by rw [h3]; simp [lb]
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  refine spec_bind (W.pack a _ ha (fun y hy => ?_) (by simp; omega)) fun o ho => ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    have := hu j (List.mem_range.1 hj); omega
  have lo : o.val.length = 22 * 160 := by
    have := congrArg List.length ho
    rw [bytes_length, List.length_append, bytes_length, wide_length, List.length_map, List.length_range] at this
    simpa using this
  refine spec_bind (A.pack b o (zs hb) (by simp; omega)) fun r hr => (spec_ok _).2 ?_
  simpa [text, packed, ho] using hr
omit W A in
theorem weighed_range (y : First) (v m l) : 0 ≤ y.weighed v m l ∧ y.weighed v m l < Q2 := by
  unfold First.weighed; exact ⟨Int.emod_nonneg _ q2_lt.1.ne', Int.emod_lt_of_pos _ q2_lt.1⟩
omit W A in
theorem tree_range (y : First) (t masks j) : 0 ≤ y.trees t masks j ∧ y.trees t masks j < Q2 := weighed_range ..
theorem opens_spec {f x os masks v} (o : setup.keys.Own) (hf : FirstIs f x) (h1 : Short o.secret.val 9984 os) (h2 : Residues o.masks.val 4 masks)
    (h3 : Tags.Holds IsZ o.values.val 8207 v) : f.open o ⦃ r => Residues r.own.val 4 (fun l => x.weighed os (masks l) l) ∧
      Tags.Holds IsZ r.columns.val 2 fun l => ∑ i ∈ range 8207, (x.lanes[l]!)[i]! * v i ⦄ := by
  have := Tags.room; have := tossed2; have ll := hf.lanes.1
  unfold setup.tie.First.open setup.tie.First.open_loop
  simp only [sec_deref, bind_tc_ok]
  refine spec_bind (weighed_spec hf _ _ _ (v := os) (m := masks) (by simpa using h1) (by simp [h2.1.1]) (fun l hl => ⟨by simpa using held h2.1 hl, h2.2 l hl⟩) (by simp))
    fun w hw => spec_bind (Pₘ := fun r => Tags.Holds IsZ r.val 2 fun l => ∑ i ∈ range 8207, (x.lanes[l]!)[i]! * v i) ?_ fun c hc => (spec_ok _).2 ⟨⟨?_, fun l _ => weighed_range ..⟩, hc⟩
  · refine index_loop _ (fun k (r : alloc.vec.Vec glaze_lasting.zq.Zq) => Tags.Holds IsZ r.val k fun l => ∑ i ∈ range 8207, (x.lanes[l]!)[i]! * v i) _ _ _ _ (by simp)
      ⟨by simp, by simp⟩ ?_ ?_
    · intro l it it' r hl e h
      have lr := h.1
      have lane := held hf.lanes (show l.val < 2 by omega)
      simp only [setup.tie.First.open_loop.body, e, bind_tc_ok, uncurry_apply_pair, sec_deref, vec_at f.lanes l (by omega)]
      generalize f.lanes.val[l.val]! = a at lane
      refine spec_bind (A.dot _ _ (by simpa using zs lane) (by simpa using zs h3) (by simp [lane.1, h3.1]) (by simp [lane.1])) fun z hz => ?_
      step as ⟨r', hr⟩
      refine ⟨_, rfl, hr ▸ Tags.All.push (P := fun l z => IsZ z (∑ i ∈ range 8207, (x.lanes[l]!)[i]! * v i)) h (hz.congr ?_)⟩
      rw [show (alloc.vec.Vec.deref a).length = 8207 by simpa using lane.1]
      exact sum_congr rfl fun i hi => by have := mem_range.1 hi; simp [this]
    · intro it it' r e h
      simp only [setup.tie.First.open_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, tossed2 ▸ h⟩
  · have lw : w.val.length = 4 := by simpa using congrArg List.length hw
    refine ⟨lw, fun i hi => ?_⟩
    have := congrArg (·[i]!) hw
    simpa [hi, lw ▸ hi] using this
variable [T : Tags.Laws modQ onQ IsZ]
theorem sums_spec {f x s t masks g} (hf : FirstIs f x) (hs : SideIs s t masks g) : f.sums s ⦃ r => text r.val = packed (x.trees t masks) (x.column g) ⦄ := by
  unfold setup.tie.First.sums
  simp only [sec_deref, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (trees_spec hf hs) fun z hz => spec_bind (T.sums (n := 8207) (m := 2) (w := fun l v => (x.lanes[l]!)[v]!) f.lanes.deref (by norm_num) (by norm_num) hs.2.2.2 (by rw [deref_val]; exact hf.lanes)) fun c hc =>
    packed_spec _ _ (by rw [deref_val]; exact hz) (fun j _ => tree_range ..) (by rw [deref_val]; exact ⟨hc.1, fun i h => by have := hc.2 i h; unfold First.column; with_reducible_and_instances exact this⟩)
theorem expected_spec {f x t masks g nu d own u} (h : setup.keys.Held) (o : setup.tie.Opened) (hf : FirstIs f x) (hs : SideIs h.keys t masks g)
    (h1 : Tags.Holds (·.val = ·) h.missing.val 40 nu) (h2 : ∀ i < 40, |nu i| ≤ 64) (h3 : Tags.Smalls h.digits.val d 2048) (h4 : Residues o.own.val 4 own)
    (h5 : Tags.Holds IsZ o.columns.val 2 u) :
    f.expected h o ⦃ r => text r.val = packed (fun j => (nu (j / 4) * own (j % 4) - x.trees t masks j) % Q2) fun j => x.column g j - d (j / 2) * u (j % 2) ⦄ := by
  obtain ⟨q0, q1⟩ := q2_lt
  have := Tags.room; have := lanes4; have l1 := h1.1; have l4 := h4.1.1
  unfold setup.tie.First.expected setup.tie.First.expected_loop
  simp only [sec_deref, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (trees_spec hf hs) fun z hz => ?_
  have lz : z.val.val.length = 160 := by simpa using congrArg List.length hz
  refine spec_bind (Pₘ := fun r => r.1 = o ∧ r.2.val.val.map big = (List.range 160).map fun j => (nu (j / 4) * own (j % 4) - x.trees t masks j) % Q2) ?_ ?_
  · refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec I192)) => r.val.val.length = 160 ∧ ∀ j < 160,
      big r.val.val[j]! = if j < k then (nu (j / 4) * own (j % 4) - x.trees t masks j) % Q2 else x.trees t masks j) _ _ _ _ (by simp) ⟨lz, fun j hj => ?_⟩ ?_ ?_
    · have := congrArg (·[j]!) hz
      simpa [hj, lz] using this
    · intro k it it' r hk e ⟨lr, I⟩
      have hk : k.val < 160 := by simpa [lz] using hk
      simp only [setup.tie.First.expected_loop.body, e, bind_tc_ok, uncurry_apply_pair, sec_deref, Std.lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, vec_at r.val k (by omega), vec_mut r.val k (by omega)]
      step as ⟨i, hi⟩
      rw [lanes4] at hi
      rw [GlazeLasting.Trees.vec_atu o.own i (by omega), bind_tc_ok]
      step as ⟨i2, hi2⟩
      rw [lanes4] at hi2
      rw [GlazeLasting.Trees.vec_atu h.missing i2 (by omega), bind_tc_ok]
      have a1 := held h4.1 (show i.val < 4 by omega); have a2 := h4.2 i.val (by omega)
      have n1 := held h1 (show i2.val < 40 by omega); have n2 := h2 i2.val (by omega)
      have p := abs_le.1 (mul_le (x := own i.val) (a := 2 ^ 176) (by rw [abs_le]; omega) n2)
      have old := I _ hk
      rw [if_neg (by omega)] at old
      have tr := tree_range x t masks k.val
      have t2 := tr.2.trans q1; have t1 := tr.1
      generalize hτ : x.trees t masks k.val = τ at old t1 t2
      step with mul_i64_spec o.own.val[i.val]! as ⟨due, hd⟩
      rw [widen _ _ (by decide), a1, n1, wrap_eq (by rw [abs_lt]; clear * - p; omega)] at hd
      step with big_sub due r.val.val[k.val]! as ⟨w, hw⟩
      rw [hd, old, wrap_eq (by rw [abs_lt]; clear * - p t1 t2; omega)] at hw
      step with W.reduce w (by rw [abs_lt, hw]; clear * - p t1 t2; omega) as ⟨y, hy⟩
      refine ⟨_, rfl, by simpa using lr, fun j hj => ?_⟩
      dsimp only
      rw [alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
      split
      · subst j; rw [if_pos (by omega), hy, hw, hi, hi2, mul_comm, hτ]
      · rw [I j hj]; exact if_congr (by omega) rfl rfl
    · intro it it' r e ⟨lr, I⟩
      simp only [setup.tie.First.expected_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, rfl, List.ext_getElem (by simp [lr]) fun j j1 j2 => ?_⟩
      have hj : j < 160 := by simpa using j2
      have := I j hj
      rw [if_pos (by simpa [lz] using hj), getElem!_pos r.val.val j (by omega)] at this
      simpa using this
  rintro ⟨o', r⟩ ⟨eo, hr⟩
  dsimp only at eo hr; subst o'
  simp only [uncurry_apply_pair]
  exact spec_bind (T.expected (n := 8207) (m := 2) (w := fun l v => (x.lanes[l]!)[v]!) f.lanes.deref h.digits.deref o.columns.deref (by norm_num) (by norm_num) hs.2.2.2 (by rw [deref_val]; exact hf.lanes)
    ⟨by simpa using h3.1, fun c hc => (h3.2 c hc).trans (by norm_num)⟩ (by simpa using h5)) fun c hc =>
    packed_spec _ _ (by rw [deref_val]; exact hr) (fun j _ => ⟨Int.emod_nonneg _ q0.ne', Int.emod_lt_of_pos _ q0⟩) (by rw [deref_val]; exact ⟨hc.1, fun i h => by have := hc.2 i h; unfold First.column; with_reducible_and_instances exact this⟩)
omit W A T in
theorem _root_.Refine.GlazeSamples.Tie.Weights.claim : Weights.Claim := fun _ _ _ _ => ⟨opens_spec, sums_spec, expected_spec⟩

end Refine.GlazeSamples.Tie.Weighing
