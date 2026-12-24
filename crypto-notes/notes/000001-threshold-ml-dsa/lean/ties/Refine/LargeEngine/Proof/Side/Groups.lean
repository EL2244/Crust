import Refine.LargeEngine.Proof.Side.Meet
/-! # The cross terms of groups -/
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
theorem pick_block {M : Type} [AddCommMonoid M] {b k j : ℕ} (hk : k < b * b) (hj : j < b) (f : ℕ → M) :
    (∑ m ∈ range b, if k = j + b * m then f m else 0) = if k % b = j then f (k / b) else 0 := by
  have e := Nat.mod_add_div k b
  have lt : k / b < b := Nat.div_lt_of_lt_mul hk
  split
  · rw [sum_eq_single (k / b) (fun m _ ne => if_neg fun c => ne ?_) (fun c => absurd (mem_range.2 lt) c), if_pos (by omega)]
    rw [c, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
  · exact sum_eq_zero fun m _ => if_neg fun c => ‹¬ _› (by rw [c, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj])

/-- The terms for the first n blocks of level 0 on the right. -/
abbrev gathered (Z : Sided ρ) (l before far run right n m : ℕ) : Ten ρ :=
  ∑ e ∈ range n, (if l = 0 then 1 else Z.first.getD e 0) • met Z before far run (e * far + right * run) m
theorem cross_right_spec (h : IsSide I P me test x Z) {W : ℕ} (hw : Wide Z W) (l b before run far right : Usize) (sums outer : alloc.vec.Vec S)
    (p : G) (hs : Are I.sum sums.val b.val fun _ => 0) (ho : Are I.sum outer.val b.val fun _ => 0) (hp : Spare I p W)
    (hb : 1 ≤ b.val ∧ b.val ≤ 8) (h1 : before.val ≤ 8) (h2 : far.val < 2 ^ 40) (h3 : run.val < 2 ^ 40) (h4 : right.val < b.val)
    (h5 : l.val ≠ 0 → before.val ≤ Z.first.length) :
    check.side.Side.cross_groups_loop0_loop0 C ⟨0#usize, before⟩ x l b before run far sums outer p right ⦃ x' s' o' p' =>
      IsSide I P me test x' Z ∧ Spare I p' W ∧
      Are I.sum s'.val b.val (fun m => if l.val = 0 then gathered Z l.val before.val far.val run.val right.val before.val m else 0) ∧
      Are I.sum o'.val b.val fun m => if l.val = 0 then 0 else gathered Z l.val before.val far.val run.val right.val before.val m ⦄ := by
  have := w64 C
  unfold check.side.Side.cross_groups_loop0_loop0
  refine index_loop _ (fun n (z : check.side.Side Self L T S G U R (UScalar ty) × alloc.vec.Vec S × alloc.vec.Vec S × G) =>
    IsSide I P me test z.1 Z ∧ Spare I z.2.2.2 W ∧
    Are I.sum z.2.1.val b.val (fun m => if l.val = 0 then gathered Z l.val before.val far.val run.val right.val n m else 0) ∧
    Are I.sum z.2.2.1.val b.val fun m => if l.val = 0 then 0 else gathered Z l.val before.val far.val run.val right.val n m) _ _ _ _ (by simp)
    ⟨h, hp, hs.congr fun _ _ => by simp [gathered], ho.congr fun _ _ => by simp [gathered]⟩ ?_ ?_
  · rintro e it it' ⟨y, s, o, p⟩ he nx ⟨q1, q2, q3, q4⟩
    obtain ⟨s1, back, e1, e2, e3⟩ := lend_vec s
    simp only [check.side.Side.cross_groups_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, e1]
    have m1 : e.val * far.val ≤ 8 * 2 ^ 40 := Nat.mul_le_mul (by omega) h2.le
    have m2 : right.val * run.val ≤ 8 * 2 ^ 40 := Nat.mul_le_mul (by omega) h3.le
    refine spec_bind (mul_is e far rfl (by omega)) fun a1 f1 => spec_bind (mul_is right run rfl (by omega)) fun a2 f2 =>
      spec_bind (add_is a1 a2 (by rw [f1, f2]) (by omega)) fun a fa =>
      spec_bind (meet_run_spec C q1 hw a b before far run s1 p (e2 ▸ q3) q2 hb h1 h2 h3 (by omega)) fun ⟨y1, s2, p1⟩ ⟨u1, u2, u3⟩ => ?_
    rw [fa] at u3
    simp only [Std.uncurry_apply_pair]
    by_cases z : l.val = 0
    · rw [if_neg (by simp; scalar_tac)]
      refine (spec_ok _).2 ⟨_, rfl, u1, u2, ?_, q4.congr fun _ _ => by simp only [z, if_true]⟩
      dsimp only
      rw [e3]
      exact u3.congr fun m _ => by simp only [z, if_true, gathered, sum_range_succ, one_smul]
    · rw [if_pos (by simp; scalar_tac)]
      obtain ⟨s3, back1, g1, g2, g3⟩ := lend_vec (back s2)
      obtain ⟨s4, back2, k1, k2, k3⟩ := lend_vec o
      simp only [g1, k1, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (carry_spec C u1 e s3 s4 ((g2.trans (e3 s2)).symm ▸ u3) (k2 ▸ q4) (by have := h5 z; omega)) fun ⟨y2, s5, s6⟩ ⟨v1, v2, v3⟩ =>
        (spec_ok _).2 ⟨_, rfl, v1, u2, ?_, ?_⟩
      · dsimp only
        rw [g3]
        exact v2.congr fun _ _ => by simp only [z, if_false]
      · dsimp only
        rw [k3]
        exact v3.congr fun m _ => by simp only [z, if_false, gathered, sum_range_succ, zero_add]
  · rintro it it' ⟨y, s, o, p⟩ nx q
    simp only [check.side.Side.cross_groups_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q⟩

theorem cross_rights_spec (h : IsSide I P me test x Z) {W : ℕ} (hw : Wide Z W) (n l b before run far : Usize) (cross : Slice L)
    (sums outer : alloc.vec.Vec S) (p : G) {f : ℕ → Chk ρ} (hc : Are I.one cross.val (b.val * b.val) f) (hn : n.val ≤ b.val)
    (hs : Are I.sum sums.val b.val fun _ => 0) (ho : Are I.sum outer.val b.val fun _ => 0) (hp : Spare I p W)
    (hb : 1 ≤ b.val ∧ b.val ≤ 8) (h1 : before.val ≤ 8) (h2 : far.val < 2 ^ 40) (h3 : run.val < 2 ^ 40)
    (h5 : l.val ≠ 0 → before.val ≤ Z.first.length) :
    check.side.Side.cross_groups_loop0 C ⟨0#usize, n⟩ x l cross b before run far sums outer p ⦃ x' c' _ =>
      IsSide I P me test x' Z ∧ Are I.one c'.val (b.val * b.val) fun k => f k + if k % b.val < n.val then pairing ρ (atMe P me Z.values .Out)
        (gathered Z l.val before.val far.val run.val (k % b.val) before.val (k / b.val)) else 0 ⦄ := by
  have bb : b.val * b.val ≤ 64 := Nat.mul_le_mul hb.2 hb.2
  unfold check.side.Side.cross_groups_loop0
  refine index_loop _ (fun j (z : check.side.Side Self L T S G U R (UScalar ty) × Slice L × alloc.vec.Vec S × alloc.vec.Vec S × G) =>
    IsSide I P me test z.1 Z ∧ Spare I z.2.2.2.2 W ∧ Are I.sum z.2.2.1.val b.val (fun _ => 0) ∧ Are I.sum z.2.2.2.1.val b.val (fun _ => 0) ∧
    Are I.one z.2.1.val (b.val * b.val) fun k => f k + if k % b.val < j then pairing ρ (atMe P me Z.values .Out)
      (gathered Z l.val before.val far.val run.val (k % b.val) before.val (k / b.val)) else 0) _ _ _ _ (by simp)
    ⟨h, hp, hs, ho, hc.congr fun _ _ => by simp⟩ ?_ ?_
  · rintro j it it' ⟨y, c, s, o, p⟩ hj nx ⟨q1, q2, q3, q4, q5⟩
    simp only [check.side.Side.cross_groups_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (cross_right_spec C q1 hw l b before run far j s o p q3 q4 q2 hb h1 h2 h3 (by omega) h5)
      fun ⟨y1, s1, o1, p1⟩ ⟨u1, u2, u3, u4⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    have near : ∀ m < b.val, j.val + b.val * m < b.val * b.val := fun m hm => by nlinarith
    have step : ∀ k < b.val * b.val, (f k + if k % b.val < j.val then pairing ρ (atMe P me Z.values .Out)
        (gathered Z l.val before.val far.val run.val (k % b.val) before.val (k / b.val)) else 0) + (∑ m ∈ range b.val, if k = j.val + b.val * m then
        pairing ρ (atMe P me Z.values .Out) (gathered Z l.val before.val far.val run.val j.val before.val m) else 0) =
        f k + if k % b.val < j.val + 1 then pairing ρ (atMe P me Z.values .Out)
          (gathered Z l.val before.val far.val run.val (k % b.val) before.val (k / b.val)) else 0 := fun k hk => by
      rw [pick_block hk (by omega), add_assoc]
      rcases Nat.lt_trichotomy (k % b.val) j.val with e | e | e
      · rw [if_pos e, if_neg e.ne, if_pos (by omega), add_zero]
      · rw [if_neg (by omega), if_pos e, if_pos (by omega), zero_add, e]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
    by_cases z : l.val = 0
    · obtain ⟨s2, back, e1, e2, e3⟩ := lend_vec s1
      rw [if_pos (by scalar_tac)]
      simp only [e1, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (close_all_spec C u1 s2 c j b (e2 ▸ u3.congr fun _ _ => if_pos z) q5 near (by omega)) fun ⟨y2, s3, c1⟩ ⟨v1, v2, v3⟩ =>
        (spec_ok _).2 ⟨_, rfl, v1, u2, (e3 s3).symm ▸ v2, u4.congr fun _ _ => if_pos z, v3.congr step⟩
    · obtain ⟨s2, back, e1, e2, e3⟩ := lend_vec o1
      rw [if_neg (by scalar_tac)]
      simp only [e1, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (close_all_spec C u1 s2 c j b (e2 ▸ u4.congr fun _ _ => if_neg z) q5 near (by omega)) fun ⟨y2, s3, c1⟩ ⟨v1, v2, v3⟩ =>
        (spec_ok _).2 ⟨_, rfl, v1, u2, u3.congr fun _ _ => if_neg z, (e3 s3).symm ▸ v2, v3.congr step⟩
  · rintro it it' ⟨y, c, s, o, p⟩ nx ⟨q1, -, -, -, q⟩
    simp only [check.side.Side.cross_groups_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q1, q⟩

theorem cross_groups_spec (c : Formed P) (h : IsSide I P me test x Z) (l : Usize) {sent : Prop} (hs : Staged P Z l.val sent)
    (hl : l.val < (layout P.steps.val ρ).stay) (cross : Slice L) {f : ℕ → Chk ρ} {b : ℕ} (hb : b = (layout P.steps.val ρ).blocks[l.val]!)
    (hc : Are I.one cross.val (b * b) f) : check.side.Side.cross_groups C x l cross ⦃ x' r => IsSide I P me test x' Z ∧
      Are I.one r.val (b * b) fun k => f k + pairing ρ (atMe P me Z.values .Out) (Z.crossGroups P l.val (k / b) (k % b)) ⦄ := by
  have := w64 C
  have B := capped c ρ
  obtain ⟨-, -, lay⟩ := h.names
  have A := IsLay.blocks lay
  obtain ⟨l1, -, l3, l4, -⟩ := lay
  obtain ⟨s1, s2, s3⟩ := B.stay
  have b0 := B.block 0 (by omega)
  have bl := B.block l.val (by omega)
  have := B.sizes
  have := coords_le ρ
  unfold check.side.Side.cross_groups
  refine spec_bind (A.at (by omega)) fun b' eb => spec_bind (Pₘ := fun (i : Usize) => i.val ≤ 8 ∧
      i.val * x.layout.each.val = farIn (layout P.steps.val ρ)) ?_ fun inner ⟨i1, i2⟩ => ?_
  · split
    · have e : (layout P.steps.val ρ).stay = 2 := by scalar_tac
      exact spec_mono (A.at (i := 1#usize) (by simp; omega)) fun i ei => ⟨ei ▸ (B.block 1 (by omega)).2, by rw [farIn, if_pos e, ei, l4]; rfl⟩
    · exact (spec_ok _).2 ⟨by simp, by rw [farIn, if_neg (by scalar_tac), l4]; rfl⟩
  have far : farIn (layout P.steps.val ρ) ≤ 8 * 2 ^ 35 := i2 ▸ Nat.mul_le_mul i1 (by omega)
  refine spec_bind (Pₘ := fun (u : Usize × Usize) => u.1.val = (if l.val = 0 then 1 else (layout P.steps.val ρ).blocks[0]!) ∧
      u.2.val = runIn (layout P.steps.val ρ) l.val) ?_ fun ⟨before, run⟩ ⟨r1, r2⟩ => ?_
  · split
    · have e : l.val = 0 := by scalar_tac
      exact spec_bind (mul_is _ _ i2 (by omega)) fun i ei => (spec_ok _).2 ⟨by simp [e], by simp [runIn, e, ei]⟩
    · have e : l.val ≠ 0 := by scalar_tac
      exact spec_bind (A.at (i := 0#usize) (by simp; omega)) fun i ei => (spec_ok _).2 ⟨by rw [if_neg e]; exact ei, by simp [runIn, e, l4]⟩
  dsimp only at r1 r2
  have hr : run.val < 2 ^ 40 := by rw [r2, runIn]; split <;> omega
  rw [K.ring]
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  obtain rfl : b = b'.val := hb.trans eb.symm
  refine spec_bind (mul_is _ _ i2 (by omega)) fun far' ef => spec_bind (zeros_spec C b' (by omega)) fun sums h1 =>
    spec_bind (zeros_spec C b' (by omega)) fun outer h2 => spec_bind (Ring.planes_spec ρ) fun w ew =>
    spec_bind (Calls.Planes.new_spec _ w 0#usize (by omega) (by simp)) fun empty h3 =>
    spec_bind (K.group empty _ 0#usize 0#usize 0#usize 1#usize x.layout.width h3 ew (by simp) (by simp) (l1 ▸ B.width) (by simp)) fun p h4 =>
    spec_bind (Pₘ := fun (n : Usize) => n.val = if Z.rows.groups.length = 0 then 0 else b'.val) ?_ fun n en =>
    spec_bind (cross_rights_spec C h hs.groups.2 n l b' before run far' cross sums outer p hc (by rw [en]; split <;> omega) h1 h2 ⟨_, h4, l1⟩
      (by omega) (by rw [r1]; split <;> omega) (by omega) hr (fun e => by rw [r1, if_neg e, hs.first e])) fun ⟨x', c', p'⟩ ⟨u1, u2⟩ =>
    spec_bind (wiped K.wipes.2.2.2.1 p') fun _ _ => (spec_ok _).2 ⟨u1, u2.congr fun k _ => ?_⟩
  · have hl : (alloc.vec.Vec.len x.rows.left).val = Z.rows.groups.length := by simpa using (lefts h).1
    split
    · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; rfl)
    · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)])
  · congr 1
    rw [en]
    by_cases z : Z.rows.groups.length = 0
    · simp [z, Sided.crossGroups, pairing_zero_right]
    · rw [if_neg z, if_pos (Nat.mod_lt _ (by omega)), ef, r1, r2]
      rfl

end Refine.LargeEngine.Sides
