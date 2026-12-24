import Refine.LargeEngine.Proof.Side.Facts
/-! # Products of groups -/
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

/-- The product of left factor a and right factor y, under the weight of a. -/
abbrev product (Z : Sided ρ) (a y : ℕ) : Ten ρ := (Z.group a).2.2 • tensor ρ ((Z.group a).1.mul ρ (Z.group y).2.1)
/-- All groups have W lanes. -/
abbrev Wide (Z : Sided ρ) (W : ℕ) : Prop := ∀ g ∈ Z.rows.groups, g.1.count = W ∧ g.2.1.count = g.1.count
abbrev Spare (I : Sight ρ L T S G U R) (p : G) (W : ℕ) : Prop := ∃ k, I.group p k ∧ k.count = W

theorem meet_spec (h : IsSide I P me test x Z) {W : ℕ} (hw : Wide Z W) (y r b before far run : Usize) (sums : Slice S) (p : G) {e : ℕ → Ten ρ}
    (hy : y.val < Z.rows.groups.length) (hs : Are I.sum sums.val b.val e) (hp : Spare I p W) (hb : 1 ≤ b.val ∧ b.val ≤ 8) (h1 : before.val ≤ 8)
    (h2 : far.val < 2 ^ 40) (h3 : run.val < 2 ^ 40) (h4 : r.val < 2 ^ 40) :
    check.side.Side.meet C x (y, r) (b, before, far, run) sums p ⦃ x' s' p' => IsSide I P me test x' Z ∧ Spare I p' W ∧
      Are I.sum s'.val b.val fun m => e m + ∑ k ∈ range before.val, if k * far.val + m * run.val + r.val < Z.rows.groups.length then
        product Z (k * far.val + m * run.val + r.val) y.val else 0 ⦄ := by
  have := w64 C
  have := Calls.wide
  unfold check.side.Side.meet
  refine spec_bind ((rights h).at hy) fun t ht => spec_bind (K.turns _ _ ht) fun u hu => ?_
  have bb : b.val * before.val ≤ 64 := Nat.mul_le_mul hb.2 h1
  refine spec_bind (mul_is b before rfl (by omega)) fun i hi => ?_
  refine spec_bind (Pₘ := fun (z : R × Slice S × G) => I.room z.1 ∧ Spare I z.2.2 W ∧ Are I.sum z.2.1.val b.val fun m => e m +
    ∑ j ∈ range i.val, if j % b.val = m ∧ j / b.val * far.val + j % b.val * run.val + r.val < Z.rows.groups.length then
      product Z (j / b.val * far.val + j % b.val * run.val + r.val) y.val else 0) ?_ fun ⟨m, s', p'⟩ ⟨q1, q2, q3⟩ =>
    spec_bind (wiped K.wipes.2.2.2.2 u) fun _ _ => (spec_ok _).2 ⟨with_room h q1, q2, q3.congr fun m hm => ?_⟩
  · unfold check.side.Side.meet_loop
    refine index_loop _ (fun n (z : R × Slice S × G) => I.room z.1 ∧ Spare I z.2.2 W ∧ Are I.sum z.2.1.val b.val fun m => e m +
      ∑ j ∈ range n, if j % b.val = m ∧ j / b.val * far.val + j % b.val * run.val + r.val < Z.rows.groups.length then
        product Z (j / b.val * far.val + j % b.val * run.val + r.val) y.val else 0) _ _ _ _ (by simp)
      ⟨h.room, hp, hs.congr fun _ _ => by simp⟩ ?_ ?_
    · rintro k it it' ⟨m, s, p⟩ hk nx ⟨q1, ⟨g, q2, q2'⟩, q3⟩
      simp only [check.side.Side.meet_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      have m1 : k.val % b.val < b.val := Nat.mod_lt _ hb.1
      have m2 : k.val / b.val * far.val ≤ 64 * 2 ^ 40 := Nat.mul_le_mul ((Nat.div_le_self _ _).trans (by omega)) h2.le
      have m3 : k.val % b.val * run.val ≤ 8 * 2 ^ 40 := Nat.mul_le_mul (by omega) h3.le
      refine spec_bind (div_is k b hb.1) fun a1 e1 => spec_bind (mul_is a1 far (by rw [e1]) (by omega)) fun a2 e2 =>
        spec_bind (rem_is k b hb.1) fun a3 e3 => spec_bind (mul_is a3 run (by rw [e3]) (by omega)) fun a4 e4 =>
        spec_bind (add_is a2 a4 (by rw [e2, e4]) (by omega)) fun a5 e5 => spec_bind (add_is a5 r (by rw [e5]) (by omega)) fun a ea => ?_
      have hl : (alloc.vec.Vec.len x.rows.left).val = Z.rows.groups.length := by simpa using (lefts h).1
      split
      · have lt : a.val < Z.rows.groups.length := by scalar_tac
        have c1 := hw _ (group_mem Z lt)
        have c2 := hw _ (group_mem Z hy)
        refine spec_bind ((lefts h).at lt) fun t1 h1 => spec_bind (K.product _ _ _ _ _ _ h1 hu q2 (by omega) (by omega)) fun p1 hp1 => ?_
        refine spec_bind (rem_is k b hb.1) fun a6 e6 => spec_bind (q3.lend (by omega)) fun ⟨t2, back⟩ ⟨h2, hb2⟩ => spec_bind ((weighs h).at lt) fun t3 h3 =>
          spec_bind (K.add_group _ _ _ _ _ _ _ h2 h3 hp1 q1) fun ⟨t4, m'⟩ ⟨h4, h5⟩ => (spec_ok _).2 ⟨_, rfl, h5, ⟨_, hp1, c1.1⟩, ?_⟩
        dsimp only
        rw [hb2]
        refine q3.set _ ?_ fun j _ ne => by rw [sum_range_succ, if_neg (by omega), add_zero]
        rw [sum_range_succ, if_pos ⟨e6.symm, ea ▸ lt⟩, ← add_assoc, ← ea]
        exact h4
      · refine (spec_ok _).2 ⟨_, rfl, q1, ⟨_, q2, q2'⟩, q3.congr fun j _ => ?_⟩
        rw [sum_range_succ, if_neg (fun c => ‹¬ _› (by have := c.2; scalar_tac)), add_zero]
    · rintro it it' ⟨m, s, p⟩ nx q
      simp only [check.side.Side.meet_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, q⟩
  · rw [hi, mul_comm, sum_blocks]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single m (fun j hj ne => if_neg (by rw [block_mod k (mem_range.1 hj)]; tauto)) (fun c => absurd (mem_range.2 hm) c),
      block_mod k hm, block_div k hm]
    simp

/-- The sum that meet_run adds. -/
abbrev met (Z : Sided ρ) (before far run first m : ℕ) : Ten ρ := ∑ r ∈ range run, ∑ k ∈ range before,
  if k * far + m * run + r < Z.rows.groups.length ∧ first + r < Z.rows.groups.length then product Z (k * far + m * run + r) (first + r) else 0
theorem meet_run_spec (h : IsSide I P me test x Z) {W : ℕ} (hw : Wide Z W) (first b before far run : Usize) (sums : Slice S) (p : G)
    {e : ℕ → Ten ρ} (hs : Are I.sum sums.val b.val e) (hp : Spare I p W) (hb : 1 ≤ b.val ∧ b.val ≤ 8) (h1 : before.val ≤ 8)
    (h2 : far.val < 2 ^ 40) (h3 : run.val < 2 ^ 40) (h4 : first.val < 2 ^ 50) :
    check.side.Side.meet_run C x first (b, before, far, run) sums p ⦃ x' s' p' => IsSide I P me test x' Z ∧ Spare I p' W ∧
      Are I.sum s'.val b.val fun m => e m + met Z before.val far.val run.val first.val m ⦄ := by
  have := w64 C
  have := Calls.wide
  unfold check.side.Side.meet_run check.side.Side.meet_run_loop
  dsimp only
  refine index_loop _ (fun n (z : check.side.Side Self L T S G U R (UScalar ty) × Slice S × G) => IsSide I P me test z.1 Z ∧ Spare I z.2.2 W ∧
    Are I.sum z.2.1.val b.val fun m => e m + ∑ r ∈ range n, ∑ k ∈ range before.val,
      if k * far.val + m * run.val + r < Z.rows.groups.length ∧ first.val + r < Z.rows.groups.length then
        product Z (k * far.val + m * run.val + r) (first.val + r) else 0) _ _ _ _ (by simp) ⟨h, hp, hs.congr fun _ _ => by simp⟩ ?_ ?_
  · rintro r it it' ⟨y, s, p⟩ hr nx ⟨q1, q2, q3⟩
    simp only [check.side.Side.meet_run_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ea⟩
    have hl : (alloc.vec.Vec.len y.rows.left).val = Z.rows.groups.length := by simpa using (lefts q1).1
    split
    · have lt : a.val < Z.rows.groups.length := by scalar_tac
      step as ⟨a', ea'⟩
      refine spec_bind (meet_spec C q1 hw a' r b before far run s p (by omega) q3 q2 hb h1 h2 h3 (by omega)) fun ⟨y', s', p'⟩ ⟨u1, u2, u3⟩ =>
        (spec_ok _).2 ⟨_, rfl, u1, u2, u3.congr fun m _ => ?_⟩
      rw [sum_range_succ, add_assoc, ea']
      simp only [show first.val + r.val < Z.rows.groups.length by omega, and_true]
    · refine (spec_ok _).2 ⟨_, rfl, q1, q2, q3.congr fun j _ => ?_⟩
      rw [sum_range_succ, sum_eq_zero (s := range before.val) fun _ _ => if_neg fun c => ‹¬ _› (by have := c.2; scalar_tac), add_zero]
  · rintro it it' ⟨m, s, p⟩ nx q
    simp only [check.side.Side.meet_run_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q⟩

theorem carry_spec (h : IsSide I P me test x Z) (early : Usize) (sums outer : Slice S) {b : ℕ} {e f : ℕ → Ten ρ}
    (hs : Are I.sum sums.val b e) (ho : Are I.sum outer.val b f) (he : early.val < Z.first.length) :
    check.side.Side.carry C x early sums outer ⦃ x' s' o' => IsSide I P me test x' Z ∧ Are I.sum s'.val b (fun _ => 0) ∧
      Are I.sum o'.val b fun m => f m + Z.first.getD early.val 0 • e m ⦄ := by
  unfold check.side.Side.carry check.side.Side.carry_loop
  have hl : (Slice.len sums).val = b := by simpa using hs.1
  refine index_loop _ (fun n (z : check.side.Side Self L T S G U R (UScalar ty) × Slice S × Slice S) => IsSide I P me test z.1 Z ∧
    Are I.sum z.2.1.val b (fun m => if m < n then 0 else e m) ∧
    Are I.sum z.2.2.val b fun m => if m < n then f m + Z.first.getD early.val 0 • e m else f m) _ _ _ _ (by simp)
    ⟨h, hs.congr fun _ _ => by simp, ho.congr fun _ _ => by simp⟩ ?_ ?_
  · rintro m it it' ⟨y, s, o⟩ hm nx ⟨q1, q2, q3⟩
    simp only [check.side.Side.carry_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hl] at hm
    refine spec_bind (q2.lend hm) fun ⟨t, back⟩ ⟨h1, b1⟩ => spec_bind (K.take _ _ h1) fun ⟨part, t1⟩ ⟨h2, h3⟩ =>
      spec_bind (q3.lend hm) fun ⟨t2, back'⟩ ⟨h4, b2⟩ => spec_bind ((Are.of_forall q1.first 0).at he) fun t3 h5 =>
      spec_bind (K.add_scaled_by _ _ _ _ _ _ _ h4 h5 h2 q1.room) fun ⟨t4, r⟩ ⟨h6, h7⟩ => spec_bind (wiped K.wipes.2.1 part) fun _ _ =>
      (spec_ok _).2 ⟨_, rfl, with_room q1 h7, ?_, ?_⟩
    · dsimp only
      rw [b1]
      exact q2.set _ (by simpa using h3) fun j _ ne => by by_cases j < m.val <;> simp [*] <;> omega
    · dsimp only
      rw [b2]
      exact q3.set _ (by simpa using h6) fun j _ ne => if_congr (by omega) rfl rfl
  · rintro it it' ⟨y, s, o⟩ nx ⟨q1, q2, q3⟩
    simp only [check.side.Side.carry_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hl] at q2 q3
    exact (spec_ok _).2 ⟨_, rfl, q1, q2.congr fun m hm => if_pos hm, q3.congr fun m hm => if_pos hm⟩

end Refine.LargeEngine.Sides
