import Refine.LargeEngine.Proof.Side.Stars.Runs
/-! # Folding the whole entries -/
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

theorem add_blocks_spec (s : S) (l : Slice T) (w : Slice L) (each r : Usize) (m : R) {n b : ℕ} {e : Ten ρ} {f : ℕ → Ten ρ} {v : ℕ → Chk ρ}
    (hs : I.sum s e) (hl : Are I.ten l.val n f) (hw : Are I.one w.val b v) (hm : I.room m) (hb : b ≤ 8) (he : each.val < 2 ^ 50)
    (hr : r.val < 2 ^ 50) : check.side.add_blocks C s l w (each, r) m ⦃ s' m' =>
      I.sum s' (e + overBlocks n each.val b r.val fun k i => v k • f i) ∧ I.room m' ⦄ := by
  unfold check.side.add_blocks check.side.add_blocks_loop
  simp only [Std.uncurry_apply_pair]
  refine index_loop _ (fun j (y : S × R) => I.sum y.1 (e + overBlocks n each.val j r.val fun k i => v k • f i) ∧ I.room y.2) _ _ _ _ (by simp)
    ⟨by simpa [overBlocks] using hs, hm⟩ ?_ ?_
  · rintro k it it' ⟨s, m⟩ hk nx ⟨p, q⟩
    have hk : k.val < b := by simpa [hw.1] using hk
    have : k.val * each.val ≤ 8 * 2 ^ 50 := Nat.mul_le_mul (by omega) (by omega)
    simp only [check.side.add_blocks_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, overBlocks, sum_range_succ] at p ⊢
    refine spec_bind (mul_ok (by omega)) fun i h0 => spec_bind (add_ok (by omega)) fun i1 h1 => ?_
    simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, hl.1, h1, h0]
    split
    · refine spec_bind (hw.index hk) fun t ht => spec_bind (mul_ok (by omega)) fun i3 h3 => spec_bind (add_ok (by omega)) fun i4 h4 =>
        spec_bind (hl.index (by omega)) fun u hu => spec_bind (Check.add_scaled_by_spec C s t u m _ _ _ p ht hu q) ?_
      rintro ⟨s', m'⟩ ⟨p', q'⟩
      exact (spec_ok _).2 ⟨_, rfl, by rwa [h4, h3, add_assoc] at p', q'⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rwa [add_zero], q⟩
  · rintro it it' ⟨s, m⟩ nx p
    simp only [check.side.add_blocks_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hw.1] using p⟩

theorem fold_list_spec (l : alloc.vec.Vec T) (w : Slice L) (each : Usize) (s : S) (m : R) {n b : ℕ} {f : ℕ → Ten ρ} {v : ℕ → Chk ρ}
    (hs : I.sum s 0) (hl : Are I.ten l.val n f) (hw : Are I.one w.val b v) (hm : I.room m) (hb : b ≤ 8) (he : each.val ≤ n) (hn : n < 2 ^ 50) :
    check.side.fold C l w each s m ⦃ l' s' m' =>
      Are I.ten l'.val each.val (fun r => overBlocks n each.val b r fun k i => v k • f i) ∧ I.sum s' 0 ∧ I.room m' ⦄ := by
  unfold check.side.fold check.side.fold_loop
  let F := fun r => overBlocks n each.val b r fun k i => v k • f i
  refine spec_bind (Pₘ := fun y : alloc.vec.Vec T × S × R => Are I.ten y.1.val n (fun i => if i < each.val then F i else f i) ∧ I.sum y.2.1 0 ∧
    I.room y.2.2) (index_loop _ (fun j (y : alloc.vec.Vec T × S × R) => Are I.ten y.1.val n (fun i => if i < j then F i else f i) ∧
      I.sum y.2.1 0 ∧ I.room y.2.2) _ _ _ _ (by simp) ⟨by simpa using hl, hs, hm⟩ ?_ ?_) ?_
  · rintro r it it' ⟨l, s, m⟩ hr nx ⟨p, q, u⟩
    simp only [check.side.fold_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (add_blocks_spec C s _ w each r m q (by rw [deref_val]; exact p) hw u hb (by omega) (by omega)) ?_
    rintro ⟨s1, m1⟩ ⟨p1, u1⟩
    refine spec_bind (Check.take_spec C s1 _ p1) ?_
    rintro ⟨t, s2⟩ ⟨ht, p2⟩
    refine spec_bind (p.lend_at (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, hback⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, p2, u1⟩
    dsimp only
    rw [hback]
    refine p.set _ ?_ fun j _ ne => by simp only [show j < r.val ↔ j < r.val + 1 by omega]
    rw [if_pos (by omega)]
    rw [zero_add] at ht
    convert ht using 1
    exact sum_congr rfl fun k _ => by simp only [show ¬ k * each.val + r.val < r.val by omega, if_false]
  · rintro it it' ⟨l, s, m⟩ nx p
    simp only [check.side.fold_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p⟩
  · rintro ⟨l, s, m⟩ ⟨p, q, u⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (wipe_from_spec _ K.wipes.2.1 _ _) fun s1 ⟨_, h1⟩ => spec_bind (alloc.vec.Vec.truncate_spec _ _ _) fun l' h2 =>
      (spec_ok _).2 ⟨?_, q, u⟩
    rw [h2, vec_mk_val, h1]
    exact (p.take he).congr fun i hi => if_pos hi

/-- A part of X that is kept apart. -/
abbrev IsExtra (I : Sight ρ L T S G U R) (a : T × Usize × L) (b : Ten ρ × ℕ × Chk ρ) : Prop := I.ten a.1 b.1 ∧ a.2.1.val = b.2.1 ∧ I.one a.2.2 b.2.2
theorem fold_extra_spec (l : alloc.vec.Vec (T × Usize × L)) (w : Slice L) (each : Usize) (s : S) (m : R) {n b : ℕ} {f : ℕ → Ten ρ × ℕ × Chk ρ}
    {v : ℕ → Chk ρ} (hs : I.sum s 0) (hl : Are (IsExtra I) l.val n f) (hw : Are I.one w.val b v) (hm : I.room m) (he : 0 < each.val)
    (hf : ∀ i < n, (f i).2.1 / each.val < b) : check.side.Side.fold_loop C ⟨0#usize, l.len⟩ l m w each s ⦃ l' m' => Are (IsExtra I) l'.val n
      (fun i => (v ((f i).2.1 / each.val) • (f i).1, (f i).2.1 % each.val, (f i).2.2 * v ((f i).2.1 / each.val))) ∧ I.room m' ⦄ := by
  unfold check.side.Side.fold_loop
  let F := fun i => (v ((f i).2.1 / each.val) • (f i).1, (f i).2.1 % each.val, (f i).2.2 * v ((f i).2.1 / each.val))
  refine index_loop _ (fun j (y : alloc.vec.Vec (T × Usize × L) × R × S) => Are (IsExtra I) y.1.val n (fun i => if i < j then F i else f i) ∧
    I.room y.2.1 ∧ I.sum y.2.2 0) _ _ _ _ (by simp) ⟨by simpa using hl, hm, hs⟩ ?_ ?_
  · rintro i it it' ⟨l', m, s⟩ hi nx ⟨p, u, q⟩
    have hi : i.val < n := by simpa [hl.1] using hi
    obtain ⟨⟨t, a, c⟩, at', h1, h2, h3⟩ := spec_imp_exists (p.at hi)
    simp only [lt_irrefl, if_false] at h1 h2 h3
    simp only [check.side.Side.fold_loop.body, nx, at', bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Usize.div_spec _ he.ne') fun k hk => ?_
    rw [h2] at hk
    obtain ⟨t1, at1, h4⟩ := spec_imp_exists (hw.index (i := k) (hk ▸ hf _ hi))
    simp only [at1, bind_tc_ok]
    refine spec_bind (Check.add_scaled_by_spec C s t1 t m _ _ _ q h4 h1 u) ?_
    rintro ⟨s1, m1⟩ ⟨p1, u1⟩
    refine spec_bind (Check.take_spec C s1 _ p1) ?_
    rintro ⟨t4, s2⟩ ⟨h5, p2⟩
    refine spec_bind (Usize.rem_spec _ he.ne') fun i3 h6 => spec_bind (Check.times_spec C c t1 _ _ h3 h4) fun t7 h7 =>
      spec_bind (p.lend_at hi) ?_
    rintro ⟨_, back⟩ ⟨-, hback⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, u1, p2⟩
    dsimp only
    rw [hback]
    refine p.set _ ?_ fun j _ ne => by simp only [show j < i.val ↔ j < i.val + 1 by omega]
    rw [if_pos (by omega)]
    exact ⟨by rwa [zero_add, hk] at h5, by rwa [h2] at h6, by rwa [hk] at h7⟩
  · rintro it it' ⟨l', m, s⟩ nx ⟨p, u, -⟩
    simp only [check.side.Side.fold_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p.congr fun i hi => if_pos (by simpa [hl.1] using hi), u⟩

theorem fold_spec (h : IsSide I P me test x Z) (a : Slice L) {w : List (Chk ρ)} (hw : List.Forall₂ I.one a.val w) (hb : 0 < w.length ∧ w.length ≤ 8)
    (hy : Z.y.length = Z.s.length) (hn : 0 < Z.s.length ∧ Z.s.length < 2 ^ 50) (hx : ∀ y ∈ Z.extra, y.2.1 < Z.s.length) :
    check.side.Side.fold C x a ⦃ x' => IsSide I P me test x' (Z.fold w) ⦄ := by
  have ls := h.s.length_eq
  have lw := hw.length_eq
  have hw := Are.of_forall hw 0
  unfold check.side.Side.fold
  refine spec_bind (up_ok _ _ (by simp; omega)) fun each he => spec_bind (Check.sum_spec C) fun s hs => ?_
  simp only [vec_len_val, Slice.len_val, Slice.length, ls, lw] at he
  have le := upTo_le Z.s.length hb.1
  have pos := upTo_pos hb.1 hn.1
  have all := le_upTo Z.s.length hb.1
  refine spec_bind (fold_list_spec C _ a each s _ hs (Are.of_forall h.s 0) hw h.room hb.2 (by omega) hn.2) ?_
  rintro ⟨v, s1, m1⟩ ⟨p1, q1, u1⟩
  refine spec_bind (fold_list_spec C _ a each s1 _ q1 (Are.of_forall h.y 0) hw u1 hb.2 (by omega) (by omega)) ?_
  rintro ⟨v2, s2, m2⟩ ⟨p2, q2, u2⟩
  refine spec_bind (fold_extra_spec C _ a each s2 _ q2 (Are.of_forall h.extra (0, 0, 0)) hw u2 (by omega) fun i hi => ?_) ?_
  · rw [List.getD_eq_getElem _ _ hi, he]
    exact Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ (hx _ (List.getElem_mem hi)).trans_le all)
  rintro ⟨v3, m3⟩ ⟨p3, u3⟩
  rw [he] at p1 p2 p3
  exact (spec_ok _).2 { h with
    s := p1.forall, y := p2.forall, room := u3
    extra := p3.forall_of (List.length_map _) fun i hi => by
      have hi : i < Z.extra.length := by simpa [Sided.fold] using hi
      simp only [Sided.fold, List.getD_eq_getElem _ _ hi, List.getElem_map] }

end Refine.LargeEngine.Sides.Fold
