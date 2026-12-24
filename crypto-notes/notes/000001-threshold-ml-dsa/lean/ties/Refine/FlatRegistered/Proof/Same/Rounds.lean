-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Abs
import Refine.FlatRegistered.Proof.Own.Loop
import Rust.FlatVerifyRegistered.Funs.Rounds
/-! # The round forms -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Aggregate.Iop.Inner Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_registered
open Aggregate.Flat (cat eqR)
variable [X : Ext] {c : Ctx} {a k k' : ℕ} {tr : Reader} {s : St c} {m : Prop}
variable {cl t : e.E} {y p : L}

omit X in
@[step] theorem add_assign_spec (u v : e.E) :
    e.E.Insts.CoreOpsArithAddAssignE.add_assign u v ⦃ r => toL r = toL u + toL v ⦄ := add_spec u v
omit X in
theorem total_spec {n : ℕ} {q : ℕ → L} (v : Slice e.E) (hv : Pt IsL v.val n q) :
    rounds.total v ⦃ r => toL r = ∑ i ∈ range n, q i ⦄ := by
  unfold rounds.total rounds.total_loop
  refine range_loop _ n (fun i x => toL x = ∑ j ∈ range i, q j) _ _ _ (by simpa using hv.1) (by simp) (by simp [toL_ZERO]) ?_ ?_
  · intro i it it' x hi h hx
    simp only [rounds.total_loop.body, h, bind_tc_ok]
    step with slice_get hv i hi as ⟨u, hu⟩
    step as ⟨z, hz⟩
    exact ⟨z, rfl, by rw [hz, hu, hx, sum_range_succ]⟩
  · intro it x h hx
    simp only [rounds.total_loop.body, h, bind_tc_ok]
    exact ⟨x, rfl, hx⟩
omit X in
theorem horner_spec {n : ℕ} {q : ℕ → L} (v : Slice e.E) (x : e.E) (hv : Pt IsL v.val n q) :
    rounds.horner v x ⦃ r => toL r = ∑ i ∈ range n, q i * toL x ^ i ⦄ := by
  unfold rounds.horner rounds.horner_loop
  have hl : v.len.val = n := by simpa using hv.1
  refine range_loop _ n (fun j z => toL z = ∑ i ∈ range j, q (n - j + i) * toL x ^ i) _ _ _ hl (by simp) (by simp [toL_ZERO]) ?_ ?_
  · intro j it it' z hj h hz
    simp only [rounds.horner_loop.body, h, bind_tc_ok]
    step as ⟨e1, h1⟩
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with slice_get hv i1 (by omega) as ⟨u, hu⟩
    step as ⟨w, hw⟩
    refine ⟨w, rfl, ?_⟩
    rw [hw, h1, hu, hz, sum_range_succ', sum_mul, pow_zero, mul_one, show n - (j.val + 1) + 0 = i1.val by omega]
    refine congrArg (· + _) (sum_congr rfl fun t _ => ?_)
    rw [show n - (j.val + 1) + (t + 1) = n - j.val + t by omega, pow_succ, mul_assoc]
  · intro it z h hz
    simp only [rounds.horner_loop.body, h, bind_tc_ok]
    exact ⟨z, rfl, by simpa using hz⟩
omit X in
theorem array_at {N : Usize} {n : ℕ} {q : ℕ → L} {v : Array e.E N} (h : Pt IsL v.val n q) (i : Usize) (hi : i.val < n) :
    v.index_usize i ⦃ x => toL x = q i.val ⦄ := by
  have hl : i.val < v.val.length := h.1.symm ▸ hi
  step as ⟨x, hx⟩
  exact hx ▸ h.get hl
omit X in
theorem vec_at {n : ℕ} {q : ℕ → L} {v : alloc.vec.Vec e.E} (h : Pt IsL v.val n q) (i : Usize) (hi : i.val < n) :
    v.index_usize i ⦃ x => toL x = q i.val ⦄ := by
  have hl : i.val < v.val.length := h.1.symm ▸ hi
  step as ⟨x, hx⟩
  exact hx ▸ h.get hl
/-- After new words, a coin can be drawn. -/
theorem Rep.coins {n : ℕ} (h : Rep c a cap tr s m) (hk : n ≤ cap) : Rep c a n tr s m := h.mono le_rfl hk

/-- The draw x and the new claim of the code stand for those of a round. -/
abbrev RoundIs (cl : e.E) (x : e.E) (z : L × L) : Prop := IsL x z.2 ∧ IsL cl z.1

theorem plain_spec (h : Rep c a k tr s m) (hc : IsL cl y) (hk : k' + wE ≤ cap) :
    rounds.plain tr cl ⦃ o => Agrees (Rep c a k') m (RoundIs o.2.2) o.1 o.2.1 ((tape c).plain y s) ⦄ := by
  unfold rounds.plain Tape.plain
  refine Agrees.seq (read_es_spec h 2#usize (by decide) (by decide)) ?_ ?_
  · rintro ⟨r, tr1⟩ v q s1 m1 (rfl : r = _) hv h1
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step with array_at hv 0#usize (by decide) as ⟨c0, h0⟩
    step with array_at hv 1#usize (by decide) as ⟨c2, h2⟩
    refine Returns.seq (draw_e_spec (h1.coins hk)) ?_
    rintro ⟨x, tr2⟩ z s2 m2 hx h3
    simp only [uncurry_apply_pair]
    step*
    refine Agrees.pure ⟨hx, ?_⟩ h3
    simp_all [IsL]
  · rintro ⟨r, tr1⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
theorem cubic_spec (h : Rep c a k tr s m) (hc : IsL cl y) (hk : k' + wE ≤ cap) :
    rounds.poly 3#usize tr cl ⦃ o => Agrees (Rep c a k') m (RoundIs o.2.2) o.1 o.2.1 ((tape c).cubic y s) ⦄ := by
  unfold rounds.poly Tape.cubic
  refine Agrees.seq (read_es_spec h 3#usize (by decide) (by decide)) ?_ ?_
  · rintro ⟨r, tr1⟩ v q s1 m1 (rfl : r = _) hv h1
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Returns.seq (draw_e_spec (h1.coins hk)) ?_
    rintro ⟨x, tr2⟩ z s2 m2 hx h3
    simp only [uncurry_apply_pair]
    step as ⟨high, hh⟩
    have hp : Pt IsL high.val 2 fun i => q (1 + i) := by simpa [hh] using hv.drop 1
    step with array_at hv 0#usize (by decide) as ⟨c0, h0⟩
    step with total_spec high hp as ⟨u, hu⟩
    step as ⟨e3, h3'⟩
    step with horner_spec high x hp as ⟨w, hw⟩
    step*
    refine Agrees.pure ⟨hx, ?_⟩ h3
    simp_all [IsL, add_assoc, sum_range_succ, mul_comm]
  · rintro ⟨r, tr1⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
theorem eq_round_spec (D : Usize) (h1 : 1 ≤ D.val) (hD : D.val ≤ 64) (h : Rep c a k tr s m) (ht : IsL t p) (hc : IsL cl y)
    (hk : k' + wE ≤ cap) :
    rounds.eq_round D tr t cl ⦃ o => Agrees (Rep c a k') m (RoundIs o.2.2) o.1 o.2.1 ((tape c).eqRound D.val p y s) ⦄ := by
  unfold rounds.eq_round Tape.eqRound
  refine Agrees.seq (read_es_spec h D h1 hD) ?_ ?_
  · rintro ⟨r, tr1⟩ v q s1 m1 (rfl : r = _) hv h1
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine Returns.seq (draw_e_spec (h1.coins hk)) ?_
    rintro ⟨x, tr2⟩ z s2 m2 (hx : toL x = z) h3
    simp only [uncurry_apply_pair, lift, bind_tc_ok]
    have hp : Pt IsL v.to_slice.val D.val q := by simpa using hv
    step with total_spec _ hp as ⟨u, hu⟩
    step as ⟨e2, h2⟩
    step with horner_spec _ x hp as ⟨w, hw⟩
    step as ⟨e4, h4⟩
    step as ⟨e5, h5⟩
    step as ⟨e6, h6⟩
    refine Agrees.pure ⟨hx, ?_⟩ h3
    rw [IsL, h6, h5, h4, hw, h2, hu, hx, show toL cl = y from hc, show toL t = p from ht, add_assoc, mul_sum _ _ z]
    exact congrArg _ (congrArg _ (sum_congr rfl fun i _ => by ring))
  · rintro ⟨r, tr1⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
theorem eq_diff_spec (h : Rep c a k tr s m) (ht : IsL t p) (hc : IsL cl y) (hk : k' + wE ≤ cap) :
    rounds.eq_diff tr t cl ⦃ o => Agrees (Rep c a k') m (RoundIs o.2.2) o.1 o.2.1 ((tape c).eqDiff p y s) ⦄ := by
  unfold rounds.eq_diff Tape.eqDiff
  refine Agrees.seq (read_es_spec h 2#usize (by decide) (by decide)) ?_ ?_
  · rintro ⟨r, tr1⟩ v q s1 m1 (rfl : r = _) hv h1
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step with array_at hv 0#usize (by decide) as ⟨c0, h0⟩
    step with array_at hv 1#usize (by decide) as ⟨c2, h2⟩
    refine Returns.seq (draw_e_spec (h1.coins hk)) ?_
    rintro ⟨x, tr2⟩ z s2 m2 hx h3
    simp only [uncurry_apply_pair]
    step*
    refine Agrees.pure ⟨hx, ?_⟩ h3
    simp_all [IsL, add_assoc]
  · rintro ⟨r, tr1⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
theorem plains_spec (n : Usize) (h : Rep c a k tr s m) (hc : IsL cl y) (hk : k' + wE ≤ cap) (h0 : n.val = 0 → k' ≤ k) :
    rounds.plains tr n cl ⦃ o => Agrees (Rep c a k') m (fun v z => Pt IsL v.val n.val z.2 ∧ IsL o.2.2 z.1) o.1 o.2.1
      ((tape c).plains n.val y s) ⦄ := by
  unfold rounds.plains rounds.plains_loop Tape.plains
  refine packed_loop (put3 _ _ _) _ n (roundAt fun _ => (tape c).plain) (fun i => along (fun _ => (tape c).plain) ((List.range n.val).drop i))
    (fun i (st : Reader × e.E × alloc.vec.Vec e.E) z s m => Rep c a (if i = 0 then k else k') st.1 s m ∧ IsL st.2.1 z.1 ∧
      Pt IsL st.2.2.val i z.2) (tr, cl, _) (fun i hi z => along_range_drop _ hi z) ?_ ?_ ?_
  · rintro i it it' ⟨tr, cl, v⟩ z s m hi e ⟨h, hc, hv⟩
    simp only [rounds.plains_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine WP.spec_bind (plain_spec h hc hk) ?_
    rintro ⟨r, tr1, cl1⟩ hr
    cases r with
    | Ok x =>
      obtain ⟨o, s', m', e1, ⟨h1, h2⟩, h3⟩ := Agrees.ok.1 hr
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      have : v.val.length < Usize.max := by have := hv.1; scalar_tac
      step as ⟨w, hw⟩
      exact .inl ⟨(tr1, cl1, w), _, s', m', rfl, roundAt_some _ e1, by simpa using h3, h2, hw ▸ hv.push h1⟩
    | Err err =>
      simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, WP.spec_ok]
      exact .inr ⟨_, _, rfl, rfl, roundAt_none _ (Agrees.err.1 hr)⟩
  · rintro it it' ⟨tr, cl, v⟩ z s m e ⟨h, hc, hv⟩
    simp only [rounds.plains_loop.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.drop_of_length_le (by simp)]
    refine Agrees.pure ⟨hv, hc⟩ ?_
    split at h
    · exact h.mono le_rfl (h0 ‹_›)
    · exact h
  · exact ⟨h, hc, Pt.nil⟩

end Refine.FlatRegistered.Code
