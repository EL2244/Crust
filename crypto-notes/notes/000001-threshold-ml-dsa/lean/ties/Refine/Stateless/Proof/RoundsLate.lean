import Refine.Stateless.Proof.RoundsFrame
/-! # The rounds from the verdicts on, as equations -/
noncomputable section
namespace Refine.Stateless.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless

theorem eq_of_spec {α : Type} {x : Result α} {a : α} (h : x ⦃ y => y = a ⦄) : x = ok a := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists h; exact e
theorem at_eq {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize a i = ok a.val[i.val]! := by
  have : a.val.length = N.val := a.property
  refine eq_of_spec ?_
  step as ⟨x, e⟩
  rw [e, getElem!_pos]
theorem add_eq (hw : Words64) (x c : Usize) (hx : x.val < 2 ^ 32) (hc : c.val < 16) :
    ∃ z : Usize, x + c = ok z ∧ z.val = x.val + c.val := by
  have : 2 ^ 62 ≤ Usize.max := by
    unfold Words64 at hw
    simp only [Usize.max, Usize.numBits, UScalarTy.numBits, hw]
    norm_num
  obtain ⟨z, e, h⟩ := spec_imp_exists (Usize.add_spec (x := x) (y := c) (by scalar_tac))
  exact ⟨z, e, by scalar_tac⟩
theorem other_eq (r : party.Run) : party.Run.other r =
    ok (if r.role = .First then (r.parties.val[2]!, 2#usize) else (r.parties.val[1]!, 1#usize)) := by
  unfold party.Run.other
  rw [role_eq]
  by_cases h : r.role = .First <;> simp [h, at_eq]
theorem attempts_eq (s : link.Session) : (listing s).attempts = decide (s.kind = .Attempts) := by
  cases h : s.kind <;> simp [listing, h]
theorem asserted (j : Usize) (hj : j.val < 3) : massert (j < 3#usize) = ok () := by simp [massert]; scalar_tac
theorem mut_eq {T : Type} [Inhabited T] (a : Std.Array T 3#usize) (j : Usize) (hj : j.val < 3) :
    Array.index_mut_usize a j = ok (a.val[j.val]!, a.set j) := by
  have la : a.val.length = 3 := a.property
  obtain ⟨⟨v, back⟩, e, ev, eb⟩ := spec_imp_exists (Array.index_mut_usize_spec a j (by scalar_tac))
  obtain rfl : back = a.set j := eb
  rw [e, show v = _ from ev, getElem!_pos]
theorem update_eq {T : Type} (a : Std.Array T 3#usize) (j : Usize) (x : T) (hj : j.val < 3) : Array.update a j x = ok (a.set j x) :=
  eq_of_spec (Array.update_spec a j x (by scalar_tac))

variable [nunatak_stateless.Ext] {k : keys.Keys}
theorem done (r : party.Run) (d) (h : r.done = true) : party.Run.step r k d = ok (.Err .Order, r) := by
  unfold party.Run.step; simp [h]
theorem shut (r : party.Run) (d a) (h : r.done = false) (e : party.Run.open_delivery r k d = ok (.Err a)) :
    party.Run.step r k d = ok (.Err a, r) := by
  unfold party.Run.step; simp [h, e, branch_err, try_err]
omit [nunatak_stateless.Ext] in
/-- The tests on the round, from round E + 1 on. -/
theorem ladder (hw : Words64) (r : party.Run) (hx : r.exchanges.val < 2 ^ 32) :
    ∃ i : Fin 7 → Usize, (∀ j, (i j).val = r.exchanges.val + j) ∧ r.exchanges + 1#usize = ok (i 1) ∧
      r.exchanges + 2#usize = ok (i 2) ∧ r.exchanges + 3#usize = ok (i 3) ∧ r.exchanges + 4#usize = ok (i 4) ∧
      r.exchanges + 5#usize = ok (i 5) ∧ r.exchanges + 6#usize = ok (i 6) := by
  obtain ⟨a1, e1, h1⟩ := add_eq hw _ 1#usize hx (by simp)
  obtain ⟨a2, e2, h2⟩ := add_eq hw _ 2#usize hx (by simp)
  obtain ⟨a3, e3, h3⟩ := add_eq hw _ 3#usize hx (by simp)
  obtain ⟨a4, e4, h4⟩ := add_eq hw _ 4#usize hx (by simp)
  obtain ⟨a5, e5, h5⟩ := add_eq hw _ 5#usize hx (by simp)
  obtain ⟨a6, e6, h6⟩ := add_eq hw _ 6#usize hx (by simp)
  refine ⟨![r.exchanges, a1, a2, a3, a4, a5, a6], fun j => ?_, e1, e2, e3, e4, e5, e6⟩
  fin_cases j <;> simp_all
theorem late (hw : Words64) (r : party.Run) (p : Std.Array (alloc.vec.Vec U8) 3#usize) (v) (ha : (listing r.session).attempts = true)
    (hx : r.exchanges.val < 2 ^ 32) :
    let none₃ : Std.Array (alloc.vec.Vec U8) 3#usize := .make 3#usize [.new U8, .new U8, .new U8]
    (r.role = .First → r.round.val = r.exchanges.val + 4 → party.Run.evaluator_round r k p v = do
      let (y, r') ← party.Run.step_seven r k (p.val[2]!).deref
      ok (match y with
        | .Ok m => .Ok (.make 3#usize [.new U8, .new U8, m], .make 3#usize [false, false, true]) | .Err a => .Err a, r')) ∧
    (r.role = .Second → r.round.val = r.exchanges.val + 5 → party.Run.evaluator_round r k p v = do
      let (y, r') ← party.Run.step_eight r k (p.val[1]!).deref
      ok (match y with
        | .Ok m => (.Ok (.make 3#usize [.new U8, m, .new U8], .make 3#usize [false, true, false]), { r' with done := true })
        | .Err a => (.Err a, r'))) ∧
    (r.role = .First → r.round.val = r.exchanges.val + 6 → party.Run.evaluator_round r k p v = do
      let (y, r') ← party.Run.step_nine r k (p.val[2]!).deref
      ok (match y with
        | .Ok _ => (.Ok (none₃, .make 3#usize [false, false, false]), { r' with done := true }) | .Err a => (.Err a, r'))) ∧
    (r.role = .Second ∧ r.round.val = r.exchanges.val + 4 ∨ r.role = .First ∧ r.round.val = r.exchanges.val + 5 →
      party.Run.evaluator_round r k p v = ok (.Ok (none₃, .make 3#usize [false, false, false]), r)) := by
  obtain ⟨i, hi, e1, e2, e3, e4, e5, e6⟩ := ladder hw r hx
  rw [attempts_eq] at ha
  have eqs (j : Fin 7) : (r.round = i j) = (r.round.val = r.exchanges.val + j) := by rw [UScalar.eq_equiv, hi]
  have z : (r.round = 0#usize) = (r.round.val = 0) := by rw [UScalar.eq_equiv]; rfl
  have le : (r.round ≤ r.exchanges) = (r.round.val ≤ r.exchanges.val) := by simp
  refine ⟨fun hr h => ?_, fun hr h => ?_, fun hr h => ?_, fun h => ?_⟩
  all_goals unfold party.Run.evaluator_round
  all_goals simp only [other_eq, role_eq, kind_eq, ha, bind_tc_ok, e1, e2, e3, e4, e5, e6, eqs, z, le]
  · simp only [hr, h, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.add_eq_zero_iff, and_false,
      add_le_iff_nonpos_right, nonpos_iff_eq_zero, if_true, if_false, decide_true, decide_false, Std.uncurry_apply_pair,
      bind_tc_ok, reduceCtorEq, Bool.false_eq_true, at_eq p 2#usize (by simp), at_eq p 1#usize (by simp)]
    refine bind_congr fun ⟨y, r'⟩ => ?_
    cases y <;> simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok, asserted 2#usize (by simp),
      asserted 1#usize (by simp), mut_eq _ 2#usize (by simp), mut_eq _ 1#usize (by simp), update_eq _ 2#usize _ (by simp), update_eq _ 1#usize _ (by simp)]
    all_goals rfl
  · simp only [hr, h, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.add_eq_zero_iff, and_false,
      add_le_iff_nonpos_right, nonpos_iff_eq_zero, if_true, if_false, decide_true, decide_false, Std.uncurry_apply_pair,
      bind_tc_ok, reduceCtorEq, Bool.false_eq_true, at_eq p 2#usize (by simp), at_eq p 1#usize (by simp)]
    refine bind_congr fun ⟨y, r'⟩ => ?_
    cases y <;> simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok, asserted 2#usize (by simp),
      asserted 1#usize (by simp), mut_eq _ 2#usize (by simp), mut_eq _ 1#usize (by simp), update_eq _ 2#usize _ (by simp), update_eq _ 1#usize _ (by simp)]
    all_goals rfl
  · simp only [hr, h, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.add_eq_zero_iff, and_false,
      add_le_iff_nonpos_right, nonpos_iff_eq_zero, if_true, if_false, decide_true, decide_false, Std.uncurry_apply_pair,
      bind_tc_ok, reduceCtorEq, Bool.false_eq_true, at_eq p 2#usize (by simp), at_eq p 1#usize (by simp)]
    refine bind_congr fun ⟨y, r'⟩ => ?_
    cases y <;> simp only [Std.uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok, asserted 2#usize (by simp),
      asserted 1#usize (by simp), mut_eq _ 2#usize (by simp), mut_eq _ 1#usize (by simp), update_eq _ 2#usize _ (by simp), update_eq _ 1#usize _ (by simp)]
    all_goals rfl
  · rcases h with ⟨hr, h⟩ | ⟨hr, h⟩ <;> simp only [hr, h, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.add_eq_zero_iff, and_false,
      add_le_iff_nonpos_right, nonpos_iff_eq_zero, if_true, if_false, decide_true, decide_false, Std.uncurry_apply_pair,
      bind_tc_ok, reduceCtorEq, Bool.false_eq_true, at_eq p 2#usize (by simp), at_eq p 1#usize (by simp)] <;> rfl
theorem rounded (hw : Words64) (r : party.Run) (p : Std.Array (alloc.vec.Vec U8) 3#usize) (v h r₁) (hr : r.role ≠ .Dealer)
    (hx : r.exchanges.val < 2 ^ 32) (hn : r.round.val = r.exchanges.val + 3)
    (hu : party.Run.unmask r k (p.val[if r.role = .First then 2 else 1]!).deref = ok (.Ok h, r₁)) :
    party.Run.evaluator_round r k p v = if (listing r.session).attempts then do
        let r₂ ← party.Run.prepare_attempts r₁ k h.deref
        let m ← (if r.role = .First then ok (alloc.vec.Vec.new U8) else party.Run.step_six r₂ k)
        ok (.Ok (.make 3#usize [.new U8, m, .new U8], .make 3#usize [false, r.role ≠ .First, false]), r₂)
      else (do
        let r₂ ← party.Run.record_roundings r₁ h.deref
        ok (.Ok (.make 3#usize [.new U8, .new U8, .new U8], .make 3#usize [false, false, false]), { r₂ with done := true })) := by
  obtain ⟨i, hi, e1, e2, e3, e4, e5, e6⟩ := ladder hw r hx
  have eqs (j : Fin 7) : (r.round = i j) = (r.round.val = r.exchanges.val + j) := by rw [UScalar.eq_equiv, hi]
  have z : (r.round = 0#usize) = (r.round.val = 0) := by rw [UScalar.eq_equiv]; rfl
  have le : (r.round ≤ r.exchanges) = (r.round.val ≤ r.exchanges.val) := by simp
  unfold party.Run.evaluator_round
  rw [attempts_eq]
  simp only [other_eq, role_eq, kind_eq, bind_tc_ok, e1, e2, e3, eqs, z, le]
  by_cases hf : r.role = .First <;> simp only [hf, if_true, if_false] at hu
  all_goals
    simp only [hf, hn, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.add_eq_zero_iff, and_false,
      add_le_iff_nonpos_right, nonpos_iff_eq_zero, if_true, if_false, decide_true, decide_false, Std.uncurry_apply_pair,
      bind_tc_ok, reduceCtorEq, Bool.false_eq_true, at_eq p 2#usize (by simp), at_eq p 1#usize (by simp)]
    erw [hu]
    simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, asserted 1#usize (by simp), mut_eq _ 1#usize (by simp),
      update_eq _ 1#usize _ (by simp)]
    first
      | rfl
      | rw [show (Std.Array.repeat 3#usize false).set 1#usize true = .make 3#usize [false, r.role ≠ .First, false] by
          ext1; simp [hf]]; rfl
theorem waits (hw : Words64) (r : party.Run) (p : Std.Array (alloc.vec.Vec U8) 3#usize) (v) (hx : r.exchanges.val < 2 ^ 32) :
    (r.round.val = r.exchanges.val + 2 → ∀ a r', party.Run.verdicts r k p = ok (.Err a, r') →
      party.Run.evaluator_round r k p v = ok (.Err a, r')) ∧
    (r.round.val = r.exchanges.val + 3 → ∀ y r',
      party.Run.unmask r k (p.val[if r.role = .First then 2 else 1]!).deref = ok (y, r') → Early r r' ∧ r'.done = r.done ∧
      r'.dealer_tags = r.dealer_tags ∧ ∀ a, y = .Err a → party.Run.evaluator_round r k p v = ok (.Err a, r')) := by
  obtain ⟨i, hi, e1, e2, e3, e4, e5, e6⟩ := ladder hw r hx
  have eqs (j : Fin 7) : (r.round = i j) = (r.round.val = r.exchanges.val + j) := by rw [UScalar.eq_equiv, hi]
  have z : (r.round = 0#usize) = (r.round.val = 0) := by rw [UScalar.eq_equiv]; rfl
  have le : (r.round ≤ r.exchanges) = (r.round.val ≤ r.exchanges.val) := by simp
  refine ⟨fun hn a r' hu => ?_, fun hn y r' hu => ?_⟩
  · unfold party.Run.evaluator_round
    simp only [other_eq, role_eq, kind_eq, bind_tc_ok, e1, e2, e3, eqs, z, le]
    by_cases hf : r.role = .First <;> simp only [hf, hn, hu, branch_err, try_err, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.add_eq_zero_iff, and_false,
      add_le_iff_nonpos_right, nonpos_iff_eq_zero, if_true, if_false, decide_true, decide_false, Std.uncurry_apply_pair,
      bind_tc_ok, reduceCtorEq, Bool.false_eq_true, at_eq p 2#usize (by simp), at_eq p 1#usize (by simp)]
  · obtain rfl : r' = r := unmask_same _ _ _ _ hu
    refine ⟨early_of rfl, rfl, rfl, ?_⟩
    rintro a rfl
    unfold party.Run.evaluator_round
    simp only [other_eq, role_eq, kind_eq, bind_tc_ok, e1, e2, e3, eqs, z, le]
    by_cases hf : r'.role = .First <;> simp only [hf, if_true, if_false] at hu
    all_goals
      simp only [hf, hn, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.add_eq_zero_iff, and_false,
      add_le_iff_nonpos_right, nonpos_iff_eq_zero, if_true, if_false, decide_true, decide_false, Std.uncurry_apply_pair,
      bind_tc_ok, reduceCtorEq, Bool.false_eq_true, at_eq p 2#usize (by simp), at_eq p 1#usize (by simp)]
      erw [hu]
      simp only [Std.uncurry_apply_pair, branch_err, try_err, bind_tc_ok]

end Refine.Stateless.Round
