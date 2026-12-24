import Refine.SeedEngineFirm.Proof.Party.Places
import Refine.SeedEngineFirm.Proof.Party.Lists
import Refine.SeedEngineFirm.Proof.Party.Words
import Refine.SeedEngine.Proof.Run.Take
/-! # Firm parties: tails of replies and levels -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {r : run.Run} {x : Member} {P : Plan} {s : run.firm.State}

/-- As Ends, where a refusal that changes the phase keeps the whole state. -/
def Took (ph : run.firm.Phase) (o : core.result.Result Unit Abort) (r : run.Run) (a : Member.Move Unit) : Prop :=
  Ends Done o r a ∧ (a.2.phase ≠ ph → Acts r a.2)
theorem Took.of {ph o} {a : Member.Move Unit} (M : Matches Done o a.1) (R : Acts r a.2) : Took ph o r a := by
  obtain ⟨e, y⟩ := a
  refine ⟨?_, fun _ => R⟩
  cases o <;> cases e <;> simp only [Matches] at M
  exacts [⟨trivial, R⟩, ⟨M, R.remains⟩]

theorem tally_rings (F : FirmOk P) {c : ℕ} (hc : c < (tallies P).length) : TallyRings (ringsOf P c) := by
  have C := F.tallies.2 (tallies P)[c]! (by rw [getElem!_pos (tallies P) _ hc]; exact List.getElem_mem hc)
  have nd : (ringsOf P c).Nodup := C.rings.2.nodup (by simp)
  have b := F.rings.1
  by_cases z : firmBits P = 0
  · refine ⟨1#usize, by simp, by simp, nd, fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have T := test_in F hc hi
    rw [ring_at hi]
    rcases test_ring F T with h | h | h | ⟨u, h⟩
    iterate 3 simp [h]
    have := (wide_bits F T h).2.1; omega
  · have v := word_val (n := firmBits P) (by omega)
    exact ⟨Build.word (firmBits P), by omega, by omega, nd, fun a ha => by
      have := C.rings.2.subset ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      exact this⟩
theorem commit_lt {n c : ℕ} (e : commitIn P n = some c) : c < (tallies P).length := by
  simpa using (List.mem_filter.1 (List.mem_of_getLast? e)).1
theorem reveal_lt {n c : ℕ} (e : revealIn P n = some c) : c < (tallies P).length := by
  unfold revealIn at e
  split at e
  · cases e
  · exact commit_lt e

theorem tallied_spec (B : Below) (W : Words64) (F : FirmOk x.plan) (R : Acts r x) (c : Usize) (hc : c.val < (tallies x.plan).length)
    (list : Slice U8) : run.firm.Run.tallied r c list ⦃ o r' =>
      Matches Done o (x.tallied c.val (bytes list.val)).1 ∧ Acts r' (x.tallied c.val (bytes list.val)).2 ⦄ := by
  unfold run.firm.Run.tallied
  rw [R.fixed.1]
  step with (B.loads W _ F.laid).1 c hc as ⟨v, hv⟩
  step with take_list_spec B W R v.deref list (by rw [deref_val, hv]; exact tally_rings F hc) as ⟨b, r1, hb, R1⟩
  obtain ⟨⟨s, e, S⟩, -⟩ := R1.firm
  obtain ⟨l, el, hl⟩ := tallies_eq B x.plan
  have p1 : r1.plan = x.plan := R1.fixed.1
  have um := umax W
  have lt := F.laid.tallies.1
  have := cap_eq
  have lp : s.passed.val = x.passed := S.logs.2.2
  have pc := R.logs.2.2.2.2.2.2.1
  simp only [p1, el, bind_tc_ok]
  step as ⟨T, _⟩
  simp only [holds_eq, state_mut_eq e, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun u => u.val = x.passed ++ List.replicate (c.val + 1 - x.passed.length) false) ?_ fun u hu => ?_
  · split <;> rename_i q
    · have q : x.passed.length ≤ c.val := by simpa [nums, lp] using q
      step as ⟨j, hj⟩
      step as ⟨u, hu⟩
      rw [hu, lp, hj, List.resize, if_pos (by omega), List.take_of_length_le (by omega)]
    · have q : c.val < x.passed.length := by simpa [nums, lp] using q
      simp [lp, show c.val + 1 - x.passed.length = 0 by omega]
  have lu : c.val < u.val.length := by simp [hu]; omega
  step as ⟨_, back, _, eb⟩
  rw [deref_val, hv] at hb
  have turn (ph : run.firm.Phase) (z : Bool) (j : ph = .Joining → x.phase = .Joining) := R1.turn e (ph := ph) (a := back z) .none S.works
    R.logs.2.2.2.2.2.2.2 (show (back z).val = (x.passed ++ List.replicate (c.val + 1 - x.passed.length) false).set c.val z by simp [eb, hu])
    (by simp; omega) j
  have pn : s.pending = none := by have := S.tally; generalize s.pending = p at this; cases this; rfl
  simp only [Member.tallied]
  cases b
  · have n : ¬ x.Passes (ringsOf x.plan c.val) (bytes list.val) := by simpa using hb
    simpa [n, Matches, pn] using turn .Closed false nofun
  · have n : x.Passes (ringsOf x.plan c.val) (bytes list.val) := hb.1 rfl
    cases q : x.plan.run
    · simpa [n, q, Matches, pn] using turn .Locked true nofun
    · simpa [n, q, Matches, pn, S.fixed.2.1] using turn x.phase true id

theorem root_keeps (b : Bytes) : (x.takeRoot b).2 = { x with tally := (x.takeRoot b).2.tally } := by
  unfold Member.takeRoot; split; split; all_goals rfl

theorem take_tail_spec (B : Below) (W : Words64) (F : FirmOk x.plan) (R : Acts r x) (n : Usize) (b : Slice U8) :
    run.firm.Run.take_tail r n b ⦃ o r' => Took x.phase o r' (x.takeTail n.val (bytes b.val)) ⦄ := by
  have rest {r : run.Run} {y : Member} (p : y.plan = x.plan) (R : Acts r y) : ∃ o, program.firm.Plan.reveal_in r.plan n = ok o ∧
      (o = none → Took x.phase (.Ok ()) r ((revealIn x.plan n.val).elim (.ok (), y) (y.tallied · (bytes b.val)))) ∧
      ∀ c, o = some c → run.firm.Run.tallied r c b ⦃ o r' => Took x.phase o r'
        ((revealIn x.plan n.val).elim (.ok (), y) (y.tallied · (bytes b.val))) ⦄ := by
    obtain ⟨o, e, ho⟩ := spec_imp_exists ((B.reads y.plan).2.2.2.2.2 n).2.2.2.1
    refine ⟨o, R.fixed.1 ▸ e, ?_, ?_⟩ <;> rw [← p, ← ho]
    · rintro rfl; exact .of trivial R
    · rintro c rfl; exact spec_mono (tallied_spec B W (p ▸ F) R c (reveal_lt ho.symm) b) fun _ h => .of h.1 h.2
  unfold run.firm.Run.take_tail
  obtain ⟨o, eo, ho⟩ := spec_imp_exists ((B.reads x.plan).2.2.2.2.2 n).2.2.1
  rw [← R.fixed.1] at eo
  simp only [eo, bind_tc_ok, Member.takeTail, ← ho, core.option.Option.is_some, Option.isSome_map]
  by_cases q : o.isSome <;> simp only [q, if_true, Bool.false_eq_true, if_false]
  swap
  · obtain ⟨o1, e1, h1, h2⟩ := rest rfl R
    rw [if_neg (by simp), e1, bind_tc_ok]
    cases o1
    exacts [(spec_ok _).2 (h1 rfl), h2 _ rfl]
  step with take_root_spec R as ⟨e, r1, E⟩
  have k := root_keeps (x := x) (bytes b.val)
  generalize x.takeRoot (bytes b.val) = a at *
  obtain ⟨e', y⟩ := a
  cases e <;> cases e' <;> simp only [Ends] at E
  · obtain ⟨o1, e1, h1, h2⟩ := rest (y := y) (by simp only at k; rw [k]) E.2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, e1]
    rw [if_neg (by simp)]
    cases o1
    exacts [(spec_ok _).2 (h1 rfl), h2 _ rfl]
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
    rw [if_pos nofun]
    exact ⟨E, fun c => absurd (by simp only at k; rw [k]) c⟩

theorem fold_all_spec (B : Below) (W : Words64) (F : FirmOk x.plan) (R : Acts r x) (e : r.firm = some s) (n : Usize) (hn : n.val = x.done)
    {a} (g : x.fold n.val = .ok a) : run.firm.fold_all s x.plan r.store n r.without ⦃ b u => b = a.1 ∧ u = { s with spreads := u.spreads } ∧
      List.Forall₂ (IsWork x.plan) u.spreads.val a.2 ∧ a.2.length = x.works.length ⦄ := by
  have S := R.state e
  have lw := S.works.length_eq
  unfold Member.fold at g
  generalize ef : (fun (a : Bool × List Work) (u : Work) => _) = f at g
  have stuck (l : List Work) (d : List Work) {a} (g : l.foldlM f (false, d) = .ok a) : a = (false, d ++ l) := by
    induction l generalizing d with
    | nil => rw [List.foldlM_nil, halts_pure] at g; simp [← g]
    | cons u l ih =>
      rw [List.foldlM_cons, ← ef] at g
      simp only [Bool.false_eq_true, if_false, pure_bind] at g
      rw [ih _ (ef ▸ g), List.append_assoc, List.singleton_append]
  unfold run.firm.fold_all run.firm.fold_all_loop
  refine span_loop stepsSize _ (fun k (u : run.firm.State) => u = { s with spreads := u.spreads } ∧ ∃ d, d.length = k ∧
    List.Forall₂ (IsWork x.plan) u.spreads.val (d ++ x.works.drop k) ∧ (x.works.drop k).foldlM f (true, d) = .ok a) _ _ _ _
    ⟨rfl, [], rfl, S.works, g⟩ ?_ ?_
  · rintro i it it' u - hi nx ⟨e1, d, ld, h, g⟩
    have hi : i.val < x.works.length := by simpa [lw] using hi
    rw [List.drop_eq_getElem_cons hi] at h g
    rw [List.foldlM_cons] at g
    obtain ⟨c, g1, g⟩ := halts_bind.1 g
    have lu : i.val < u.spreads.val.length := by rw [h.length_eq]; simp; omega
    have iw := List.forall₂_iff_get.1 h |>.2 i.val lu (h.length_eq ▸ lu)
    simp only [List.get_eq_getElem, List.getElem_append_right ld.le, ld, Nat.sub_self, List.getElem_cons_zero] at iw
    obtain ⟨⟨c', j, sp⟩, e0, q⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec u.spreads i lu)
    rw [← q] at iw
    generalize x.works[i.val] = w at *
    obtain ⟨w1, w2, hc, hj, H⟩ := iw
    dsimp only at w1 w2 H
    obtain ⟨_, e2, e3, e4⟩ := test_read B c' j (w1 ▸ hc) (w1 ▸ w2 ▸ hj)
    have T := test_in F hc hj
    rw [← ef] at g1
    simp only [if_true, ← w1, ← w2] at g1 T H
    simp only [run.firm.fold_all_loop.body, run.firm.fold_one, nx, alloc.vec.Vec.index_slice_index, e0, e2, e3, e4, bind_tc_ok,
      Std.uncurry_apply_pair, bind_assoc_eq]
    generalize et : testAt x.plan c'.val j.val = t at *
    have ll : t.levels.val.length = t.blocks.val.length := by rcases T.rules with q | q | q | ⟨-, q⟩ <;> exact q.levels.1
    obtain ⟨n1, g1⟩ := need_bind.1 g1
    step as ⟨l, hl⟩
    split <;> rename_i q1
    · rw [if_neg (by simp [nums] at q1; omega), halts_pure] at g1
      subst g1
      simp only [bind_tc_ok, Std.uncurry_apply_pair, if_true, spec_ok]
      exact .inl ⟨_, rfl, e1, d ++ [w], by simp [ld], by simpa using h, g⟩
    have q1 : n.val - t.weighed.val ≤ t.levels.val.length := by simp [nums] at q1; omega
    rw [if_pos q1] at g1
    obtain ⟨n2, g1⟩ := need_bind.1 g1
    obtain ⟨b, g2, g1⟩ := draws_bind.1 g1
    obtain rfl := halts_pure.1 g1
    have cf : (UScalar.cast_fromBool .Usize false).val = 0 := by rw [UScalar.cast_fromBool_val_eq]; rfl
    unfold rule.LEVEL_COINS
    step as ⟨_, _⟩
    step as ⟨z, hz⟩
    simp only [hz, lift, bind_tc_ok]
    step as ⟨v, hv⟩
    have hv : v.val = n.val := by simpa [cf] using hv
    have ev : u.views = s.views := by rw [e1]
    rw [ev]
    step with view_at R e v (by omega) as ⟨y, hy⟩
    step with coins_spec as ⟨st, hs⟩
    rw [hy, hv] at hs
    obtain ⟨⟨o, back⟩, e5, q5, eb⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec u.spreads i lu)
    simp only [alloc.vec.Vec.index_mut_slice_index, e5, q5, ← q, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨l1, hl1⟩
    step as ⟨l2, hl2⟩
    have lv : l2.val = w.level := by omega
    refine spec_bind (fold_spec B W F T R.store l2 (lv ▸ H) (by omega) (lv ▸ n2.2.1) (lv ▸ n2.2.2) hs (lv ▸ g2)) ?_
    rintro ⟨o', sp', _⟩ ⟨f1, f2⟩
    simp only [Std.uncurry_apply_pair, bind_tc_ok]
    have new : List.Forall₂ (IsWork x.plan) (back (c', j, sp')).val
        ((d ++ [b.elim w fun σ => { w with level := w.level + 1, claims := σ }]) ++ x.works.drop (i.val + 1)) := by
      have one : IsWork x.plan (c', j, sp') (b.elim w fun σ => { w with level := w.level + 1, claims := σ }) := by
        cases b with
        | none => exact ⟨w1, w2, hc, hj, by simp only [Option.elim] at f2 ⊢; rw [f2, ← w1, ← w2, et]; exact H⟩
        | some σ => exact ⟨w1, w2, hc, hj, by simp only [Option.elim] at f2 ⊢; rw [← w1, ← w2, et, ← lv]; exact f2⟩
      obtain ⟨h1, h2⟩ := List.forall₂_take_append _ _ _ h, List.forall₂_drop_append _ _ _ h
      rw [ld] at h1 h2
      rw [List.drop_eq_getElem_cons lu, List.forall₂_cons] at h2
      rw [eb, alloc.vec.Vec.set_val_eq, List.set_eq_take_append_cons_drop, if_pos lu, List.append_assoc]
      exact List.rel_append h1 (.cons one h2.2)
    cases b with
    | some σ =>
      simp only [f1, Option.isSome_some, if_true, spec_ok]
      exact .inl ⟨_, rfl, by rw [e1], _, by simp [ld], new, by simpa [w1, w2] using g⟩
    | none =>
      simp only [f1, Option.isSome_none, Bool.false_eq_true, if_false, spec_ok]
      obtain rfl := stuck _ _ g
      exact .inr ⟨_, rfl, rfl, by rw [e1], new, by simp [ld]; omega⟩
  · rintro it it' u nx ⟨e1, d, ld, h, g⟩
    have ek : max (0#usize).val s.spreads.len.val = x.works.length := by simp [lw]
    rw [ek, List.drop_length] at h g
    rw [List.foldlM_nil, halts_pure] at g
    subst g
    simp only [run.firm.fold_all_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, e1, by simpa using h, by rw [ld, ek]⟩

end Refine.SeedEngineFirm.Proof
