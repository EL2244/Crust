import Refine.LargeEngine.Proof.Ordered.Kit
/-! Drawn vectors, dealt runs, planes of values and stages. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Places
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step To Form Star Op Wire)
open large_engine.places (Stage)
open Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Supply

theorem stage_eq (a b : Stage) : places.Stage.Insts.CoreCmpPartialEqStage.eq a b = .ok (decide (a = b)) := by
  unfold places.Stage.Insts.CoreCmpPartialEqStage.eq
  cases a <;> cases b <;> simp [read_discriminant, Stage.read_discriminant, Std.lift, core.cmp.impls.PartialEqUsize.eq]

variable [W : Fact Words64]
theorem drawn_spec (P : Plan) (h : mass P < 2 ^ 35) (r : Usize) :
    places.drawn P r ⦃ x n => nats x.val = drawnOf P r.val ∧ n.val = drawnLanes P r.val ⦄ := by
  have := Build.nodes_le P
  have := counts_le P
  unfold places.drawn places.drawn_loop
  let p (i : ℕ) : Bool := ∃ x, (nodeAt P i).op = .Drawn x ∧ x.pool.val = r.val
  refine index_loop _ (fun k (s : alloc.vec.Vec Usize × Usize) => nats s.1.val = (List.range k).filter p ∧
    s.2.val = (((List.range k).filter p).map fun i => (nodeAt P i).count.val).sum) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' ⟨out, n⟩ hi nx ⟨h1, h2⟩
    have hi : i.val < P.nodes.val.length := by simpa using hi
    dsimp only at h1 h2
    have up := some_le p (fun i => (nodeAt P i).count.val) (show i.val + 1 ≤ _ from hi)
    have len := some_length p i.val
    rw [← h1, nats, List.length_map] at len
    simp only [filter_succ, List.map_append, List.sum_append, ← h2] at up ⊢
    rw [← h1]
    simp only [places.drawn_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, node_ok P i hi]
    by_cases c : p i.val
    · obtain ⟨x, e, e'⟩ := of_decide_eq_true c
      simp only [c, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at up ⊢
      simp only [e, if_pos (UScalar.eq_of_val_eq e')]
      exact spec_bind (push_ok _ _ (by omega)) fun o ho => spec_bind (add_ok _ _ (by omega)) fun m hm =>
        (spec_ok _).2 ⟨_, rfl, by simp [ho, nats], by simp [hm]⟩
    · have c' := of_decide_eq_false (Bool.eq_false_iff.2 c)
      simp only [c, Bool.false_eq_true, if_false, List.append_nil, List.map_nil, List.sum_nil, Nat.add_zero]
      split
      · rename_i x e
        rw [if_neg fun e' => c' ⟨x, e, by rw [e']⟩]
        exact (spec_ok _).2 ⟨_, rfl, rfl, rfl⟩
      all_goals exact (spec_ok _).2 ⟨_, rfl, rfl, rfl⟩
  · rintro it it' ⟨out, n⟩ nx hs
    simp only [places.drawn_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [drawnOf, drawnLanes] using hs⟩
theorem dealt_by_spec (P : Plan) (hP : Formed P) (i j : Usize) (hi : i.val < P.nodes.val.length) (hj : j.val < P.terms.n.val) :
    places.dealt_by P i j ⦃ x => runsOf x = dealtBy P i.val j.val ⦄ := by
  have n := (hP.nodes i.val hi).2.2.2
  have c := Build.count_le P i.val
  have := hP.mass
  have := sizes hP.terms
  unfold places.dealt_by dealtBy
  simp only [node_ok P i hi, bind_tc_ok]
  generalize nodeAt P i.val = N at *
  obtain ⟨ρ, count, shape, op, ready⟩ := N
  cases op
  case Chosen run =>
    have hr : 0 < run.val := n.2.2.2.1
    dsimp only at c ⊢
    refine spec_bind (ceil_ok _ _ hr) fun m hm => ?_
    unfold places.dealt_by_loop
    let p (k : ℕ) : Bool := Deals P.terms run.val (k * run.val) j.val
    refine index_loop _ (fun k (s : alloc.vec.Vec (Usize × Usize) × Usize) =>
      s.1.val.map pairOf = ((List.range k).filter p).map (fun k => (k * run.val, min run.val (count.val - k * run.val))) ∧
      s.2.val = (((List.range k).filter p).map fun k => min run.val (count.val - k * run.val)).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro k it it' ⟨out, n⟩ hk nx ⟨h1, h2⟩
      dsimp only at h1 h2
      have lt := lt_upTo hr (hm ▸ hk)
      have le := Nat.le_mul_of_pos_right k.val hr
      have up := (some_le p (fun k => min run.val (count.val - k * run.val)) (le_refl (k.val + 1))).trans ((runs_sum _ _ _).le.trans (min_le_right ..))
      have len := (congrArg List.length h1).trans_le ((List.length_map _).trans_le (some_length p k.val))
      rw [List.length_map] at len
      simp only [filter_succ, List.map_append, List.sum_append, ← h1, ← h2] at up ⊢
      simp only [places.dealt_by_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      obtain ⟨a, ea, ha⟩ := spec_imp_exists (mul_ok k run (by omega))
      obtain ⟨b, eb, hb⟩ := spec_imp_exists (sub_ok count a (by omega))
      obtain ⟨d, ed, hd⟩ := spec_imp_exists (min_ok run b)
      simp only [ea, eb, ed, bind_tc_ok]
      refine spec_bind (deals_spec _ _ _ _ hP.terms (by omega) (by omega)) fun e he => ?_
      replace he : e = true ↔ p k.val = true := by rw [he, ha]; exact decide_eq_true_iff.symm
      by_cases c : p k.val
      · simp only [c, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at up ⊢
        rw [if_pos (he.2 c)]
        exact spec_bind (push_ok _ _ (by omega)) fun o ho => spec_bind (add_ok _ _ (by omega)) fun m hm =>
          (spec_ok _).2 ⟨_, rfl, by simp [ho, pairOf, ha, hb, hd], by simp [hm, ha, hb, hd]⟩
      · rw [if_neg (mt he.1 c)]
        exact (spec_ok _).2 ⟨_, rfl, by simp [c], by simp [c]⟩
    · rintro it it' ⟨out, n⟩ nx ⟨h1, h2⟩
      simp only [places.dealt_by_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [runsOf, h1, h2, hm, List.map_map]; rfl
  all_goals simp [runsOf]
theorem sent_spec (P : Plan) (h : Valid P.terms) (s : Step) : places.sent P s ⦃ x => x.val = sentPlanes P s ⦄ := by
  unfold places.sent sentPlanes
  rcases s.kind with _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;>
    first | exact Terms.values_spec _ _ h | exact Ring.lanes_spec _ | simp
theorem held_spec (s : Step) : places.held s ⦃ x => x.val = heldPlanes s ⦄ := by
  unfold places.held heldPlanes
  rcases s.kind with _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> first | exact Ring.lanes_spec _ | simp
theorem stage_spec (P : Plan) (hP : Formed P) (r : Usize) (hr : r.val < 2 ^ 62) : places.stage P r ⦃ x => x = stage P r.val ⦄ := by
  have := Build.last_le P
  have := hP.mass
  unfold places.stage stage
  refine spec_bind (add_ok _ _ (by simp; omega)) fun n hn => spec_bind (Plan.rounds_spec P hP) fun e he => ?_
  simp only [UScalar.eq_equiv, UScalar.lt_equiv, UScalar.le_equiv, UScalar.ofNatCore_val_eq, he] at hn ⊢
  split
  · simp
  by_cases c : r.val ≤ P.last.val
  · simp [c, hn, Nat.lt_succ_iff]
  rw [if_neg (by omega), if_neg c, hn]
  split
  · simp
  refine spec_bind (add_ok _ _ (by simp; omega)) fun a ha => ?_
  simp only [UScalar.ofNatCore_val_eq] at ha
  rw [ha]
  split
  · refine spec_bind (sub_ok _ _ (by omega)) fun b hb => spec_bind (sub_ok _ _ (by simp; omega)) fun d hd => (spec_ok _).2 ?_
    rw [Build.word_eq (x := d) (n := r.val - P.last.val - 2) (by simp at hd; omega)]
  split
  · refine spec_bind (sub_ok _ _ (by omega)) fun b hb => ?_
    rw [he] at hb
    rw [← hb]
    have : b.val < 4 := by omega
    step as ⟨x, hx⟩
    rw [hx, List.getD_eq_getElem _ _ (by simpa)]; rfl
  · simp

end Refine.LargeEngine.Proof.Places
