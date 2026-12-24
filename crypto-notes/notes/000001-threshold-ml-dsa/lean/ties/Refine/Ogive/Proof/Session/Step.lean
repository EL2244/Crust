import Refine.Ogive.Proof.Session.Flagged
import Refine.Ogive.Proof.Session.Scored
import Refine.Ogive.Proof.Session.Toss
import Refine.Ogive.Proof.Session.Unsealed
/-! # The step on the replies of all places -/
noncomputable section
namespace Refine.Ogive.Sess
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
variable [X : ogive.Ext] {φ : Fns} {y : coordinator.Coordinator} {c : Coordinator} {x : session.Session} {s : Session}

theorem answered_spec (hX : Computes φ) (h : IsDesk y c) (hs : IsSession c.g.τ x s) (h2 : c.g.τ.form ≠ .three)
    (hc : s.called < s.stage.length) (hf : c.free.length ≤ cap) (replies : Slice (alloc.vec.Vec U8)) (sh : Shaped replies 4 1600) :
    session.Session.step_loop ⟨0#usize, 4#usize⟩ x.gid x.pool x.plan x.ctx x.msg x.mu x.d1 x.attempts x.awaits x.coin x.done x.stage
      x.called x.digests x.taken y.g.terms y.g.did y.g.gid y.g.sid y.g.ids y.g.images y.g.a y.g.pk y.g.tr y.g.public y.g.steering
      y.g.sampler y.g.scale y.g.trials y.set y.places y.pools y.free y.named replies (alloc.vec.Vec.new (alloc.vec.Vec U32))
      ⦃ Goes c ((List.range 4).mapM (fun p => must .malformed (unpack20 (owned replies.val)[p]!)) >>= fun parts =>
        pure (s.finish c parts [])) ⦄ := by
  have := usize_big
  have w4 : c.g.τ.width = 4 := by simp [Terms.width, h2]
  generalize hg : (fun p : ℕ => must .malformed (unpack20 (owned replies.val)[p]!)) = f
  unfold session.Session.step_loop
  refine span_loop stepsSize _ (fun k (z : alloc.vec.Vec (alloc.vec.Vec U32)) => ∃ l, (List.range k).mapM f = .ok l ∧ Parts z.val l k)
    _ _ _ _ ⟨[], rfl, rfl, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ps - hi e ⟨l, e1, p1, p2, p3⟩
    have hi : i.val < 4 := hi
    have lp : ps.val.length = i.val := by rw [← p2, ← p1, List.length_map]
    simp only [session.Session.step_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (reply_spec sh i hi) fun t ⟨lt, et⟩ =>
      spec_bind (read_part_spec t.deref (by simp [lt])) fun r hr => ?_
    rw [deref_val, et] at hr
    rcases hr.cases with ⟨a, a', rfl, e3, rfl⟩ | ⟨a, rfl, e3⟩
    · have s1 := unpack20_shape (b := (owned replies.val)[i.val]!) (v := nats a.val) (by revert e3; cases unpack20 _ <;> simp [must])
      simp only [branch_ok, bind_tc_ok]
      refine spec_bind (alloc.vec.Vec.push_spec ps a (by omega)) fun ps' hps => (spec_ok _).2 ?_
      refine .inl ⟨_, rfl, l ++ [nats a.val], ?_, by simp [hps, p1], by simp [p2], fun b hb => ?_⟩
      · rw [mapM_snoc, e1, ← hg]; simp only [step_ok, e3, step_pure]
      · rcases List.mem_append.1 hb with k | k
        · exact p3 b k
        · rw [List.mem_singleton.1 k]; exact s1
    · simp only [branch_err, bind_tc_ok, residual_err]
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [mapM_stop f (k := i.val + 1) (w := why a) (by rw [mapM_snoc, e1, ← hg]; simp only [step_ok, e3, step_err]) hi]
      exact ⟨rfl, h⟩
  · rintro it it' ps e ⟨l, e1, p⟩
    simp only [session.Session.step_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (finish_spec (x := x) (y := y) hX h hs hc hf ps.deref (l := l) (by rw [deref_val, w4]; exact p) _) ?_
    rintro ⟨n, y'⟩ hn
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show List.range 4 = List.range (max (0#usize).val (4#usize).val) from rfl, e1]
    exact hn
theorem step_spec (hX : Computes φ) {τ} (hs : IsSession τ x s) (h : IsDesk y c) (hτ : s.gid = c.g.gid → τ = c.g.τ) (hf : c.free.length ≤ cap)
    (replies : Slice (alloc.vec.Vec U8)) : session.Session.step x y replies ⦃ r y' =>
      Moved IsDesk (IsNext (IsSession τ)) c (s.step φ c (owned replies.val)) r y' ⦄ := by
  have := usize_big
  unfold session.Session.step Session.step
  simp only [group.Group.form, three_is h, name_ne, hs.names.1, h.g.names.2.1, bind_tc_ok]
  by_cases eg : s.gid = c.g.gid
  swap
  · rw [if_pos (by simpa using eg), need_neg eg]
    exact (spec_ok _).2 ⟨rfl, h⟩
  obtain rfl := hτ eg
  rw [if_neg (by simpa using eg), need_pos eg, step_ok]
  refine spec_bind (desk_pool_spec h x.pool) fun r hr => ?_
  rw [hs.names.2.1] at hr
  rcases hr.cases with ⟨a, b, rfl, e, -⟩ | ⟨a, rfl, e⟩
  swap
  · have : why a = .refused := by
      revert e; unfold Coordinator.pool; cases List.findIdx? _ _ <;> simp [must]
      exact Eq.symm
    rw [e, this]
    simp only [core.result.Result.is_err, bind_tc_ok, if_true, step_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rw [e, step_ok]
  simp only [core.result.Result.is_err, bind_tc_ok, awaits_eq, Bool.false_eq_true, if_false]
  have ea := hs.awaits
  cases ca : x.awaits <;> rw [ca] at ea <;> rw [← ea] <;> simp only [awaits, reduceCtorEq, decide_true, decide_false, if_true,
    Bool.false_eq_true, if_false]
  · refine spec_bind (toss_spec h replies) ?_
    rintro ⟨r1, x1⟩ (⟨e1, rfl, k⟩ | ⟨rfl, k, v, rfl, hv, lv⟩)
    · rw [k]
      simp only [Std.uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
      exact (spec_ok _).2 ⟨rfl, h⟩
    · rw [k]
      simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, vec_clone, step_ok]
      refine spec_bind (alloc.vec.from_elem_spec _ _ _ (vec_clone _)) fun t ⟨ht, _⟩ => ?_
      have sh := shaped_of h k
      have et : owned t.val = List.replicate (owned replies.val).length (Session.coinOf (owned replies.val) c.g.τ.form) := by
        rw [ht, ← show bytes v.val = _ from hv]; simp [owned]
      rw [← et]
      have hs' : IsSession c.g.τ { x with coin := v } { s with coin := Session.coinOf (owned replies.val) c.g.τ.form } :=
        ⟨hs.names, ⟨hs.text.1, hs.text.2.1, hv⟩, hs.plan, hs.awaits, hs.attempts, hs.done, hs.stage, hs.called, hs.digests, hs.taken⟩
      refine test_spec hX h hs' t (fun f => by simp [ht, sh.1, Terms.width, f]) fun u hu => ?_
      rw [ht] at hu
      rw [List.eq_of_mem_replicate hu]; exact lv.trans (by decide)
  · by_cases f : c.g.τ.form = .three
    · simp only [f, decide_true, if_true]
      exact spec_mono (scored_spec hX h hs f replies) fun _ k => k
    · simp only [f, decide_false, Bool.false_eq_true, if_false]
      exact spec_mono (flagged_spec hX h hs f hf replies) fun _ k => k
  · have hc := hs.called.2 ea.symm
    by_cases f : c.g.τ.form = .three
    · simp only [f, decide_true, if_true]
      rw [unsealed_eq]
      refine spec_bind (unsealed_spec hX h hs f replies) fun r1 h1 => ?_
      rcases h1.cases with ⟨⟨ps, out⟩, l, rfl, e1, p, e2⟩ | ⟨a, rfl, e1⟩ <;> rw [e1]
      · simp only [branch_ok, bind_tc_ok, Std.uncurry_apply_pair, step_ok, step_pure]
        refine spec_bind (finish_spec hX h hs hc hf ps.deref (l := l) (by rw [deref_val, Terms.width, if_pos f]; exact p) out) ?_
        rintro ⟨n, y'⟩ hn
        rw [← show owned out.val = _ from e2]
        exact (spec_ok _).2 hn
      · simp only [branch_err, bind_tc_ok, residual_err]
        exact (spec_ok _).2 ⟨rfl, h⟩
    · simp only [f, decide_false, Bool.false_eq_true, if_false]
      unfold Session.answered
      refine spec_bind part_len_spec fun n hn => lengths_bind h replies n (m := 1600) hn (post := fun st r => Goes c st r) (fun e => ?_) fun sh => ?_
      · simp only [branch_err, bind_tc_ok, residual_err]
        exact (spec_ok _).2 ⟨rfl, h⟩
      · simp only [branch_ok, bind_tc_ok]
        rw [Terms.width, if_neg f] at sh
        exact answered_spec hX h hs f hc hf replies sh
end Refine.Ogive.Sess
