import Sylvanite.Proof.Leak.Said.Core
import Sylvanite.Proof.Impl.Pw.Session
import Sylvanite.Spec.Traced.Says.Passwords
/-! What the calls of code/pw declassify. -/
open Aeneas Aeneas.Std Result sylvanite_pw sylvanite_core.Shipped
namespace Sylvanite.Leak.Said
open Of.sylvanite_pw Says.Pw Leak.Pw
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem strings_same (a b) : pubs (strings.same.tr a b) = differ a.val b.val := by
  obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (Impl.Pw.same_spec a b)
  read_marks []
  unfold strings.same at e
  unfold differ
  dsimp only at e
  split
  · rw [if_neg (by scalar_tac)]
  rw [if_neg ‹_›] at e
  obtain ⟨x, h, e⟩ := bind_eq_ok e
  rw [if_pos (by scalar_tac), h, given_ok, top_bit]
  exact verdict (hr ▸ e) Impl.Pw.bytesV_inj
theorem frame (a) : pubs (hashing.frame.tr a) = [] := by read_marks []; rfl
theorem frame_put (f a) : pubs (hashing.Frame.put.tr f a) = [] := by read_marks []; rfl
theorem frame_hash (f n) : pubs (hashing.Frame.hash.tr Of.shake.tr f n) = [] := by read_marks []; rfl

/-!
The methods of what the caller supplies, by their position, and what the calls of gate, quota, harden, session, limit
and porter declassify.
-/
theorem Cache_0 (c : Cache) (s i) : pubs (c.d.1 s i) = [] := c.quiet ..
theorem Table_0 (c : Table) (s i) : pubs (c.d.1 s i) = [] := (c.quiet s i (Array.repeat _ 0#u64) true).1
theorem Table_1 (c : Table) (s i x b) : pubs (c.d.2.1 s i x b) = [] := (c.quiet ..).2
theorem Ledger_0 (c : Ledger) (s i) : pubs (c.d.1 s i) = [] := (c.quiet s i 0#u64).1
theorem Ledger_1 (c : Ledger) (s i x) : pubs (c.d.2.1 s i x) = [] := (c.quiet ..).2
theorem Drawer_0 (c : Drawer) (s) : pubs (c.d.1 s) = [] := (c.quiet s none).1
theorem Drawer_1 (c : Drawer) (s x) : pubs (c.d.2.1 s x) = [] := (c.quiet ..).2
theorem Files_0 (c : Files) (s a) : pubs (c.d.1 s a) = whole a.val := (c.marks s a none a).1
theorem Files_1 (c : Files) (s a o x) : pubs (c.d.2.1 s a o x) = whole a.val ++ whole x.val := (c.marks ..).2

theorem need {α} (e) (o : Option α) (w : α → Pubs) : givenOk (fail.need e o) w = o.elim [] w := by cases o <;> rfl
theorem check' (e) (c : Bool) (w : Unit → Pubs) : givenOk (fail.check e c) w = if c then w () else [] := by cases c <;> rfl
theorem is_ok {α} (r : Res α) : r.is_ok = ok (Says.Pw.good r) := by cases r <;> rfl
theorem both (a b : Prop) [Decidable a] [Decidable b] (w : Pubs) :
    (if a then if b then w else [] else []) = if a ∧ b then w else [] := by by_cases a <;> by_cases b <;> simp [*]
theorem absent {α} (o : Option α) (w : Pubs) : (o.elim w fun _ => []) = if o.isSome then [] else w := by cases o <;> rfl

variable (p : Host) (c : Cache) (t : Table) (g : Ledger) (f : Files) (k : Drawer) (h : p.Self)

theorem gate_plan (keys cache tag asks) :
    pubs (gate.plan.tr Of.shake.tr p.inst p.d c.inst c.d h keys cache tag asks) = plan p h c keys tag asks cache := by
  read_marks []; simp only [need, is_ok, given_ok, both]; rfl
theorem gate_answers (keys tag asks work) :
    pubs (gate.answers.tr p.inst p.d h keys tag asks work) = answers p h keys tag asks work := by
  read_marks []; simp only [both, absent]; rfl
theorem quota_Allowance_Insts_Sylvanite_pwGateBudget_take (a n commit) :
    pubs (quota.Allowance.Insts.Sylvanite_pwGateBudget.take.tr Of.shake.tr t.inst t.d a n commit) = [] := by
  read_marks []; rfl
theorem harden_serve (keys cache rates tenant msg now table) :
    pubs (harden.serve.tr Of.shake.tr p.inst p.d c.inst c.d t.inst t.d h keys cache rates tenant msg now table) =
      serve p h c t keys cache rates tenant msg now table := by
  read_marks []; simp only [clone_eq, given_ok]; rfl

theorem harden_start (w a x r n) : pubs (harden.start.tr p.inst p.d h w a x r n) = start p h w x r n := by
  read_marks []; simp only [need, is_ok, clone_eq, given_ok, both, deref_val]; simp only [start, deref_val]; rfl
theorem harden_enrol (w a x keep) : pubs (harden.enrol.tr Of.shake.tr p.inst p.d h w a x keep) = enrol p h w x keep := by
  read_marks []; simp only [absent]; rfl
theorem harden_rekey (w o) : pubs (harden.rekey.tr p.inst p.d h w o) = rekey p h w o := by
  read_marks []; simp only [need]; rfl
theorem harden_verify (w a x r) : pubs (harden.verify.tr Of.shake.tr p.inst p.d h w a x r) = Says.Pw.verify p h w a x r := by
  read_marks []
  simp only [Says.Pw.verify, hashed, List.foldr]
  congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext r; congr 1; funext k
  refine given_spec (Impl.Pw.eq_spec ..) fun b _ => ?_
  cases b
  · rfl
  · simp only [stretch.Stretch.same, if_true, given_bind, given_ok]
    repeat' split
    all_goals rfl

theorem alike_loop {ys : Slice Pw.Bytes} {x xs r} (y₀) (h0 : ys.val.head? = some y₀)
    (it : Iter (fun (same, i) => session.all_same_loop.body ys same i) x xs r) :
    (xs.flatMap fun s => pubs (session.all_same_loop.body.tr ys s.1 s.2)) = if x.1 then alike y₀ (ys.val.drop x.2.val) else [] := by
  have e0 : ys.index_usize 0#usize = ok y₀ := by
    obtain ⟨l, h⟩ := List.head?_eq_some_iff.1 h0
    obtain ⟨y, e, rfl⟩ := WP.spec_imp_exists (Slice.index_usize_spec ys 0#usize (by simp [h]))
    simp [e, h]
  have body (k i) : pubs (session.all_same_loop.body.tr ys k i) =
      if k then if i < ys.len then given (ys.index_usize i) fun y => differ y.val y₀.val else [] else [] := by
    read_marks []; simp only [e0, given_ok, deref_val]
  simp only [body]
  induction it with
  | @done x r e =>
    obtain ⟨k, i⟩ := x
    dsimp only at e ⊢
    unfold session.all_same_loop.body at e
    cases k; · rfl
    simp only [if_true] at e
    split at e
    · obtain ⟨_, _, e⟩ := bind_eq_ok e
      obtain ⟨_, _, e⟩ := bind_eq_ok e
      obtain ⟨_, _, e⟩ := bind_eq_ok e
      obtain ⟨_, _, e⟩ := bind_eq_ok e
      cases Result.ok_injective e
    · rw [List.drop_eq_nil_of_le (by scalar_tac)]; simp only [List.flatMap_cons, if_neg ‹_›]; rfl
  | @cont x x' xs r e _ ih =>
    obtain ⟨k, i⟩ := x
    dsimp only at e ⊢
    unfold session.all_same_loop.body at e
    cases k; · cases Result.ok_injective e
    simp only [if_true] at e
    split at e
    swap; · cases Result.ok_injective e
    obtain ⟨y, e1, hy⟩ := WP.spec_imp_exists (Slice.index_usize_spec ys i (by scalar_tac))
    obtain ⟨b, e2, hb⟩ := WP.spec_imp_exists (Impl.Pw.same_spec y.deref y₀.deref)
    obtain ⟨j, e3, hj⟩ := WP.spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp only [e0, e1, e2, e3, bind_tc_ok] at e
    cases Result.ok_injective e
    have hj : j.val = i.val + 1 := by scalar_tac
    rw [List.flatMap_cons, ih, List.drop_eq_getElem_cons (by scalar_tac : i.val < ys.val.length), ← hy]
    simp only [if_true, if_pos ‹i < ys.len›, e1, given_ok, alike, hj, hb, Impl.Pw.bytesV_inj, deref_val, decide_eq_true_eq]
theorem all_same (ys : Slice Pw.Bytes) (y₀) (h0 : ys.val.head? = some y₀) : pubs (session.all_same.tr ys) = alike y₀ ys.val := by
  obtain ⟨r, e, -⟩ := WP.spec_imp_exists (Impl.Pw.all_same_spec ys (by cases h : ys.val <;> simp_all))
  obtain ⟨xs, it⟩ := Iter.of_ok e
  read_marks [session.all_same_loop.body]
  exact (each_iter it).trans (alike_loop y₀ h0 it)

theorem one_len {h o b pos out r} (e : session.one p.inst h o b pos out = ok r) : r.2.2.2.length ≤ out.length + 1 := by
  unfold session.one at e
  cases o; · simp only [fail.need, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at e
             obtain ⟨_, -, e⟩ := bind_eq_ok e; cases Result.ok_injective e; simp
  simp only [fail.need, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at e
  obtain ⟨_, -, e⟩ := bind_eq_ok e
  obtain ⟨_ | _, -, e⟩ := bind_eq_ok e <;> simp only [bind_tc_ok] at e
  swap; · obtain ⟨_, -, e⟩ := bind_eq_ok e; cases Result.ok_injective e; simp
  obtain ⟨_, -, e⟩ := bind_eq_ok e
  obtain ⟨_, -, e⟩ := bind_eq_ok e
  obtain ⟨⟨_ | y, _⟩, -, e⟩ := bind_eq_ok e <;> simp only [bind_tc_ok, uncurry_apply_pair] at e
  · obtain ⟨_, -, e⟩ := bind_eq_ok e; cases Result.ok_injective e; simp
  obtain ⟨v, h, e⟩ := bind_eq_ok e
  cases Result.ok_injective e
  unfold alloc.vec.Vec.push at h; dsimp only at h; split at h
  · cases Result.ok_injective h; simp
  · exact absurd h fail_not_ok
theorem outputs {b x xs r} (it : Iter (fun (h, sessions, out, pos, status, i) =>
      session.finalize_loop.body p.inst b h sessions out pos status i) x xs r)
    (h1 : x.2.2.1.length ≤ x.2.2.2.2.2.val) (h2 : x.2.2.2.2.2.val ≤ x.2.1.length) : r.2.1.length ≤ x.2.1.length := by
  induction it with
  | @done x r e =>
    obtain ⟨h, s, out, pos, st, i⟩ := x
    simp only [session.finalize_loop.body, is_ok, bind_tc_ok] at e
    split at e
    · split at e
      · obtain ⟨_, -, e⟩ := bind_eq_ok e
        obtain ⟨_, -, e⟩ := bind_eq_ok e
        obtain ⟨_, -, e⟩ := bind_eq_ok e
        cases Result.ok_injective e
      · cases Result.ok_injective e; exact h1.trans h2
    · cases Result.ok_injective e; exact h1.trans h2
  | @cont x x' xs r e _ ih =>
    obtain ⟨h, s, out, pos, st, i⟩ := x
    simp only [session.finalize_loop.body, is_ok, bind_tc_ok] at e
    split at e
    swap; · cases Result.ok_injective e
    split at e
    swap; · cases Result.ok_injective e
    obtain ⟨⟨o, s'⟩, e1, -, hs⟩ := WP.spec_imp_exists (Impl.Pw.claim_spec s i (by scalar_tac))
    obtain ⟨j, e3, hj⟩ := WP.spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp only [e1, e3, bind_tc_ok, uncurry_apply_pair] at e
    obtain ⟨⟨_, _, _, out'⟩, e2, e⟩ := bind_eq_ok e
    cases Result.ok_injective e
    have := one_len p e2
    have l : s'.length = s.length := by simp [hs]
    exact l ▸ ih (by scalar_tac) (by scalar_tac)

theorem session_agree (s b) : pubs (session.agree.tr p.inst p.d h s b) = agree p h s b := by
  read_marks [session.all_same]
  simp only [need, check', is_ok, given_ok, both, deref_val, decide_eq_true_eq]
  unfold agree; congr 1
  unfold givenOk₂ given; split
  swap; · rfl
  rename_i x e
  obtain ⟨_ | _, _⟩ := x
  swap; · rfl
  rename_i ys pos _
  obtain ⟨⟨_, out, _, st⟩, e1, e⟩ := bind_eq_ok (Result.match.isOk.1 e)
  obtain ⟨xs, it⟩ := Iter.of_ok e1
  have l := outputs p it (by simp) (by simp)
  cases st <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, residual, bind_tc_ok] at e <;>
    cases Result.ok_injective e
  simp only [whenOk, either]
  rw [List.take_of_length_le l]
  cases c : out.val.head? with
  | none => rw [if_neg fun k => by have := List.head?_eq_none_iff.1 c; scalar_tac]; exact (ite_self _).symm
  | some y =>
    have : out.len > 0#usize := by obtain ⟨l, h⟩ := List.head?_eq_some_iff.1 c; scalar_tac
    simp only [this, true_and, all_same _ y (deref_val out ▸ c), deref_val, Option.elim]

theorem sealed_eq (s : harden.Waiting p.State) (secret y) :
    pubs (harden.sealed.tr Of.shake.tr p.inst p.d h s.account s.x s.tag s.record secret y) = sealed p h s y := by
  read_marks []
  simp only [sealed, keyed]; congr 2; funext _ _
  exact given_spec (Impl.Pw.to_vec_spec _) fun _ _ => rfl
theorem opened_eq (s : harden.Waiting p.State) (stale y) :
    pubs (harden.opened.tr Of.shake.tr p.inst p.d h s.account s.x s.tag s.record stale y) = Says.Pw.opened p h s y := by
  read_marks []
  simp only [Says.Pw.opened, keyed, clone_eq, given_ok, check', decide_eq_true_eq]; congr 2; funext _ _
  split
  · congr 1; funext _; congr 1; funext _; congr 1; funext _
    refine given_spec (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ _ (by
      have : 64 ≤ envelope.ENVELOPE.val := by simp [envelope.ENVELOPE]
      scalar_tac)) fun _ e => ?_
    simp only [e.1, deref_val]; rfl
  · exact given_nil _
theorem harden_enrolled (s secret b) :
    pubs (harden.enrolled.tr Of.shake.tr p.inst p.d h s secret b) = Says.Pw.finish p h s b (sealed p · s) := by
  read_marks [harden.sealed]; simp only [sealed_eq]; rfl
theorem harden_verified (s stale b) :
    pubs (harden.verified.tr Of.shake.tr p.inst p.d h s stale b) = Says.Pw.finish p h s b (Says.Pw.opened p · s) := by
  read_marks [harden.opened]; simp only [opened_eq]; rfl
theorem limit_enrolled (l s secret b) :
    pubs (limit.enrolled.tr Of.shake.tr p.inst p.d g.inst g.d h l s secret b) = limited p h s b (sealed p · s) g l := by
  read_marks [harden.sealed]; simp only [sealed_eq]; rfl
theorem limit_verified (l s stale b) :
    pubs (limit.verified.tr Of.shake.tr p.inst p.d g.inst g.d h l s stale b) = limited p h s b (Says.Pw.opened p · s) g l := by
  read_marks [harden.opened]; simp only [opened_eq]; rfl

theorem porter_test (w s a x n) : pubs (porter.test.tr Of.shake.tr p.inst p.d f.inst f.d h w s a x n) = test p h f s w a x := by
  read_marks []; simp only [clone_eq, given_ok]; rfl
theorem porter_begin (w l s v) :
    pubs (porter.begin.tr Of.shake.tr p.inst p.d g.inst g.d f.inst f.d h w l s v) = Says.Pw.begin p h g l f s w v := by
  read_marks []; simp only [absent]; cases v <;> rfl
theorem porter_renew (w l n) : pubs (porter.renew.tr Of.shake.tr p.inst p.d g.inst g.d h w l n) = renew p h g l w n := by
  read_marks []; rfl
theorem porter_resume (l s e a) :
    pubs (porter.resume.tr Of.shake.tr p.inst p.d g.inst g.d f.inst f.d h l s e a) = Says.Pw.resume p h g l f s e a := by
  read_marks []; cases e <;> simp only [Says.Pw.resume, stored, need, clone_eq, given_ok, deref_val]
theorem porter_local (x) : pubs (porter.local.tr p.inst p.d k.inst k.d h x) = «local» p h k x := by
  read_marks []; simp only [absent]; rfl

end Sylvanite.Leak.Said
