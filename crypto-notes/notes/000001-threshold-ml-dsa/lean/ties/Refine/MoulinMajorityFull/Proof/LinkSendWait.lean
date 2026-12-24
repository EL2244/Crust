import Refine.MoulinMajorityFull.Proof.LinkKeysRun
import Refine.MoulinMajorityFull.Proof.LinkSendDefs
open Common _root_.Rust MoulinMajority
open moulin_majority_full moulin_majority_full.link
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def Here.waitPiece {G : Setup} (sent : Option Bytes) (lock : Bool) : Run G (Bytes × Bytes) := do
  let got ← lift (query (.trade sent))
  match got with
  | none => Here.ended lock
  | some (common, private', _) => pure (common, private')

theorem exec_run_trade {β : Type} (m : Option Bytes) (f : Got → Run G β) (H : Here G) (l : Line) :
    exec X.toTables (StateT.run (lift (query (.trade m)) >>= f : Run G β) H).run l =
      match l.trade m with
      | (some r, l') => exec X.toTables (StateT.run (f r) H).run l'
      | (none, l') => (.stop, l') := by
  show exec X.toTables (Run.prog (lift (query (.trade m)) >>= f) H) l = _
  rw [exec_run_bind, run_lift]
  rcases h : l.trade m with ⟨_ | r, l'⟩
  · simp only [query, ExceptT.lift, ExceptT.run_map, ExceptT.run_mk, exec_map, exec, h]
  · simp only [query, ExceptT.lift, ExceptT.run_map, ExceptT.run_mk, exec_map, exec, h]
    rfl

namespace LinkSend
omit X in
@[simp] theorem branch_ok {T : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T End) = ok (.Continue x) := rfl
omit X in
@[simp] theorem branch_err {T : Type} (e : End) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T End) = ok (.Break (.Err e)) := rfl
omit X in
@[simp] theorem residual_err (T : Type) (e : End) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame End) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
omit X in
theorem trade_some {l l' : Line} {m : Option Bytes} {r : Got} (h : l.trade m = (some r, l')) :
    ∃ rest, l.past = .got r :: rest ∧ l'.past = rest ∧ l'.host = l.host := by
  unfold Line.trade at h
  by_cases hs : l.stopped = true
  · simp [hs] at h
  · rcases hp : l.past with _ | ⟨a, rest⟩
    · simp [hs, hp] at h
    · cases a <;> simp [hs, hp] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rest, rfl, rfl, rfl⟩
omit X in
theorem trade_short {l l' : Line} {m : Option Bytes} {r : Option Got} (h : l.trade m = (r, l')) (hs : ShortLine l) :
    ShortLine l' := by
  intro c p n hm
  unfold Line.trade at h
  by_cases hst : l.stopped = true
  · simp only [hst, if_true, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact hs c p n hm
  · rcases hp : l.past with _ | ⟨a, rest⟩
    · simp only [hst, hp, Bool.false_eq_true, if_false, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; simp at hm
    · cases a <;> simp only [hst, hp, Bool.false_eq_true, if_false, Prod.mk.injEq] at h <;> obtain ⟨-, rfl⟩ := h
      all_goals exact hs c p n (by rw [hp]; first | exact hm | exact List.mem_cons_of_mem _ hm)
omit X in
theorem ext_trade_none {l : link.line.Line} {m : Option (alloc.vec.Vec U8)} {l' : link.line.Line}
    (h : Line.trade l (link.line.sent m) = (none, l')) :
    link.line.Line.trade l m = ok (.Err .NoRun, l') := by
  unfold link.line.Line.trade
  rw [h]
omit X in
theorem ext_trade_some {l : link.line.Line} {m : Option (alloc.vec.Vec U8)} {l' : link.line.Line} {r : Got}
    (h : Line.trade l (link.line.sent m) = (some r, l')) :
    link.line.Line.trade l m = (do let r ← link.line.reply r; ok (.Ok r, l')) := by
  unfold link.line.Line.trade
  rw [h]
omit X in
theorem ended_ends {β : Type} (X : Tables) (lock : Bool) (H : Here G) (l : Line) :
    EndsR X (Here.ended lock : Run G β) H l
      (.error (if H.l.task.attempts ≠ 0 ∧ H.l.n ≠ 0 ∧ H.l.runBelow.isLeft ∧ ¬ lock ∧ H.bare = false then .disclosed else .fail))
      (if H.l.task.attempts ≠ 0 ∧ H.l.n ≠ 0 ∧ H.l.runBelow.isLeft ∧ ¬ lock ∧ H.bare = false then
        l.leave (some (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs)) else l) := by
  unfold Here.ended
  refine endsR_bind_ok (endsR_get H l) ?_
  split_ifs
  · exact endsR_bind_ok (endsR_lift (endsP_query (ends_leave _ _))) (endsR_lift_err (endsP_halt _ _))
  · exact endsR_lift_err (endsP_halt _ _)
omit X in
theorem wait_end_fail {x : link.Link} {m : Option (alloc.vec.Vec U8)} {l' : link.line.Line}
    (h : Line.trade x.line (link.line.sent m) = (some none, l')) (hm : x.mode ≠ DISCLOSES) :
    x.wait m ⦃ y => y = (.Err (.Failed .EndAllowed), { x with line := l' }) ⦄ := by
  unfold link.Link.wait
  refine spec_bind (Pₘ := fun y => y = (.Ok none, l')) (by rw [ext_trade_some h]; simp [link.line.reply]) ?_
  rintro ⟨r, l⟩ hr
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  simp [branch_ok, branch_err, residual_err, moulin_majority_full.check, holds, hm]
omit X in
theorem wait_end_show {x : link.Link} {m : Option (alloc.vec.Vec U8)} {l' : link.line.Line}
    (h : Line.trade x.line (link.line.sent m) = (some none, l')) (hm : x.mode = DISCLOSES)
    {own : alloc.vec.Vec U8} (ho : ({ x with line := l' } : link.Link).own_run_keys = ok own)
    (hlen : x.seeds.val.length + own.val.length ≤ Usize.max) :
    x.wait m ⦃ y => y = (.Err .Disclosed,
      { x with line := (Line.leave l' (some (bytes x.seeds.val ++ bytes own.val)) : link.line.Line) }) ⦄ := by
  unfold link.Link.wait
  refine spec_bind (Pₘ := fun y => y = (.Ok none, l')) (by rw [ext_trade_some h]; simp [link.line.reply]) ?_
  rintro ⟨r, l⟩ hr
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  have hd : decide (x.mode = DISCLOSES) = true := decide_eq_true hm
  simp [branch_ok, moulin_majority_full.check, holds, hd, secret.Secret.new,
    secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.SecretVec.extend_from_slice, secret.SecretVec.room,
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, link.line.Line.leave, link.line.sent]
  refine spec_bind (Code.extend_spec _ _ (by simp [Code.deref_val])) fun x1 h1 => ?_
  rw [ho, bind_tc_ok]
  refine spec_bind (Code.extend_spec _ _ (by simp [Code.deref_val, h1]; omega)) fun x2 h2 => ?_
  refine spec_bind (core.mem.take_spec _ x2 (alloc.vec.Vec.new U8) rfl) fun p hp => ?_
  subst hp
  simp [h2, h1, Code.deref_val]
  erw [bind_tc_ok]
  exact (spec_ok _).2 rfl
omit X in
theorem wait_reply {x : link.Link} {m : Option (alloc.vec.Vec U8)} {l' : link.line.Line} {c p : Bytes} {n : ℕ}
    (h : Line.trade x.line (link.line.sent m) = (some (some (c, p, n)), l'))
    (hc : c.length ≤ Usize.max) (hp : p.length ≤ Usize.max) (hn : n ≤ Usize.max) :
    x.wait m ⦃ y => ∃ rep : link.Reply, y = (.Ok rep, { x with line := l' }) ∧ bytes rep.common.val.val = c ∧
      bytes rep.private.val = p ⦄ := by
  unfold link.Link.wait
  have hr : ∃ rep : link.Reply, link.line.reply (some (c, p, n)) = ok (some rep) ∧ bytes rep.common.val.val = c ∧
      bytes rep.private.val = p := by
    simp [link.line.reply, vec, hc, hp, hn]
  obtain ⟨rep, hr, hrc, hrp⟩ := hr
  refine spec_bind (Pₘ := fun y => y = (.Ok (some rep), l')) (by rw [ext_trade_some h, hr]; simp) ?_
  rintro ⟨r, l⟩ hq
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  simp [branch_ok]
  exact ⟨hrc, hrp⟩
omit X in
theorem wait_stop {x : link.Link} {m : Option (alloc.vec.Vec U8)} {l' : link.line.Line}
    (h : Line.trade x.line (link.line.sent m) = (none, l')) :
    x.wait m ⦃ y => y = (.Err .NoRun, { x with line := l' }) ⦄ := by
  unfold link.Link.wait
  refine spec_bind (Pₘ := fun y => y = (.Err .NoRun, l')) (by rw [ext_trade_none h]; exact (spec_ok _).2 rfl) ?_
  rintro ⟨r, l⟩ hq
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  simp [branch_err, residual_err]
omit X in
theorem linkIs_line {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (l : link.line.Line) :
    LinkIs ({ x with line := l } : link.Link) H s := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, m⟩ := hx
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, m⟩
end LinkSend

end Refine.MoulinMajorityFull
