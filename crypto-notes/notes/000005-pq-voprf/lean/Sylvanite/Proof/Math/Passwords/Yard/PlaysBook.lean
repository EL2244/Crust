import Sylvanite.Proof.Math.Passwords.Yard.PlaysRest
import Sylvanite.Proof.Math.Passwords.Yard.PlaysClosed
/-! The book after an answer. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web
open Sylvanite.Comp hiding pure
variable {K St SK α β γ ι : Type} {tenant : Bytes} {shape : Bytes → Option Shape}

/-- What the store holds while the answer is read. -/
def found (s : State K St SK) (job : Account.Job St) (clash : Bool) : Bytes → Option Bytes :=
  Function.update s.records (waiting job).account (if clash then (record job).elim (some []) fun _ => none else (record job))

variable (tenant) in
/-- `State.reply` with the step `P` of the machine. -/
def replyP (s : State K St SK) (d : Desk) (j : ℕ) (job : Account.Job St) (x : Slip) (ran rogue clash : Bool)
    (P : Act K St SK (Account.Next St)) : Hon K St SK (Out × State K St SK) := do
  let a := (waiting job).account
  let (o, t) ← State.run { s with records := found s job clash, jobs := s.jobs.set j none } d P (fun _ => .other) x.next
  let stored := o.any (·.2.2)
  let book := { t.book with
    tried := t.book.tried + if ran ∧ x.mark = .guess ∧ o.map (·.1) ≠ some (.error (some .badServer)) then 1 else 0
    lost := t.book.lost || (ran && rogue && x.mark = .named) }
  let forged := x.mark = .named && o.any (·.1.isOk) && (record job).all fun y => (tenant, a, y) ∉ book.stolen
  pure (o, { t with
    book
    records := if stored then t.records else s.records
    held := if stored then Function.update s.held a (if x.mark = .sets then some rogue else none) else s.held
    past := s.past ++ if stored ∧ x.mark = .sets then [(a, t.records a, rogue)] else []
    first := s.first.or (if forged then some book else none) })

theorem replyP_hoist (s : State K St SK) (d j job x ran rogue clash) : ∃ k, ∀ P, replyP tenant s d j job x ran rogue clash P =
    P.run { d with records := found s job clash, written := [], stored := false } >>= k :=
  ⟨_, fun P => by simp only [replyP, State.run, bind_map_left]; rfl⟩

/-- Either `t'` has slipped, or: `t'` has slipped if `t` had, the stop of `t'` is that of `t` or else, if `forged`, the
site of `t'`, and that site is forged if `forged`. -/
def Halts (t : Hall K St SK) (forged : Bool) (t' : Hall K St SK) : Prop := t'.slipped ∨ (t.slipped → t'.slipped) ∧
  t'.stop = t.stop.or (if forged then some (some t'.site) else none) ∧ (forged → t'.site.forged)

theorem Stops.next {f} {t t' : Hall K St SK} (h : Stops f t) {forged b} (k : Halts t forged t') (a : Agree b t'.site) :
    Stops (f.or (if forged then some b else none)) t' := by
  rcases k with k | ⟨k₁, k₂, k₃⟩
  · exact .inl k
  rcases h with h | h
  · exact .inl (k₁ h)
  refine .inr ?_
  rcases f with _ | f
  · rw [show t.stop = none from h] at k₂
    cases forged
    exacts [k₂, ⟨_, k₂, k₃ rfl, a⟩]
  · obtain ⟨v, e, h⟩ := h
    exact ⟨v, by rw [k₂, e]; rfl, h⟩

variable (tenant) in
/-- The state after the answer to the call `job`, `x`, `e`, from `s`, `w` and `t`. -/
structure Ended (s : State K St SK) (w : Ways K St) (t : Hall K St SK) (job : Account.Job St) (x : Slip) (e : Errand St)
    (ran rogue clash : Bool) (out : Except Why Seen) (z : Trio K St SK) : Prop where
  desk : z.desk
  core : Core tenant z.l.2 z.t.site
  jobs : z.l.2.jobs = w.jobs ∧ z.l.2.renewals = w.renewals
  later : Later e.number t.site z.t.site
  share : t.site.share z.t.site = z.t.site ∧ z.t.site.pw = t.site.pw ∧ z.t.site.stolen = t.site.stolen
  tried : z.t.site.tried = t.site.tried + if ran ∧ x.mark = .guess ∧ out ≠ .error (some .badServer) then 1 else 0
  lost : z.t.site.lost = (t.site.lost || (ran && rogue && x.mark = .named))
  store : (z.d.stored = false ∧ z.l.2.records = w.records ∧ z.l.2.past = w.past) ∨ z.d.stored ∧ ∃ y y',
    z.d.records = Function.update (found s job clash) (waiting job).account (some y) ∧
    z.l.2.records = Function.update w.records (waiting job).account (some y') ∧
    z.l.2.past = w.past ++ y'.getRight?.toList.map ((waiting job).account, ·) ∧
    Holds z.t.site.made (waiting job).account (some y) (if x.mark = .sets then some rogue else none) (some y')
  halts : Halts t (x.mark = .named && out.isOk && (record job).all fun y => (tenant, (waiting job).account, y) ∉ t.site.stolen) z.t

variable (tenant) in
abbrev Won (s : State K St SK) (w : Ways K St) (t : Hall K St SK) (job : Account.Job St) (x : Slip) (e : Errand St)
    (ran rogue clash : Bool) (a : Account.Next St) (a' : Way.Next St) (z : Trio K St SK) : Prop :=
  Ended tenant s w t job x e ran rogue clash (.ok (seen a)) z ∧ Emits tenant t.site (fun _ => .other) x.next a a' z.t.site
variable (tenant) in
abbrev Lost (s : State K St SK) (w : Ways K St) (t : Hall K St SK) (job : Account.Job St) (x : Slip) (e : Errand St)
    (ran rogue clash : Bool) (y : Why) (z : Trio K St SK) : Prop :=
  Ended tenant s w t job x e ran rogue clash (.error y) z ∧ Idle t.site z.t.site

variable [Raid.Channel] {rates : Rate × Rate} {win : ∀ {K St SK}, ι → Hall K St SK → Prop}
  {s : State K St SK} {w : Ways K St} {t : Hall K St SK} (h : Rel tenant s w t)
  {j : ℕ} {job : Account.Job St} {x : Slip} {e : Errand St} (he : w.jobs[j]?.join = some e)
include h he

omit [Raid.Channel] he in
theorem ended_rel {ran rogue clash out z} (k : Ended tenant s { w with jobs := w.jobs.set j none } t job x e ran rogue clash out z)
    {J L R R'} (jb : Jobs tenant z.t.site J L) (rn : List.Forall₂ (Option.Rel (Renews z.t.site)) R R') :
    let a := (waiting job).account
    let book := { s.book with
      mine := z.t.site.mine, exposed := z.t.site.exposed
      tried := s.book.tried + if ran ∧ x.mark = .guess ∧ out ≠ .error (some .badServer) then 1 else 0
      lost := s.book.lost || (ran && rogue && x.mark = .named) }
    Rel tenant {
      book
      records := if z.d.stored then z.d.records else s.records
      jobs := J
      renewals := R
      held := if z.d.stored then Function.update s.held a (if x.mark = .sets then some rogue else none) else s.held
      past := s.past ++ if z.d.stored ∧ x.mark = .sets then [(a, z.d.records a, rogue)] else []
      first := s.first.or (if x.mark = .named && out.isOk && (record job).all fun y => (tenant, a, y) ∉ s.book.stolen
        then some book else none) } { z.l.2 with jobs := L, renewals := R' } z.t := by
  intro a book
  have ag : Agree book z.t.site := by
    refine ⟨?_, h.agree.pw.trans k.share.2.1.symm, rfl, rfl, h.agree.stolen.trans k.share.2.2.symm,
      by rw [k.tried, h.agree.tried], by rw [k.lost, h.agree.lost]⟩
    simp only [book]; rw [← h.agree.share, ← k.share.1]; rfl
  have pa := h.past.imp fun _ _ y => (⟨y.1, y.2.later k.later.made⟩ : _ ∧ _)
  refine ⟨{ k.core with }, ag, fun b => ?_, ?_, jb, rn, h.agree.stolen ▸ h.stops.next k.halts ag⟩
  · rcases k.store with ⟨p, q, -⟩ | ⟨p, y, y', q, r, -, u⟩
    · simp only [p, q]; exact (h.records b).later k.later.made
    · simp only [p, q, r, if_true, found, Function.update_idem]
      by_cases c : b = a
      · subst c; simpa [a] using u
      · simp only [Function.update_of_ne (show b ≠ (waiting job).account from c), a]; exact (h.records b).later k.later.made
  · rcases k.store with ⟨p, -, q⟩ | ⟨p, y, y', q, -, r, u⟩
    · simpa [p, q] using pa
    · simp only [p, q, r, true_and, a, Function.update_self]
      refine List.rel_append pa ?_
      rcases y' with b | i <;> split <;> rename_i c <;> simp only [c, if_true, if_false] at u
      · cases u.2
      · exact .nil
      · exact .cons ⟨rfl, u⟩ .nil
      · obtain ⟨_, _, _, _, u⟩ := u; cases u

theorem reply_over {d ran rogue clash P X} {t' : Hall K St SK}
    (v : V shape rates @win ⟨{ d with records := found s job clash, written := [], stored := false },
        ({ d with written := [], stored := false }, { w with jobs := w.jobs.set j none }), t'⟩ P X
      (Won tenant s { w with jobs := w.jobs.set j none } t job x e ran rogue clash)
      (Lost tenant s { w with jobs := w.jobs.set j none } t job x e ran rogue clash)) :
    Over (hall shape rates true @win) (Step tenant) (replyP tenant s d j job x ran rogue clash P)
      (Ways.run { w with jobs := w.jobs.set j none } d X) t' := by
  obtain ⟨cl, ap⟩ := h.jobs.close j
  rw [replyP, ← map_eq_pure_bind]
  refine Over.mapL (run_over v fun r r' z k => ?_)
  obtain ⟨en, em⟩ : Ended tenant s { w with jobs := w.jobs.set j none } t job x e ran rogue clash (r.map seen) z ∧
      Fared tenant t.site (fun _ => .other) x.next r r' z.t.site := by
    rcases k with ⟨a, a', rfl, q, k⟩ | ⟨y, rfl, q, k⟩
    exacts [⟨k.1, .inl ⟨a, a', rfl, q, k.2⟩⟩, ⟨k.1, .inr ⟨y, rfl, q, k.2⟩⟩]
  obtain ⟨e₀, J, R, J', R', e₁, e₂, jb, rn⟩ := emitted
    (s := { s with records := found s job clash, jobs := s.jobs.set j none }) (w := z.l.2) h.agree.mine h.agree.exposed
    (by rw [en.jobs.1]; exact cl.later en.later (ap e he)) (by rw [en.jobs.1]; exact cl.lt)
    (by rw [en.jobs.2]; exact Renews.later h.renewals en.later) z.d em
  refine ⟨by rw [← e₀, en.desk], ?_⟩
  rw [e₁, e₂]
  simpa only [Option.map_some, Option.any_some, ne_eq, Option.some.injEq] using ended_rel h en jb rn

end Sylvanite.Pw.Yard
