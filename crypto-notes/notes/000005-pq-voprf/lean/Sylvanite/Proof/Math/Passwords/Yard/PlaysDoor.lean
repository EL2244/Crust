import Sylvanite.Proof.Math.Passwords.Yard.PlaysSend
/-! Calls at the web server: the states after a step of the machine, and the steps for enrol, check, change and renew. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web
open Sylvanite.Comp hiding pure
variable {K St SK α β γ ι : Type} {tenant : Bytes} {shape : Bytes → Option Shape}

/-- The states after a step of the machine. -/
def State.post (s : State K St SK) (mark : Account.Job St → Mark) (next : Bool) (o : Except Why (Account.Next St) × Desk) :
    State K St SK :=
  let s := { s with records := o.2.records }
  match o.1 with
  | .ok (.send m job) =>
    let x := ((waiting job).record.kref, (waiting job).tag)
    let reqs := ((readMsg.all m).toOption.map (·.2.2)).getD []
    { s with
      jobs := s.jobs ++ [some (job, ⟨m, mark job, next⟩)]
      book.mine := (if mark job = .other then [] else reqs.map (x.1, x.2, ·)) ++ s.book.mine
      book.exposed := (if mark job = .named then [x] else []) ++ s.book.exposed }
  | .ok (.passed n) => { s with renewals := s.renewals ++ [some (n, next)] }
  | _ => s
def Ways.post (w : Ways K St) : Except Why (Way.Next St) → Ways K St
  | .ok (.send e) => { w with jobs := w.jobs ++ [some e] }
  | .ok (.passed n) => { w with renewals := w.renewals ++ [some n] }
  | _ => w
def Way.Next.seen : Way.Next St → Seen | .send e => .send e.msg | .passed n => .passed n.2.2.1 | .done k => .done k

theorem Agree.keys {b u : Raid.Site K St SK} (h : Agree b u) : b.keys = u.keys := by rw [← h.share]; rfl

theorem Stops.kept {f} {t t' : Hall K St SK} (h : Stops f t) (a : t'.stop = t.stop) (b : t'.slipped = t.slipped) :
    Stops f t' := by unfold Stops; rw [a, b]; exact h

variable (tenant) in
abbrev Fared (u : Raid.Site K St SK) (mark : Account.Job St → Mark) (next : Bool) (r : Except Why (Account.Next St))
    (r' : Except Why (Way.Next St)) (u' : Raid.Site K St SK) : Prop :=
  (∃ a a', r = .ok a ∧ r' = .ok a' ∧ Emits tenant u mark next a a' u') ∨ ∃ y, r = .error y ∧ r' = .error y ∧ Idle u u'

/-- The book and the waiting calls after an action. -/
theorem emitted {u u' : Raid.Site K St SK} {s : State K St SK} {w : Ways K St} (hm : s.book.mine = u.mine)
    (hx : s.book.exposed = u.exposed) (jb : Jobs tenant u' s.jobs w.jobs)
    (lt : ∀ (i : ℕ) e, w.jobs[i]?.join = some e → ∀ n ∈ e.number, n < u.jobs.length)
    (rn : List.Forall₂ (Option.Rel (Renews u')) s.renewals w.renewals) {mark next r r'} (d : Desk)
    (h : Fared tenant u mark next r r' u') :
    r.map seen = r'.map (·.seen) ∧ ∃ J R J' R', s.post mark next (r, d) = { s with
        records := d.records, jobs := J, renewals := R, book.mine := u'.mine, book.exposed := u'.exposed } ∧
      w.post r' = { w with jobs := J', renewals := R' } ∧ Jobs tenant u' J J' ∧
      List.Forall₂ (Option.Rel (Renews u')) R R' := by
  rcases h with ⟨a, a', rfl, rfl, h⟩ | ⟨y, rfl, rfl, v, v'⟩
  · rcases a with _ | _ | _ <;> rcases a' with _ | _ | _ <;> try exact h.elim
    · obtain ⟨p, q, r, v, v'⟩ := h
      exact ⟨by rw [← p]; rfl, _, _, _, _, by rw [v, v', ← hm, ← hx]; rfl, rfl, jb.push q lt r, rn⟩
    · obtain ⟨p, v, v'⟩ := h
      exact ⟨congrArg (fun x => Except.ok (Seen.passed x)) p.2.1, _, _, _, _, by rw [v, v', ← hm, ← hx]; rfl, rfl, jb,
        List.rel_append rn (.cons (.some p) .nil)⟩
    · obtain ⟨rfl, v, v'⟩ := h
      exact ⟨rfl, _, _, _, _, by rw [v, v', ← hm, ← hx]; rfl, rfl, jb, rn⟩
  · exact ⟨rfl, _, _, _, _, by rw [v, v', ← hm, ← hx]; rfl, rfl, jb, rn⟩

variable [Raid.Channel] {rates : Rate × Rate} {win : ∀ {K St SK}, ι → Hall K St SK → Prop}
  {s : State K St SK} {w : Ways K St} {t : Hall K St SK} (h : Rel tenant s w t)

variable (tenant) in
abbrev Step {A : Type} (o : A × State K St SK) (o' : A × Ways K St) (t : Hall K St SK) : Prop :=
  o.1 = o'.1 ∧ Rel tenant o.2 o'.2 t

theorem run_over {d mark next} {p : Act K St SK (Account.Next St)} {x Q E} {Φ : _ → _ → Hall K St SK → Prop}
    (v : V shape rates @win ⟨{ d with records := s.records, written := [], stored := false },
      ({ d with written := [], stored := false }, w), t⟩ p x Q E)
    (q : ∀ r r' z, ((∃ a a', r = .ok a ∧ r' = .ok a' ∧ Q a a' z) ∨ ∃ y, r = .error y ∧ r' = .error y ∧ E y z) →
      Φ (some (r.map seen, z.d.written, z.d.stored), s.post mark next (r, z.d))
        (some (r'.map (·.seen), z.l.1.written, z.l.1.stored), z.l.2.post r') z.t) :
    Over (hall shape rates true @win) Φ (s.run d p mark next) (w.run d x) t := by
  refine Over.map v ?_
  rintro ⟨_ | a, d⟩ ⟨_ | a', l⟩ u y
  · obtain ⟨rfl, y⟩ := y; exact q _ _ ⟨_, _, _⟩ (.inr ⟨_, rfl, rfl, y⟩)
  · exact y.elim
  · exact y.elim
  · exact q _ _ ⟨_, _, _⟩ (.inl ⟨_, _, rfl, rfl, y⟩)

include h

theorem door_over {c d mark next} {p : Web K → Act K St SK (Account.Next St)} {x}
    (v : ∀ y, Gave tenant { c with tenant } t.site.keys y → ∀ z : Trio K St SK, z.desk → z.l.2 = w → z.t = t →
      z.d.records = s.records → z.d.get = d.get →
      V shape rates @win z (p y) (x { c with tenant } y) (Went tenant z mark next) (Fell tenant z)) :
    Over (hall shape rates true @win) (Step tenant) (s.start tenant c d p mark next) (w.start tenant c d x) t := by
  unfold State.start Ways.start
  rw [h.core.keys, h.agree.keys]
  rcases web_cases { c with tenant } t.site.keys with ⟨y, g⟩ | ⟨y, g, g₁, -, g₂⟩
  · simp only [g]; exact Over.pure ⟨rfl, h⟩
  simp only [g]
  refine run_over (v y ⟨g, rfl, g₁, g₂⟩ _ rfl rfl rfl rfl rfl) fun r r' z k => ?_
  obtain ⟨k, st, em⟩ : Kept tenant _ z ∧ z.t.stop = t.stop ∧ Fared tenant t.site mark next r r' z.t.site := by
    rcases k with ⟨a, a', p, q, k⟩ | ⟨y, p, q, k⟩
    exacts [⟨k.1, k.2.1, Or.inl ⟨a, a', p, q, k.2.2⟩⟩, ⟨k.1, k.2.1, Or.inr ⟨y, p, q, k.2.2⟩⟩]
  obtain ⟨e₀, J, R, J', R', e₁, e₂, jb, rn⟩ := emitted (w := z.l.2) h.agree.mine h.agree.exposed
    (by rw [k.w]; exact h.jobs.later k.later fun _ _ _ _ _ => Option.some_ne_none _) (by rw [k.w]; exact h.jobs.lt)
    (by rw [k.w]; exact Renews.later h.renewals k.later) z.d em
  have hr : z.d.records = s.records := by rw [k.d]
  refine ⟨by rw [e₀, k.desk], ?_⟩
  rw [e₁, e₂]
  refine ⟨{ k.core with }, ?_, fun a => ?_, ?_, jb, rn, h.stops.kept st k.slipped⟩
  · refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_⟩ <;> rw [k.site]
    exacts [by rw [← h.agree.share]; rfl, h.agree.pw, h.agree.stolen, h.agree.tried, h.agree.lost]
  · rw [k.w]; exact hr ▸ (h.records a).later k.later.made
  · rw [k.w]; exact h.past.imp fun _ _ y => ⟨y.1, y.2.later k.later.made⟩

omit h in
/-- After `ready`. -/
theorem V.ready {z : Trio K St SK} (hd : z.desk) (hc : Core tenant z.l.2 z.t.site) {p x mark next}
    (v : ∀ z', z.Calm z' → V shape rates @win z' p x (Went tenant z' mark next) (Fell tenant z')) :
    V shape rates @win z (Web.ready >>= fun _ => p) (Way.own Web.ready >>= fun _ => x) (Went tenant z mark next) (Fell tenant z) :=
  ((Frames.ready.own hd).mono (fun _ _ _ y => y) fun _ _ y => ⟨y.kept hc, by rw [y.t], by rw [y.t]; exact ⟨rfl, rfl⟩⟩).bind
    fun _ _ z' y => (v z' y.2.2).mono (fun _ _ _ k => ⟨y.2.2.then k.1, y.2.2.t ▸ k.2⟩) fun _ _ k => ⟨y.2.2.then k.1, y.2.2.t ▸ k.2⟩

omit [Raid.Channel] in
theorem word_eq (pw) : s.word pw = pw.or (t.site.pw.map Prod.snd) := by rw [State.word, h.agree.pw]
omit [Raid.Channel] in
theorem word_none (pw) : s.word pw = none ↔ pw = none ∧ !w.drawn := by
  rw [word_eq h, h.core.drawn]; cases pw <;> cases t.site.pw <;> simp

omit [Raid.Channel] in
theorem word_long {pw x} (e : s.word pw = some x) : decide (2 ^ 20 ≤ x.length) = pw.toList.any (2 ^ 20 ≤ ·.length) := by
  rw [word_eq h] at e
  rcases pw with _ | _
  · obtain ⟨d, a, rfl⟩ := Option.map_eq_some_iff.1 e
    simpa using h.core.small d a
  · cases e; simp

omit h in
theorem V.sized {z : Trio K St SK} (hd : z.desk) (hc : Core tenant z.l.2 z.t.site) {p x mark next} {l l' : List Bytes}
    (e : l.any (2 ^ 20 ≤ ·.length) = l'.any (2 ^ 20 ≤ ·.length))
    (v : V shape rates @win z p x (Went tenant z mark next) (Fell tenant z)) :
    V shape rates @win z (if l.any (2 ^ 20 ≤ ·.length) then fail .malformed >>= fun (_ : Unit) => p else p)
      (Ways.sized l' >>= fun _ => x) (Went tenant z mark next) (Fell tenant z) := by
  rw [Ways.sized, e]
  split
  · exact Over.pure ⟨rfl, Trio.Calm.kept ⟨hd, rfl, rfl, rfl⟩ hc, rfl, rfl, rfl⟩
  · exact v

theorem enrol_over (c d a pw) : Over (hall shape rates true @win) (Step tenant)
    (State.step shape rates tenant (.enrol c d a pw) s) (Ways.step shape tenant (.enrol c d a pw) w) t := by
  simp only [State.step, Ways.step, ← word_none h]
  rcases e : s.word pw with _ | x
  · exact .pure ⟨rfl, h⟩
  rw [if_neg (Option.some_ne_none _)]
  refine door_over h fun y g z hd e₁ e₂ e₃ e₄ => ?_
  subst e₁ e₂
  refine V.sized hd h.core (l := [a, x]) (by simp only [List.any_cons, List.any_nil, Bool.or_false, List.any_append, List.cons_append, word_long h e]) (V.ready hd h.core fun z' k => ?_)
  have hc : Core tenant z'.l.2 z'.t.site := by rw [k.w, k.t]; exact h.core
  have z0 : z'.Calm z' := ⟨k.desk, rfl, rfl, rfl⟩
  have no (e) : V shape rates @win z' (throw e : Act K St SK (Account.Next St)) (throw e) (Went tenant z'
    (fun _ => if pw = none then .sets else .other) false) (Fell tenant z') := .throw ⟨z0.kept hc, rfl, rfl, rfl⟩
  have hg : z'.d.get = d.get := by rw [k.d]; exact e₄
  have hr : (z'.d.records a).isSome = (z.l.2.records a).isSome := by
    have := h.records a
    rw [k.d, e₃]; revert this
    rcases z.l.2.records a with _ | _ | _
    exacts [fun y => by rw [y.1]; rfl, fun y => by rw [y.1]; rfl, fun ⟨_, y⟩ => by rw [y.2.2.1]; rfl]
  have go (r : Option Bytes) (hr : r.isSome = (z.l.2.records a).isSome) : V shape rates @win z'
      (if r.isSome then fail .conflict else Account.set shape y a x none none)
      (if (z.l.2.records a).isSome then throw (some .conflict) else Way.set shape { c with tenant } y a pw none)
      (Went tenant z' (fun _ => if pw = none then .sets else .other) false) (Fell tenant z') := by
    rw [hr]; split
    · exact no _
    · exact set_V (k.t ▸ g) k.desk hc a pw (by rw [k.t, ← word_eq h, e]) none none nofun fun _ _ => rfl
  refine V.lookup (fun f => ?_) (fun f => ?_) fun f => ?_
  · rw [if_neg (show ¬ d.get = .fails by rw [← hg, f]; decide)]; exact go _ hr
  · rw [if_pos (hg ▸ f)]; exact no _
  · rw [if_neg (show ¬ d.get = .fails by rw [← hg, f]; decide)]; exact go ((z'.d.records a).map fun _ => []) (by simpa using hr)

theorem test_over {c d a pw x new new' nx} {l l' : List Bytes} (e : s.word pw = some x)
    (hn : News (t.site.pw.map Prod.snd) new new' nx) (hn' : new' = none → nx = (pw.isNone || (s.held a).isSome))
    (el : l.any (2 ^ 20 ≤ ·.length) = l'.any (2 ^ 20 ≤ ·.length)) :
    Over (hall shape rates true @win) (Step tenant)
      (s.start tenant c d (fun y => if l.any (2 ^ 20 ≤ ·.length) then fail .malformed >>= fun (_ : Unit) =>
          Web.ready >>= fun _ => Account.test shape y a x new else Web.ready >>= fun _ => Account.test shape y a x new)
        (s.tries a pw) nx)
      (w.start tenant c d fun c y => Ways.sized l' >>= fun _ => Way.own Web.ready >>= fun _ => Way.test shape c y a pw new') t := by
  refine door_over h fun y g z hd e₁ e₂ e₃ e₄ => ?_
  subst e₁ e₂
  refine V.sized hd h.core el (V.ready hd h.core fun z' k => test_V (k.t ▸ g) k.desk (by rw [k.w, k.t]; exact h.core) a pw
    (by rw [k.t, ← word_eq h, e]) (k.t ▸ hn) s hn' (by rw [k.d, e₃]) ?_)
  rw [k.t, k.w, k.d, e₃]; exact h.records a

theorem check_over (c d a pw) : Over (hall shape rates true @win) (Step tenant)
    (State.step shape rates tenant (.check c d a pw) s) (Ways.step shape tenant (.check c d a pw) w) t := by
  simp only [State.step, Ways.step, ← word_none h]
  rcases e : s.word pw with _ | x
  · exact .pure ⟨rfl, h⟩
  rw [if_neg (Option.some_ne_none _)]
  exact test_over h (l := [a, x]) e ⟨rfl, nofun, nofun⟩ (fun _ => by cases pw <;> simp) (by simp only [List.any_cons, List.any_nil, Bool.or_false, List.any_append, List.cons_append, word_long h e])

theorem change_over (c d a pw new) : Over (hall shape rates true @win) (Step tenant)
    (State.step shape rates tenant (.change c d a pw new) s) (Ways.step shape tenant (.change c d a pw new) w) t := by
  simp only [State.step, Ways.step, or_and_right, ← word_none h]
  rcases e : s.word pw with _ | x
  · rw [if_pos (.inl rfl)]; exact .pure ⟨rfl, h⟩
  rcases e' : s.word new with _ | y
  · rw [if_pos (.inr rfl)]; exact .pure ⟨rfl, h⟩
  rw [if_neg (by simp)]
  have l := word_long h e'
  rw [word_eq h] at e'
  refine test_over h (l := [a, x, y]) e ⟨e'.symm, by rintro _ ⟨⟩; cases new <;> rfl, ?_⟩ nofun (by simp only [List.any_cons, List.any_nil, Bool.or_false, List.any_append, List.cons_append, word_long h e, l])
  rintro ⟨⟩
  rw [show t.site.pw.map Prod.snd = _ from e']; rfl

theorem renew_over (c d i) : Over (hall shape rates true @win) (Step tenant)
    (State.step shape rates tenant (.renew c d i) s) (Ways.step shape tenant (.renew c d i) w) t := by
  have := Obl.forall₂_get h.renewals i
  simp only [State.step, Ways.step]
  generalize s.renewals[i]? = a, w.renewals[i]? = b at this
  obtain @⟨_, _, @⟨⟨n, b⟩, ⟨a, pw, k, v⟩, e₁, e₂, e₃, e₄⟩ | _⟩ | _ := this
  any_goals exact .pure ⟨rfl, h⟩
  dsimp only at e₁ e₂ e₃ e₄
  subst e₁ e₂
  have h' : Rel tenant { s with renewals := s.renewals.set i none } { w with renewals := w.renewals.set i none } t :=
    { h with core := { h.core with }, renewals := Obl.forall₂_set h.renewals i .none }
  simp only [Option.join_some, Option.elim_some]
  refine door_over h' fun y g z hd e₁ e₂ _ _ => ?_
  subst e₂
  have hc : Core tenant z.l.2 z.t.site := e₁ ▸ h'.core
  refine V.ready hd hc fun z' k => ?_
  rcases v with _ | v
  · obtain ⟨e₄, rfl, e₅⟩ := e₄
    rw [e₄]
    exact set_V (k.t ▸ g) k.desk (k.kept hc).core _ pw (k.t ▸ e₅) _ _ (by rintro _ ⟨⟩; exact e₃)
      fun _ _ => by cases pw <;> rfl
  · obtain ⟨x, e₄, e₅, e₆⟩ := e₄
    rw [e₄]
    exact move_V (k.t ▸ g) k.desk (k.kept hc).core e₅ e₃ (k.t ▸ e₆)

end Sylvanite.Pw.Yard
