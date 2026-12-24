import RimeCapped.Levers.Witness.BaseOdds
import Common.Tools.Verify
/-! # The party's steps, and public values, on given answers -/
noncomputable section
namespace RimeCapped.Levers.Wit
open Classical Finset Function Common Levers.Row RimeCapped.Wit
variable {ρ : Row} {α β σ : Type} {D : Draws ρ} (O : Ora D)

namespace Ora
def mu (k : PK) (msg : Bytes) : Bytes := take 64 (O.H (take 64 (O.H k.encode) ++ msg))
def ct (mu : Bytes) (w : Vec 6 (ZMod 16)) : Bytes := take 48 (O.H (mu ++ w1Encode w))
def ch (mu : Bytes) (w : Vec 6 (ZMod 16)) : Challenge := sampleInBall (O.H (O.ct mu w))
variable (l : Fin ρ.T) (A : Mat) (gid : Dig)
def commit (tk : Dig) : Option ((Dig × Dig × (Fin ρ.K → ρ.Index)) × Committed ρ) :=
  let sd := O.C (.seeds tk); let lo := O.C (.low gid l sd.1); let hi := O.C (.high gid l sd.2)
  (every fun j => D.nonce A (O.C (.draw tk 0 j))).bind fun y => lo.2.bind fun p => hi.2.bind fun p' =>
    some ((lo.1, hi.1, fun j => index (image A (y j)) + pad (p j) (p' j).1), ⟨tk, sd.1, sd.2, lo.1, hi.1, fun j => (p' j).2, y⟩)
/-- The pads of all parties, if each seed gives its digest. -/
def lows (list : Fin ρ.T → Dig × Dig) (sds : Fin ρ.T → Seed) : Option (Fin ρ.T → LowPads ρ) :=
  every fun l => (if (O.C (.low gid l (sds l))).1 = (list l).1 then some () else none).bind fun _ => (O.C (.low gid l (sds l))).2
def highs (list : Fin ρ.T → Dig × Dig) (sds : Fin ρ.T → Seed) : Option (Fin ρ.T → HighPads ρ) :=
  every fun l => (if (O.C (.high gid l (sds l))).1 = (list l).2 then some () else none).bind fun _ => (O.C (.high gid l (sds l))).2
def kept (u : Opened ρ) (sds : Fin ρ.T → Seed) (es : Fin ρ.K → Option (Fin ρ.J)) (lows : Fin ρ.T → LowPads ρ) (j : Fin ρ.K) :
    Option (ρ.Fine × Kept ρ) :=
  (es j).bind fun e => (offer (ρ.offsets u.pk u.file) (low (u.S j) - ∑ l, lows l j) (O.C (.order u.vw sds j)) e).bind fun v =>
    (D.finer A (u.y j) v.2 (O.C (.draw u.tk 1 j))).bind fun r => some (steps v.2 r + u.fine j, ⟨v.1, v.2, (u.y j).1, (u.y j).2 + r⟩)
def refine (u : Opened ρ) (sds : Fin ρ.T → Seed) (es : Fin ρ.K → Option (Fin ρ.J)) : Option ((Fin ρ.K → Option ρ.Fine) × Refined ρ) :=
  (O.lows gid u.list sds).bind fun lows =>
    some (fun j => (O.kept A u sds es lows j).map (·.1), ⟨u, lows, fun j => (O.kept A u sds es lows j).map (·.2)⟩)
/-- The challenges of all candidates. -/
def chs (mu : Bytes) (I : ρ.Places) (a : Vec 6 ℤ) (n : Fin ρ.G) : Challenge := O.ch mu (candidate I a n)
def ready (x : Pair) (u : Revealed ρ) (pads : Fin ρ.T → HighPads ρ) (sds : Fin ρ.T → Seed) (j : Fin ρ.K) : Option (Ready ρ) :=
  (u.live j).bind fun S' => (u.kept j).bind fun b =>
    let a := position b.o b.I (u.S j - ∑ l, pad (u.lows l j) (pads l j).1) (S' - ∑ l, (pads l j).2)
    (picked (ρ.rate u.pk) u.mu b.I a (O.chs u.mu b.I a) (O.C (.rank u.vw sds j))).bind fun v =>
      (if ρ.admits b.I v.2 ∧ D.accept (theta b.I v.2 (real x) b.y) (O.C (.draw u.tk 2 j)) then some () else none).bind fun _ => some ⟨b.I, b.y, v.1, v.2⟩
def sign (x : Pair) (u : Revealed ρ) (sds : Fin ρ.T → Seed) : Option (Fin ρ.K → Option (Ready ρ)) :=
  (O.highs gid u.list sds).bind fun pads => some (O.ready x u pads sds)
def viewed (r : Asked ρ) : Dig := O.C (.view r.gid (O.C (.file r.gid r.file)) r.list r.S)
def placed (r : Asked ρ) (j : Fin ρ.K) : Option (ρ.Low × ρ.Keys) :=
  (every fun l => (O.C (.low r.gid l (r.sds l))).2).bind fun lows => some (low (r.S j) - ∑ l, lows l j, O.C (.order (O.viewed r) r.sds j))
def aimed (r : Asked ρ) (mu : Bytes) (j : Fin ρ.K) : Option (Vec 5 ℤ × Top) :=
  (r.es j).bind fun e => (O.placed r j).bind fun x => (offer (ρ.offsets r.pk r.file) x.1 x.2 e).bind fun v => (r.live j).bind fun S' =>
    (every fun l => (O.C (.low r.gid l (r.sds l))).2).bind fun lows => (every fun l => (O.C (.high r.gid l (r.sds' l))).2).bind fun pads =>
      let a := position v.1 v.2 (r.S j - ∑ l, pad (lows l j) (pads l j).1) (S' - ∑ l, (pads l j).2)
      (pick (O.chs mu v.2 a) (ρ.rate r.pk v.2 a (O.chs mu v.2 a)) (O.C (.rank (O.viewed r) r.sds' j))).bind fun n =>
        some (ρ.off r.pk r.file e (beta x.1), candidate v.2 a n)
end Ora
theorem is_digest (k : PK) (msg : Bytes) : Is O.rel (digest (Code.hash D) k msg) (O.mu k msg) :=
  (is_hash O _).bind ((is_hash O _).bind (.pure _))
theorem is_challengeOf (mu : Bytes) (w) : Is O.rel (challengeOf (Code.hash D) mu w) (O.ct mu w, O.ch mu w) :=
  (is_hash O _).bind ((is_hash O _).bind (.pure _))
theorem is_challenge (mu : Bytes) (w) : Is O.rel (Prod.snd <$> challengeOf (Code.hash D) mu w) (O.ch mu w) := by
  have := (is_challengeOf O mu w).map Prod.snd
  dsimp only at this; exact this
theorem is_challenges (mu : Bytes) (I a) : Is O.rel (challenges (Code.hash D) mu I a) (O.chs mu I a) := by
  unfold challenges Ora.chs; exact Is.each fun n => is_challenge O mu _
theorem is_forged (k : PK) (o : Forgery) (new) : Is O.rel (forged (Code.hash D) k o new)
    ((size (centred o.2.z) < 524288 - 196 ∧ o.2.ct = O.ct (O.mu k o.1) (w1At k o.2 (O.H o.2.ct))) ∧
      new (O.mu k o.1) (O.mu k o.1 ++ w1Encode (w1At k o.2 (O.H o.2.ct)))) := by
  have r : Is O.rel (recompute (Code.hash D) k o.1 o.2) (O.mu k o.1, w1At k o.2 (O.H o.2.ct), sampleInBall (O.H o.2.ct)) :=
    (is_digest O _ _).bind ((is_hash O _).bind (.pure _))
  refine r.bind (Is.bind (r.bind ((is_hash O _).bind ?_)) (.pure _))
  exact .pure _
variable {O} in
theorem can_commit {l A gid o} (h : Can O.rel (commit D l A gid).run o) :
    ∃ fresh tk, O.F (O.C (.token gid l fresh)) tk ∧ o = O.commit l A gid tk := by
  obtain ⟨fresh, -, h⟩ := can_lbind.1 h
  obtain ⟨_, e, h⟩ := can_lbind.1 h
  obtain ⟨tk, f, h⟩ := can_lbind.1 h
  refine ⟨fresh, tk, can_ask.1 e ▸ can_own.1 f, Is.eq ?_ _ h⟩
  exact Is.lbind (.each fun _ => (is_ask O _).map _) (.obind (.need _) fun _ _ => (is_ask O _).lbind ((is_ask O _).lbind ((is_ask O _).lbind
    (.obind (.need _) fun _ _ => .obind (.need _) fun _ _ => .opure _))))
theorem is_refine (A gid u sds es) : Is O.rel (refine D A gid u sds es).run (O.refine A gid u sds es) :=
  .obind (.oeach fun _ => (is_ask O _).lbind (.obind (.test _) fun _ _ => .need _)) fun _ _ =>
    Is.lbind (.each fun _ => .obind (.need _) fun _ _ => (is_ask O _).lbind (.obind (.need _) fun _ _ =>
      (is_ask O _).lbind (.obind (.need _) fun _ _ => .opure _))) (.opure _)
theorem is_sign (gid x u sds) : Is O.rel (sign D gid x u sds).run (O.sign gid x u sds) :=
  .obind (.oeach fun _ => (is_ask O _).lbind (.obind (.test _) fun _ _ => .need _)) fun _ _ =>
    Is.lift (.each fun _ => .obind (.need _) fun _ _ => .obind (.need _) fun _ _ => (is_challenges O _ _ _).lbind
      ((is_ask O _).lbind (.obind (.need _) fun _ _ => (is_ask O _).lbind (.obind (.test _) fun _ _ => .opure _))))

/-! ## The moves of a session -/
/-- The reply and the next state, where none means that the step failed. -/
def _root_.RimeCapped.Levers.State.took (s : State ρ) (h : ℕ) (o : Option (β × State ρ)) : Option β × State ρ :=
  o.elim (none, { s with sessions := s.sessions.set h .gone, books := s.books.closed (s.sessions.getD h .gone).slots }) fun r => (some r.1, r.2)
theorem is_take {s : State ρ} {h} {step : Session ρ → Step D (β × State ρ)} {u o} (e : s.sessions.getD h .gone = u)
    (k : Is O.rel (step u).run o) : Is O.rel (s.take D h step) (s.took h o) := (e ▸ k).map _
variable (i : Fin ρ.T) (a : Rho × Mat) (x : Pair) {s : State ρ} {gid : Dig} {h : ℕ}
variable {O i a x} in
theorem can_answer_commit (g : s.gid = some gid) {r} (c : Can O.rel (answer D i a x .commit s) r) :
    ∃ fresh tk, O.F (O.C (.token gid i fresh)) tk ∧ r = ((O.commit i a.2 gid tk).map (·.1),
      { s with sessions := s.sessions ++ ((O.commit i a.2 gid tk).map (.committed ·.2)).toList }) := by
  simp only [answer, g, Option.elim, can_map] at c
  obtain ⟨o, c, rfl⟩ := c
  obtain ⟨fresh, tk, f, rfl⟩ := can_commit c
  exact ⟨fresh, tk, f, by rw [g]⟩
theorem is_open (g : s.gid = some gid) {t} (g' : s.key = some t) {u} (e : s.sessions.getD h .gone = .committed u) (F list S) :
    Is O.rel (answer D i a x (.open h F list S) s) (s.took h <|
      if list i = (u.cm, u.cm') ∧ s.books.att + ρ.K ≤ ρ.Qa ∧ s.books.Holds ρ.ns then some (u.sd, { s with
        sessions := s.sessions.set h (.opened ⟨u, s.books.next, list, S, O.C (.view gid (O.C (.file gid F)) list S), (a, t), F⟩)
        books := (s.books.opened ρ.ns).drawn ρ.K })
      else none) := by
  rw [answer]
  refine is_take O e (.sbind g (.sbind g' (.congr (.obind (.obind (.test _) fun _ _ => (is_ask O _).lbind ((is_ask O _).lbind (.opure _)))
    fun _ _ => .opure _) ?_)))
  split_ifs <;> rfl
theorem is_answer_refine (g : s.gid = some gid) {u} (e : s.sessions.getD h .gone = .opened u) (sds es) :
    Is O.rel (answer D i a x (.refine h sds es) s) (s.took h <|
      (O.refine a.2 gid u sds es).map fun r => (r.1, { s with sessions := s.sessions.set h (.refined r.2) })) := by
  rw [answer]; refine is_take O e (.sbind g (.congr (.obind (is_refine O _ _ _ _ _) fun _ _ => .opure _) ?_))
  rw [Option.map_eq_bind]; rfl
theorem is_reveal {t} (g : s.key = some t) {u} (e : s.sessions.getD h .gone = .refined u) (msg live) :
    Is O.rel (answer D i a x (.reveal h msg live) s) (s.took h <|
      if ∀ j, (live j).isSome → (u.kept j).isSome then some (u.sd', { s with
        sessions := s.sessions.set h (.revealed ⟨u, O.mu (.of a t) msg, live⟩), approved := msg :: s.approved }) else none) := by
  rw [answer]; refine is_take O e (.sbind g (.congr (.obind (.obind (.test _) fun _ _ => (is_digest O _ _).lbind (.opure _)) fun _ _ => .opure _) ?_))
  split_ifs <;> rfl
theorem is_answer_sign (g : s.gid = some gid) {u} (e : s.sessions.getD h .gone = .revealed u) (sds) :
    Is O.rel (answer D i a x (.sign h sds) s) (s.took h <| (O.sign gid x u sds).map fun r => (fun j => (r j).isSome, { s with
      sessions := s.sessions.set h (.flagged u.first r), flagged := (List.ofFn r).filterMap (·.map (·.input)) ++ s.flagged })) := by
  rw [answer]; refine is_take O e (.sbind g (.congr (.obind (is_sign O _ _ _ _) fun _ _ => .opure _) ?_))
  rw [Option.map_eq_bind]; rfl
theorem is_respond {first ready} (e : s.sessions.getD h .gone = .flagged first ready) (j) :
    Is O.rel (answer D i a x (.respond h j) s) (s.took h <| (ready j).bind fun r => if s.books.MayAnswer (first + j % ρ.ns) then
      some (r.y.1 + scale r.c (whole x).1, { s with books := s.books.answered (first + j % ρ.ns) r.I r.c }) else none) := by
  rw [answer]; refine is_take O e (.congr (.obind (.need _) fun _ _ => .obind (.test _) fun _ _ => .opure _) ?_)
  congr 1; funext r; split_ifs <;> rfl

/-! ## A caller that only reads oracles -/
variable {O} {H : (m : Move ρ) → σ → Code D (m.Reply D × σ)} {Rel : σ → σ → Prop}
/-- The host passes calls of the oracles on, and its state moves by the preorder Rel at such calls. -/
structure Passing (O : Ora D) (H : (m : Move ρ) → σ → Code D (m.Reply D × σ)) (Rel : σ → σ → Prop) : Prop where
  (refl : ∀ s, Rel s s) (trans : ∀ s s' s'', Rel s s' → Rel s' s'' → Rel s s'')
  hash : ∀ y s r, Can O.rel (H (.hash y) s) r → (r.1 = O.H y ∧ y ∈ O.dom) ∧ Rel s r.2
  ask : ∀ c s r, Can O.rel (H (.ask c) s) r → r.1 = O.C c ∧ Rel s r.2
theorem passing_answer : Passing O (answer D i a x) Eq :=
  ⟨fun _ => rfl, fun _ _ _ => .trans, fun _ _ _ c => by obtain ⟨_, d, rfl⟩ := can_map.1 c; exact ⟨can_hash.1 d, rfl⟩,
    fun _ _ _ c => by obtain ⟨_, d, rfl⟩ := can_map.1 c; exact ⟨can_ask.1 d, rfl⟩⟩
/-- The caller's code p surely gives v. -/
structure Reads (P : Passing O H Rel) (p : Lead D α) (v : α) : Prop where
  eq : ∀ s r, Can O.rel (p.serve H s) r → r.1 = v ∧ Rel s r.2
theorem Passing.byCode (P : Passing O H Rel) {p : Code D α} {s r} (c : Can O.rel ((byCode D p).serve H s) r) :
    Can O.free.rel p r.1 ∧ Rel s r.2 := by
  induction p generalizing s with
  | ret b => cases c; exact ⟨rfl, P.refl _⟩
  | draw μ k ih => obtain ⟨v, m, c⟩ := c; exact ⟨⟨v, m, (ih v c).1⟩, (ih v c).2⟩
  | ask z k ih =>
    rw [Wit.byCode, Prog.via, ← Prog.bind_eq, serve_seq] at c
    obtain ⟨u, d, c⟩ := can_bind.1 c
    have := ih _ c
    rcases z with y | z | z
    · have d := P.hash y s u (serve_call H (.hash y) s ▸ d); exact ⟨⟨u.1, d.1, this.1⟩, P.trans _ _ _ d.2 this.2⟩
    · have d := P.ask z s u (serve_call H (.ask z) s ▸ d); exact ⟨⟨u.1, d.1, this.1⟩, P.trans _ _ _ d.2 this.2⟩
    · obtain ⟨v, -, rfl⟩ := can_map.1 (show Can O.rel ((·, s) <$> sample (unif Dig)) u from d); exact ⟨⟨v, trivial, this.1⟩, this.2⟩
namespace Reads
variable {P : Passing O H Rel}
theorem pure (a : α) : Reads P (pure a) a := ⟨fun _ _ c => by cases c; exact ⟨rfl, P.refl _⟩⟩
theorem hash (y) : Reads P (hash D y) (O.H y) := ⟨fun s r c => (P.hash y s r (serve_call H (.hash y) s ▸ c)).imp_left (·.1)⟩
theorem ask (z) : Reads P (ask D z) (O.C z) := ⟨fun s r c => P.ask z s r (serve_call H (.ask z) s ▸ c)⟩
theorem bind {p : Lead D α} {f : α → Lead D β} {a b} (k : Reads P p a) (k' : Reads P (f a) b) : Reads P (p >>= f) b := ⟨fun s r c => by
  obtain ⟨u, c, c'⟩ := can_bind.1 (serve_seq H p f s ▸ c)
  obtain ⟨rfl, e⟩ := k.eq _ _ c
  exact (k'.eq _ _ c').imp_right (P.trans _ _ _ e)⟩
theorem map {p : Lead D α} {a} (k : Reads P p a) (f : α → β) : Reads P (f <$> p) (f a) := k.bind (f := fun a => Pure.pure (f a)) (pure _)
theorem congr {p : Lead D α} {a b} (k : Reads P p a) (e : a = b) : Reads P p b := e ▸ k
theorem each {n} {f : Fin n → Lead D α} {v} (k : ∀ i, Reads P (f i) (v i)) : Reads P (each n f) v := by
  induction n with
  | zero => exact (pure _).congr (Subsingleton.elim _ _)
  | succ n ih => exact (k 0).bind ((ih fun i => k i.succ).bind ((pure _).congr (Fin.cons_self_tail v)))
theorem need (o : Option α) : Reads P (need (M := Lead D) o).run o := pure o
theorem opure (a : α) : Reads P (Pure.pure a : OptionT (Lead D) α).run (some a) := pure _
theorem lift {p : Lead D α} {a} (k : Reads P p a) : Reads P (liftM p : OptionT (Lead D) α).run (some a) :=
  k.bind (f := fun a => Pure.pure (some a)) (pure _)
theorem obind {p : OptionT (Lead D) α} {f : α → OptionT (Lead D) β} {o} {u : α → Option β} (k : Reads P p.run o)
    (k' : ∀ a, Reads P (f a).run (u a)) : Reads P (p >>= f).run (o.bind u) := k.bind (by cases o; exacts [pure _, k' _])
theorem lbind {p : Lead D α} {f : α → OptionT (Lead D) β} {a o} (k : Reads P p a) (k' : Reads P (f a).run o) :
    Reads P (liftM p >>= f).run o := k.lift.bind k'
theorem oeach [Inhabited α] {n} {f : Fin n → OptionT (Lead D) α} {v} (k : ∀ i, Reads P (f i).run (v i)) :
    Reads P (Common.each n f).run (every v) := by
  induction n with
  | zero => exact (opure _).congr (every_eq_some.2 (Subsingleton.elim _ _)).symm
  | succ n ih =>
    refine (obind (p := f 0) (u := fun a => (every fun i => v i.succ).bind fun w => some (Fin.cons a w : Fin (n + 1) → α)) (k 0) fun a =>
      obind (p := Common.each n fun i => f i.succ) (ih fun i => k i.succ) fun _ => opure _).congr ?_
    rcases e : v 0 with _ | a
    · exact (every_eq_none.2 ⟨0, e⟩).symm
    rcases e' : every (fun i => v i.succ) with _ | w
    · obtain ⟨i, e'⟩ := every_eq_none.1 e'; exact (every_eq_none.2 ⟨_, e'⟩).symm
    · exact (every_eq_some.2 (funext (Fin.cases e (congrFun (every_eq_some.1 e'))))).symm
theorem digest (k msg) : Reads P (digest (Wit.hash D) k msg) (O.mu k msg) := (hash _).bind ((hash _).bind (pure _))
theorem challengeOf (mu w) : Reads P (challengeOf (Wit.hash D) mu w) (O.ct mu w, O.ch mu w) := (hash _).bind ((hash _).bind (pure _))
theorem challenge (mu w) : Reads P (Prod.snd <$> Common.challengeOf (Wit.hash D) mu w) (O.ch mu w) := by
  have := (challengeOf (P := P) mu w).map Prod.snd
  dsimp only at this; exact this
theorem challenges (mu I a) : Reads P (challenges (Wit.hash D) mu I a) (O.chs mu I a) := by
  unfold Row.challenges Ora.chs; exact each fun n => challenge mu _
theorem viewed (r) : Reads P (viewed D r) (O.viewed r) := (ask _).bind (ask _)
theorem placed (r j) : Reads P (placed D r j).run (O.placed r j) :=
  obind (oeach fun _ => (ask _).lbind (need _)) fun _ => (viewed _).lbind ((ask _).lbind (opure _))
theorem aimed (r mu j) : Reads P (aimed D r mu j).run (O.aimed r mu j) :=
  obind (need _) fun _ => obind (placed _ _) fun _ => obind (need _) fun _ => obind (need _) fun _ =>
    obind (oeach fun _ => (ask _).lbind (need _)) fun _ => obind (oeach fun _ => (ask _).lbind (need _)) fun _ =>
      (challenges _ _ _).lbind ((viewed _).lbind ((ask _).lbind (obind (need _) fun _ => opure _)))
end Reads
end RimeCapped.Levers.Wit
