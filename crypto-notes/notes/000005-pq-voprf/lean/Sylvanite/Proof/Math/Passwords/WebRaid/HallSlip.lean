import Sylvanite.Proof.Math.Passwords.WebRaid.HallMask
import Sylvanite.Proof.Math.Passwords.HardenOblStep
import Sylvanite.Proof.Math.Passwords.LinHarden
/-! The bound on a record that opens to another data key. -/
open ENNReal
namespace Sylvanite.Pw.Web
open Final Final.Model Harden
open Sylvanite.Comp hiding pure
variable {Leak K St SK α β γ : Type} {M : Model Bytes H} (shape : Bytes → Option Shape) (rates : Rate × Rate)

/-- What holds of a party's result. -/
def Ends (P : α → Prop) (p : Party K St SK α) : Prop := Bis (fun o o' => o = o' ∧ ∀ x, o = .ok x → P x) p.run p.run

theorem Ends.any (p : Party K St SK α) : Ends (fun _ => True) p := (Bis.refl _).mono fun _ _ e => ⟨e, fun _ _ => trivial⟩
theorem Ends.bind {Q : α → Prop} {P : β → Prop} {p : Party K St SK α} {f : α → Party K St SK β} (h : Ends Q p)
    (hf : ∀ a, Q a → Ends P (f a)) : Ends P (p >>= f) := by
  refine Bis.bind h ?_
  rintro (_ | a) _ ⟨rfl, e⟩
  exacts [.pure ⟨rfl, nofun⟩, hf a (e a rfl)]
theorem Ends.next {P : β → Prop} {p : Party K St SK α} {f : α → Party K St SK β} (hf : ∀ a, Ends P (f a)) :
    Ends P (p >>= f) := (Ends.any p).bind fun a _ => hf a
theorem Ends.pure {P : α → Prop} {a} (h : P a) : Ends P (pure a : Party K St SK α) := Bis.pure ⟨rfl, by rintro _ ⟨⟩; exact h⟩
theorem Ends.lift (x : Except Err α) : Ends (x = .ok ·) (lift x : Party K St SK α) := by
  cases x <;> exact Bis.pure ⟨rfl, fun _ e => e⟩
theorem Ends.need (e) (x : Option α) : Ends (x = some ·) (need e x : Party K St SK α) := by
  cases x
  exacts [Bis.pure ⟨rfl, nofun⟩, Ends.pure rfl]

theorem ends_start (w : Web K) (a x r n) : Ends (fun o => o.2.account = a ∧ o.2.record = r) (start shape w a x r n : Party K St SK _) :=
  .next fun _ => .next fun _ => .next fun _ => .next fun _ => .pure ⟨rfl, rfl⟩

theorem ends_web (c : Cfg) (keys : List (Key K)) :
    Ends (fun w => w.key.1 = krefOf (keys.map Prod.fst) c none) (c.web keys : Party K St SK _) :=
  .next fun _ => (Ends.need _ _).bind fun _ e => .pure (by simp [krefOf, e])

theorem ends_enrol (w : Web K) (a pw k) : Ends (fun o => o.2.1.account = a ∧ o.2.1.record.kref = w.key.1 ∧ o.2.2 = k)
    (enrol shape w a pw (some k) : Party K St SK _) :=
  (Ends.pure (P := (· = k)) rfl).bind fun _ e => .next fun _ => .next fun _ => .next fun _ =>
    (ends_start shape ..).bind fun _ x => .pure ⟨x.1, congrArg Record.kref x.2, e⟩

theorem ends_rekey (w : Web K) (o) : Ends (fun x => x.2.1.account = o.account ∧ x.2.1.record.kref = w.key.1)
    (rekey shape w o : Party K St SK _) :=
  .next fun _ => .next fun _ => (ends_start shape ..).bind fun _ x => .pure ⟨x.1, congrArg Record.kref x.2⟩

theorem ends_verify (w : Web K) (a pw r) {refs c} (h : w.key.1 = krefOf refs c none) :
    Ends (fun o => o.2.1.account = a ∧ o.2.1.record.kref = krefOf refs c r) (verify shape w a pw r : Party K St SK _) := by
  refine .next fun _ => Ends.bind (Q := fun y => y.kref = krefOf refs c r) ?_ fun _ e => .next fun _ =>
    (ends_start shape ..).bind fun _ x => .pure ⟨x.1, (congrArg Record.kref x.2).trans e⟩
  cases r
  · exact .pure h
  · exact Bis.mono (Ends.lift _) fun _ _ z => ⟨z.1, fun y e => by simp [krefOf, z.2 y e, Except.toOption]⟩

theorem ends_verified (p : Waiting St) (st r) : Ends (·.account = p.account) (verified p st r : Party K St SK _) :=
  .next fun _ => .next fun _ => .pure rfl

def core (s : Raid.Site K St SK) : Raid.Site K St SK := { s.share { pw := s.pw } with keys := [] }
def card (j : Raid.Job St) : Card := ⟨j.tenant, j.msg, j.p.record.kref, j.p.account, j.kind matches .set _⟩
def Same (made : List Raid.Made) (j : Raid.Job St) (j' : Harden.Job St) : Prop := j'.p = j.p ∧ match j.kind with
  | .set k => j'.kind = .inl k
  | .named r st => j'.kind = .inr (r, st)
  | .own i _ st => ∃ m, made[i]? = some m ∧ j'.kind = .inr (some m.record, st)

theorem Same.more {made l} {j : Raid.Job St} {j'} (h : Same made j j') : Same (made ++ l) j j' := by
  obtain ⟨_, _, _, _ | _ | _⟩ := j
  exacts [h, h, ⟨h.1, h.2.imp fun _ x => ⟨by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 x.1).1, x.1], x.2⟩⟩]

structure Under (s : Raid.Site K St SK) (w : Mask K St SK) (t : Shop K St) : Prop where
  site : w.site = core s
  keys : t.keys = s.keys
  refs : w.refs = s.keys.map Prod.fst
  cards : w.jobs = s.jobs.map (Option.map card)
  jobs : List.Forall₂ (Option.Rel (Same s.made)) s.jobs t.jobs
  opened : t.opened.map Prod.fst = s.opened
  seen : w.opened = s.opened.map fun o => (o.account, o.secret)
  made : w.made = s.made.map fun m => (m.tenant, m.account, m.record)
  log : ∀ m ∈ s.made, ∃ e ∈ t.log, e.record = m.record ∧ e.secret = m.secret

def Clash (t : Shop K St) : Prop := ∃ e ∈ t.log, ∃ e' ∈ t.log, e.record = e'.record ∧ e.secret ≠ e'.secret

/-- After a call that opens nothing. -/
abbrev Unopened (s : Raid.Site K St SK) (t : Shop K St) (o : γ × Raid.Site K St SK) (o' : (γ × Mask K St SK) × Shop K St) : Prop :=
  o.1 = o'.1.1 ∧ Under o.2 o'.1.2 o'.2 ∧ o.2.opened = s.opened ∧ o'.2.log = t.log

section
variable {s : Raid.Site K St SK} {w : Mask K St SK} {t : Shop K St} (h : Under s w t)
include h

theorem Under.begin (c : Cfg) {a r sets} {x : Duo Rogue Rogue.Ans K St SK (Except Err Bytes)}
    {f : Web K → Party K St SK (Bytes × Waiting St × Raid.Kind)} {f' : Web K → Party K St SK (Bytes × Harden.Job St)}
    (e : x.sim (Duo.onto (Shop.step shape)) t = t.begin c f')
    (hf : ∀ v, v.key.1 = krefOf w.refs c none → Bis (fun o o' => match o, o' with
      | .error x, .error y => x = y
      | .ok x, .ok y => x.1 = y.1 ∧ Same s.made ⟨c.tenant, x.1, x.2.1, x.2.2⟩ y.2 ∧
        card ⟨c.tenant, x.1, x.2.1, x.2.2⟩ = ⟨c.tenant, x.1, krefOf w.refs c r, a, sets⟩
      | _, _ => False) (f v).run (f' v).run) :
    Bis (Unopened s t) (s.begin c f) ((w.opens x c a r sets).sim (Duo.onto (Shop.step shape)) t) := by
  simp only [Mask.opens, sim_map, e, Shop.begin, Functor.map_map, Raid.Site.begin, h.keys]
  rw [map_eq_pure_bind]
  refine Bis.bind (Bis.bind (ends_web c s.keys) (Ψ := fun o o' => match o, o' with
      | .error x, .error y => x = y
      | .ok x, .ok y => x.1 = y.1 ∧ Same s.made ⟨c.tenant, x.1, x.2.1, x.2.2⟩ y.2 ∧
        card ⟨c.tenant, x.1, x.2.1, x.2.2⟩ = ⟨c.tenant, x.1, krefOf w.refs c r, a, sets⟩
      | _, _ => False) ?_) ?_
  · rintro (_ | v) _ ⟨rfl, z⟩
    exacts [.pure rfl, hf v (h.refs ▸ z v rfl)]
  rintro (_ | ⟨m, p, k⟩) (_ | ⟨m', j⟩) z <;> try exact z.elim
  · subst z
    exact .pure ⟨rfl, { h with
      keys := rfl
      cards := by simp [h.cards, Except.toOption, Except.map]
      jobs := List.rel_append h.jobs (.cons .none .nil) }, rfl, rfl⟩
  · obtain ⟨rfl, y, z⟩ := z
    exact .pure ⟨rfl, { h with
      keys := rfl
      cards := by simp [h.cards, Except.toOption, Except.map, z]
      jobs := List.rel_append h.jobs (.cons (.some y) .nil) }, rfl, rfl⟩

theorem Under.dud (c : Cfg) {f : Web K → Party K St SK (Bytes × Waiting St × Raid.Kind)}
    (hf : ∀ v, (f v).run = pure (.error .malformed)) :
    Bis (Unopened s t) (s.begin c f) ((w.dud c).sim (Duo.onto (Shop.step shape)) t) :=
  h.begin shape c (Duo.onto_game ..) fun v _ => by rw [hf]; exact .pure rfl

theorem Under.test (c : Cfg) (a pw r) (k : Bool → Raid.Kind) (hk : ∀ st, ¬ (k st matches .set _))
    (hs : ∀ m (p : Waiting St) st, Same s.made ⟨c.tenant, m, p, k st⟩ ⟨p, pw, .inr (r, st)⟩) :
    Bis (Unopened s t) (s.begin c fun v => Prod.map id (Prod.map id k) <$> verify shape v a pw r)
      ((w.opens (Duo.game (RG := Rogue.Ans) (.verify c a pw r)) c a r false).sim (Duo.onto (Shop.step shape)) t) := by
  refine h.begin shape c (Duo.onto_game ..) fun v e => ?_
  rw [map_eq_pure_bind]
  refine Bis.bind (ends_verify shape v a pw r e) ?_
  rintro (_ | ⟨m, p, st⟩) _ ⟨rfl, z⟩
  · exact .pure rfl
  · obtain ⟨x, y⟩ := z _ rfl
    exact .pure ⟨rfl, hs .., by simp only [card, ← x, ← y]; simpa using hk st⟩

theorem Under.enrol [Raid.Channel] (c : Cfg) (a s₀ s₁) :
    Bis (Unopened s t) (Raid.Site.step shape rates false (.enrol c a s₀ s₁) s)
      ((w.enrol c a s₀ s₁).sim (Duo.onto (Shop.step shape)) t) := by
  have p : w.site.pw = s.pw := by rw [h.site]; rfl
  simp only [Raid.Site.step, Mask.enrol, p]
  by_cases e₁ : s₁.length = 32
  swap
  · rw [show s.pw.filter (fun _ => decide (s₁.length = 32)) = none by simp [e₁]]
    exact h.dud shape c fun _ => by simp only [check, e₁, and_false, decide_false]; rfl
  rcases s.pw with _ | d
  · exact h.dud shape c fun _ => by unfold check; split <;> rfl
  rw [show (some d).filter (fun _ => decide (s₁.length = 32)) = some d by simp [e₁]]
  refine h.begin shape c (Duo.onto_game ..) fun v e => ?_
  simp only [check, e₁, and_true]
  split
  swap
  · exact .pure rfl
  simp only [pure_bind, need, map_eq_pure_bind, Bool.false_eq_true, if_false]
  refine Bis.bind (ends_enrol shape v a d.2 s₀) ?_
  rintro (_ | ⟨m, p, st⟩) _ ⟨rfl, z⟩
  · exact .pure rfl
  · obtain ⟨x, y, -⟩ := z _ rfl
    exact .pure ⟨rfl, ⟨rfl, rfl⟩, by simp only [card, ← x, ← e, ← y]; rfl⟩

theorem Under.fin {j job} (g : s.jobs[j]?.join = some job) (resp rogue) :
    Bis (fun o o' => o.1 = o'.1.1 ∧ Under o.2 o'.1.2 o'.2 ∧ t.log ⊆ o'.2.log ∧
      ∀ y ∈ o.2.opened.drop s.opened.length, ∀ r, (match job.kind with
        | .named r _ => r
        | .own i .. => s.made[i]?.map (·.record)
        | .set _ => none) = some r → ∃ e ∈ o'.2.log, e.record = r ∧ e.secret = y.secret)
      ((s.close j).finish job resp rogue) ((w.fin j (card job) resp).sim (Duo.onto (Shop.step shape)) t) := by
  have := Obl.forall₂_get h.jobs j
  rw [Option.join_eq_some_iff.1 g] at this
  generalize e : t.jobs[j]? = x at this
  obtain ⟨⟨p, pw, k⟩, rfl, z, y⟩ : ∃ j', x = some (some j') ∧ Same s.made job j' := by
    cases this with | some r => cases r with | some r => exact ⟨_, rfl, r⟩
  have cs : w.jobs.set j none = (s.jobs.set j none).map (Option.map card) := by simp [h.cards, List.map_set]
  have js := Obl.forall₂_set h.jobs j .none
  simp only [Mask.fin, sim_map, Duo.onto_game, Shop.step, e, Option.join_some]
  obtain ⟨tn, m, _, k' | ⟨r, st⟩ | ⟨i, hid, st⟩⟩ := job <;> dsimp only at z y <;> subst z
  · subst y
    simp only [Raid.Site.finish, Raid.Site.close, Functor.map_map]
    refine Bis.both _ ?_
    rintro (_ | r)
    · exact ⟨rfl, { h with cards := cs, jobs := by simpa [Except.toOption] using js
                           seen := by simpa [card] using h.seen, made := by simpa [Except.toOption] using h.made
                           log := by simpa [Except.toOption] using h.log }, fun _ => id, nofun⟩
    · refine ⟨rfl, { h with cards := cs, jobs := js.imp fun _ _ z => ?_
                            seen := by simpa [card] using h.seen, made := by simp [Except.toOption, h.made, card]
                            log := fun m z => ?_ }, List.subset_append_right _ _, nofun⟩
      · cases z with
        | none => exact .none
        | some z => exact .some z.more
      · rcases List.mem_append.1 z with z | z
        · exact (h.log m z).imp fun _ u => ⟨List.mem_append_right _ u.1, u.2⟩
        · cases List.mem_singleton.1 z; exact ⟨_, .head _, rfl, rfl⟩
  all_goals
    first | subst y | obtain ⟨md, u, rfl⟩ := y
    simp only [Raid.Site.finish, Raid.Site.close, Functor.map_map]
    refine Bis.map (ends_verified ..) ?_
    rintro (_ | o) _ ⟨rfl, ac⟩
    · exact ⟨rfl, { h with cards := cs, jobs := js, opened := by simpa [Except.toOption] using h.opened
                           seen := by simpa [card, Except.toOption] using h.seen, made := by simpa [card] using h.made },
        fun _ => id, by simp [Except.toOption]⟩
    · refine ⟨rfl, { h with cards := cs, jobs := js, opened := by simp [Except.toOption, h.opened]
                            seen := ?_, made := by simpa [card] using h.made
                            log := fun m z => (h.log m z).imp fun _ u => ⟨.tail _ u.1, u.2⟩ },
        List.subset_cons_self _ _, fun y z r' v => ⟨_, .head _, ?_, ?_⟩⟩
      · simp [card, Except.toOption, h.seen, ac o rfl]
      · simp_all
      · simp only [Except.toOption, Option.toList, List.drop_left, List.mem_singleton] at z
        rw [z]

theorem Under.self [Raid.Channel] (q : Raid.Op) (hq : q matches .corrupt _ | .draw _ | .send ..) :
    Bis (fun o o' => Unopened s t o o' ∧ o.2.jobs = s.jobs ∧ o.2.made = s.made ∧ o'.2 = t) (Raid.Site.step shape rates false q s)
      ((w.self shape rates q).sim (Duo.onto (Shop.step shape)) t) := by
  simp only [Mask.self, sim_map, Duo.onto_own, Functor.map_map, h.site]
  cases q <;> simp at hq
  case corrupt i =>
    simp only [Raid.Site.step, show (core s).secrets = s.secrets from rfl]
    cases s.secrets[i]?
    · exact .pure ⟨⟨rfl, { h with site := rfl }, rfl, rfl⟩, rfl, rfl, rfl⟩
    · exact .query _ fun _ => .pure ⟨⟨rfl, { h with site := rfl }, rfl, rfl⟩, rfl, rfl, rfl⟩
  case draw =>
    simp only [Raid.Site.step, show (core s).pw = s.pw from rfl]
    split
    · exact .pure ⟨⟨rfl, { h with site := rfl }, rfl, rfl⟩, rfl, rfl, rfl⟩
    · exact .sample _ fun _ => .pure ⟨⟨rfl, { h with site := rfl }, rfl, rfl⟩, rfl, rfl, rfl⟩
  case send =>
    simp only [Raid.Site.step, Raid.Site.send, map_bind]
    refine (Bis.refl _).bind ?_
    rintro ⟨_ | _, _⟩ _ rfl <;> exact .pure ⟨⟨rfl, { h with site := rfl }, rfl, rfl⟩, rfl, rfl, rfl⟩

omit h in
theorem Unopened.hall [Raid.Channel] {u : Hall K St SK} (e : u.slipped → Clash t) (q : Raid.Op) {o : q.Ans × _} {o'}
    (c : Unopened u.site t o o') : (u.slipped || (o.2.opened.drop u.site.opened.length).any fun y =>
      u.site.made.any fun m => u.checked q = some m.record ∧ m.secret ≠ y.secret) → Clash o'.2 := by
  rw [c.2.2.1, List.drop_length, List.any_nil, Bool.or_false]
  exact fun x => by unfold Clash; rw [c.2.2.2]; exact e x
end

variable [Raid.Channel]

theorem masked_step (q) {u : Hall K St SK} {w t} (h : Under u.site w t) (e : u.slipped → Clash t) :
    Bis (fun o o' => o.1 = o'.1.1 ∧ Under o.2.site o'.1.2 o'.2 ∧ (o.2.slipped → Clash o'.2)) (u.step shape rates true q)
      ((w.step shape rates q).sim (Duo.onto (Shop.step shape)) t) := by
  have tr : w.truth = u.truth := by
    simp only [Mask.truth, Hall.truth, h.seen, List.getLast?_map, Option.map_map]; rfl
  have pw : w.site.pw = u.site.pw := by rw [h.site]; rfl
  rcases q with q | x | ⟨c, a, x⟩
  rotate_left
  · exact .pure ⟨tr.symm, h, e⟩
  · simp only [Hall.step, Mask.step, Hall.told, tr]
    rw [← id_map (Comp.sim ..)]
    refine (h.enrol shape rates c a _ _).map fun o o' z => ⟨z.1, ?_, ?_⟩ <;> dsimp only <;> split
    exacts [z.2.1, z.2.1, fun y => by unfold Clash; rw [id, z.2.2.2]; exact e y, fun y => by unfold Clash; rw [id, z.2.2.2]; exact e y]
  simp only [Hall.step, Mask.step]
  rw [← id_map (Comp.sim ..)]
  let g (o : q.Ans × Raid.Site K St SK) : Hall K St SK := ⟨o.2, u.stop, u.slipped ||
    (o.2.opened.drop u.site.opened.length).any fun y => u.site.made.any fun m => u.checked q = some m.record ∧ m.secret ≠ y.secret⟩
  have calm {c'} (z : Bis (Unopened u.site t) (Raid.Site.step shape rates false q u.site) c') :=
    z.map (f' := id) (f := fun o => (o.1, g o)) (Ψ := fun (o : q.Ans × Hall K St SK) o' =>
      o.1 = o'.1.1 ∧ Under o.2.site o'.1.2 o'.2 ∧ (o.2.slipped → Clash o'.2)) fun _ _ z => ⟨z.1, z.2.1, z.hall e q⟩
  have job (j : ℕ) : w.jobs[j]?.join = u.site.jobs[j]?.join.map card := by
    rw [h.cards, List.getElem?_map]; rcases u.site.jobs[j]? with _ | _ | _ <;> rfl
  have hit {j : ℕ} {x} (g : u.site.jobs[j]?.join = some x) (hq : u.checked q = u.checked (.reply j [])) {s' : Raid.Site K St SK}
      {t' : Shop K St} (sub : t.log ⊆ t'.log) (z : ∀ y ∈ s'.opened.drop u.site.opened.length, ∀ r, (match x.kind with
        | .named r _ => r
        | .own i .. => u.site.made[i]?.map (·.record)
        | .set _ => none) = some r → ∃ e ∈ t'.log, e.record = r ∧ e.secret = y.secret) :
      (u.slipped || (s'.opened.drop u.site.opened.length).any fun y =>
        u.site.made.any fun m => u.checked q = some m.record ∧ m.secret ≠ y.secret) → Clash t' := by
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    rintro (v | ⟨y, hy, m, hm, v, v'⟩)
    · obtain ⟨a, ha, b, hb, v⟩ := e v
      exact ⟨a, sub ha, b, sub hb, v⟩
    · obtain ⟨a, ha, x₁, x₂⟩ := h.log m hm
      obtain ⟨b, hb, y₁, y₂⟩ := z y hy m.record (by rw [hq, Hall.checked, g] at v; exact v)
      exact ⟨a, sub ha, b, hb, x₁.trans y₁.symm, by rwa [x₂, y₂]⟩
  cases q <;> dsimp only [Mask.call]
  case key =>
    refine calm (.query _ ?_)
    rintro (_ | ⟨sk, pk, kref⟩)
    · exact .pure ⟨rfl, h, rfl, rfl⟩
    refine .query _ fun k => .pure ⟨rfl, { h with site := ?_, keys := ?_, refs := ?_ }, rfl, rfl⟩
    · dsimp only; rw [h.site]; rfl
    · dsimp only; rw [h.keys]
    · cases k <;> simp [h.refs]
  case load pk kref =>
    refine calm (.query _ fun k => .pure ⟨rfl, { h with keys := ?_, refs := ?_ }, rfl, rfl⟩)
    · dsimp only; rw [h.keys]
    · cases k <;> simp [h.refs]
  case corrupt | draw | send => exact calm ((h.self shape rates _ rfl).mono fun _ _ z => z.1)
  case enrol => exact calm (h.enrol shape rates ..)
  case verify c a r =>
    refine calm ?_
    simp only [Raid.Site.step, pw]
    cases u.site.pw
    · exact h.dud shape c fun _ => rfl
    · exact h.test shape c a _ r _ (by simp) fun _ _ _ => ⟨rfl, rfl⟩
  case rekey c i =>
    refine calm (h.begin shape c (Duo.onto_game ..) fun v z => ?_)
    rw [h.seen, ← h.opened, List.getElem?_map, List.getElem?_map]
    rcases t.opened[i]? with _ | ⟨o, _⟩
    · exact .pure rfl
    simp only [Option.map_some, need, pure_bind, map_eq_pure_bind]
    refine Bis.bind (ends_rekey shape v o) ?_
    rintro (_ | ⟨m, p, st⟩) _ ⟨rfl, y⟩
    · exact .pure rfl
    · obtain ⟨x, y⟩ := y _ rfl
      exact .pure ⟨rfl, ⟨rfl, rfl⟩, by simp only [card, ← z, ← y, Option.getD_some, ← x]; rfl⟩
  case again c i g =>
    refine calm ?_
    simp only [Raid.Site.step, pw, h.made, List.getElem?_map]
    rcases x : u.site.made[i]? with _ | m
    · exact .pure ⟨rfl, h, rfl, rfl⟩
    cases u.site.pw
    · exact h.dud shape _ fun _ => rfl
    · exact h.test shape _ _ _ _ _ (by simp) fun _ _ _ => ⟨rfl, m, x, rfl⟩
  case deliver j n =>
    simp only [Raid.Site.step, job]
    rcases g : u.site.jobs[j]?.join with _ | x
    · exact .pure ⟨rfl, h, by simpa using e⟩
    simp only [Option.elim_some, Option.map_some, map_bind, sim_bind]
    refine (h.self shape rates (.send x.tenant x.msg n) rfl).bind ?_
    rintro ⟨r, s'⟩ ⟨⟨_, w'⟩, _⟩ ⟨⟨rfl, h', o₁, -⟩, o₂, o₃, rfl⟩
    dsimp only at h' o₁ o₂ o₃
    rcases r with _ | r
    · exact .pure ⟨rfl, h', by simpa [o₁] using e⟩
    simp only [sim_map, Functor.map_map]
    exact (h'.fin shape (o₂ ▸ g) r false).map fun _ _ z =>
      ⟨congrArg (fun y => Except.ok (r, y)) z.1, z.2.1, hit g rfl z.2.2.1 (o₁ ▸ o₃ ▸ z.2.2.2)⟩
  case reply j r =>
    simp only [Raid.Site.step, job]
    rcases g : u.site.jobs[j]?.join with _ | x
    · exact .pure ⟨rfl, h, by simpa using e⟩
    simp only [Option.elim_some, Option.map_some, h.site, show (core u.site).holds = u.site.holds from rfl, card]
    split
    · simp only [Functor.map_map]
      exact (h.fin shape g r _).map fun _ _ z => ⟨z.1, { z.2.1 with }, hit g rfl z.2.2.1 z.2.2.2⟩
    · exact .pure ⟨rfl, h, by simpa using e⟩
  case steal i =>
    refine calm ?_
    simp only [Raid.Site.step, h.made, List.getElem?_map]
    cases u.site.made[i]?
    exacts [.pure ⟨rfl, h, rfl, rfl⟩, .pure ⟨rfl, { h with }, rfl, rfl⟩]

variable (T : Scheme Bytes H Leak) (hard : Stretch → Bytes → Bytes → Bytes)

theorem slipped_le {Γ : Played M Leak} (st : Stand T hard Γ) {work δ} (h : Binding Γ shape work δ)
    (A : Adv M Leak _ _ α) {b} (hb : Loud.weights.Bounds A b) :
    let b' := { b.playing (2 ^ 41 * b.keys + 2 ^ 25 * b.calls) with own := b.calls }
    (hall shape rates true fun _ s => s.slipped).play T hard A true ≤ δ b'.calls (work b') := by
  intro b'
  have un : (binding shape).Untimed := fun _ _ _ => ⟨Eq, fun _ => rfl, fun _ _ _ e => e ▸ (Bis.refl _).mono
    fun _ _ e => e ▸ ⟨rfl, rfl⟩, fun _ _ _ => id, fun _ _ _ e => e ▸ rfl⟩
  have a : (hall shape rates true fun _ s => s.slipped).play T hard A true ≤ (masked shape rates α).play T hard A true := by
    refine Game.play_until T hard (g := hall shape rates true fun _ s => s.slipped) (g' := masked shape rates α)
      (fun (u : Hall ..) (x : Mask .. × Shop ..) => Under u.site x.1 x.2 ∧ (u.slipped → Clash x.2)) (fun _ => False)
      (fun _ => False) (fun _ _ => rfl) (fun _ _ => rfl)
      (.pure ⟨⟨rfl, rfl, rfl, rfl, .nil, rfl, rfl, rfl, nofun⟩, nofun⟩) nofun nofun (fun q u x z => ?_) ?_ A
    · have := (masked_step shape rates q z.1 z.2).map (f := id) (f' := fun o => (o.1.1, o.1.2, o.2))
        (Ψ := fun o o' => False ∨ False ∨ o.1 = o'.1 ∧ Under o.2.site o'.2.1 o'.2.2 ∧ (o.2.slipped → Clash o'.2.2))
        fun _ _ y => .inr (.inr y)
      rwa [id_map] at this
    · rintro _ u _ x (z | z | ⟨-, -, z⟩) j
      exacts [z.elim, z.elim, by
        obtain ⟨l, hl, l', hl', y, y'⟩ := z (@of_decide_eq_true _ (Classical.propDecidable _) j)
        exact List.any_eq_true.2 ⟨l, hl, decide_eq_true (.inr ⟨l', hl', y, fun e => y' (e ▸ rfl)⟩)⟩]
  rw [(masked_plays shape rates α ..).play T hard un st.steady st.point.choose_spec, ← st.play (binding_linear shape)] at a
  refine a.trans (h _ b' ?_)
  have z {n} : Calls ((mask shape rates).adv T hard A) (Sum.elim (fun _ => 0) fun _ => 0) n :=
    ((Cost.zero _).mono (Nat.zero_le _)).mono_weight (by rintro (_ | _ | _) <;> exact le_rfl)
  have c : Calls ((mask shape rates).adv T hard A) (Sum.elim (fun _ => 1) fun _ => 0) b.calls → _ := fun c =>
    (⟨((mask_costs shape rates lazyPrice (fun _ => 0) (fun q => 2 ^ 41 * Loud.weights.key q + 2 ^ 25 * Loud.weights.call q) 0
      (fun _ => le_rfl) (by simp [lazyPrice, Loud.weights, Raid.Op.weights])
      (fun q => le_add_left (by simp [lazyPrice, Loud.weights])) fun _ _ _ => Nat.zero_le _).some.hashes st.affords hb.hash
      (((hb.keys.smul _).add (hb.calls.smul _)).mono_weight (by rintro (_ | _ | _) <;> simp))).map _,
      z.map _, z.map _, c.map _, c.map _, hb.pos⟩ : Rogue.weights.Bounds ((fun _ => ()) <$> (mask shape rates).adv T hard A) b')
  exact c ((mask_costs shape rates {} (fun _ => 1) Loud.weights.call 1 (fun _ => le_rfl) le_rfl (fun _ => le_rfl)
    fun _ _ _ => le_rfl).some.calls hb.calls)

end Sylvanite.Pw.Web
