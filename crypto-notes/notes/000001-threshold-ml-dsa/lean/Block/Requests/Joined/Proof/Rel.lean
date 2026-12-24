import Block.Requests.Joined.Proof.Both
import Block.Requests.Joined.Proof.Lazy
import Block.Requests.Proof.Turn
/-! # The relation between the two games, and the steps of a party with lists -/
noncomputable section
namespace Block.Listed
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Block.Joined
open Block.Requests (τ' rounds' State lists model' protocol' wide catcher caught caught_eq turns)
open IdealSigner (Oracle)
variable [p : Params] {Q : Caps} {α β : Type} {ks : List (ℕ × kit.Pub)}

structure SRel (ks : List (ℕ × kit.Pub)) (X : Frame) (z z' : Sh) : Prop where
  named' : z'.1.1.named = X.named
  count' : z'.1.1.count = X.count
  named : ∀ sid, (z.1.1.named sid).map Prod.fst = X.task sid
  count : z.1.1.count = X.count
  fetched : z'.1.1.fetched = z.1.1.fetched
  side : z'.1.1.joined = z.1.1.joined ∧ z'.1.1.coins = ks ∧ z.1.1.coins = ks
  drawn : ∀ sid t, X.task sid = some t →
    ∃ f, z.1.1.drawn sid = some f ∧ z'.1.1.drawn sid = some (kept X.C t (X.live sid) f)
  board : z'.2 = { z.2 with sent := fun a j => (z.2.sent a j).map (cleared X.live a.1) }
  quiet : ∀ a j v, z.2.sent a j = some v → ∀ x, a.1 = .inl x → X.task x.sid = none → v.1 .dw = 0
theorem SRel.send {X : Frame} {z z' : Sh} (s : SRel ks X z z') (bad i) {a : rounds'.At} {x x'} (e : x' = cleared X.live a.1 x)
    (q : ∀ y, a.1 = .inl y → X.task y.sid = none → x.1 .dw = 0) :
    SRel ks X (z.1, (z.2.act bad i (.send a x)).2) (z'.1, (z'.2.act bad i (.send a x')).2) := by
  refine ⟨s.named', s.count', s.named, s.count, s.fetched, s.side, s.drawn, ?_, fun b j v hv => ?_⟩
  · simp only [s.board, Board.act, Option.map_eq_none_iff]
    congr 1
    split_ifs
    · funext b j
      by_cases hb : b = a
      · subst hb
        by_cases hj : j = i
        · subst hj; simp [put, e]
        · simp [put, hj]
      · simp [put, hb]
    · rfl
  · simp only [Board.act] at hv
    split_ifs at hv
    · by_cases hb : b = a
      · subst hb
        by_cases hj : j = i
        · subst hj
          simp only [put, update_self, Option.some.injEq] at hv
          exact hv ▸ q
        · exact s.quiet b j v (by simpa [put, hj] using hv)
      · exact s.quiet b j v (by simpa [put, hb] using hv)
    · exact s.quiet b j v hv
theorem link_other {X : Frame} {i} (hi : i ∉ X.C) {y : Act rounds' rounds'.V F} (hx : ∀ a v, y ≠ .send a v) {z z' : Sh} (s : SRel ks X z z') :
    Lock (fun r r' => r.1 = r'.1 ∧ SRel ks X r.2 r'.2) (link Q (· ∈ X.C) i (.inr y) z) (link Q (· ∈ X.C) i (.inr y) z') := by
  rw [link_act, link_act, if_neg hi, if_neg hi]
  obtain ⟨⟨b', k'⟩, d'⟩ := z'
  obtain rfl : d' = _ := s.board
  have keep {d : Board rounds'} (e : d.sent = z.2.sent) :
      SRel ks X (z.1, d) ((b', k'), { d with sent := fun a j => (z.2.sent a j).map (cleared X.live a.1) }) :=
    ⟨s.named', s.count', s.named, s.count, s.fetched, s.side, s.drawn, by rw [e], e ▸ s.quiet⟩
  cases y with
  | send a v => exact absurd rfl (hx a v)
  | commit a δ => exact .ret ⟨rfl, keep rfl⟩
  | follow n => exact .ret ⟨rfl, keep rfl⟩
  | release a =>
    simp only [Board.act]
    split
    · split_ifs <;> exact .ret ⟨rfl, keep rfl⟩
    · exact .ret ⟨rfl, keep rfl⟩
  | passes a =>
    by_cases h : z.2.leave i = some a ∧ z.2.Passes (· ∈ X.C) a
    · rw [Board.act, Board.act, if_pos h, if_pos (by exact h)]; exact .ret ⟨rfl, keep rfl⟩
    · rw [Board.act, Board.act, if_neg h, if_neg (by exact h)]; exact .ret ⟨rfl, keep rfl⟩
/-- A step outside the requests, on the larger board. -/
def outside (Q : Caps) : Link Sh := fun bad i y z => (wide y).serve (link Q bad i) z
def run (Q : Caps) (bad : ℕ → Prop) (i : ℕ) (p : Party α) (z : Sh) : Prog Oracle Oracle.Answer (α × Sh) := p.serve (outside Q bad i) z
theorem run_send {C : Finset ℕ} {i} (hi : i ∉ C) (a : rounds.At) (x : Val) (z : Sh) :
    run Q (· ∈ C) i (act (.send a x)) z = .ret ((), z.1, (z.2.act (· ∈ C) i (.send (Sum.inl a.1, a.2) (x, 0))).2) := by
  show Prog.bind (Prog.bind (link Q _ i (.inr (.send (Sum.inl a.1, a.2) (x, 0))) z) _) _ = _
  rw [link_act, if_neg hi]; rfl
abbrev own (Q : Caps) (ks : List (ℕ × kit.Pub)) : Left := ⟨Sh, outside Q, outside Q, SRel ks⟩
namespace Own
variable {X : Frame} {i : ℕ}
variable (hi : i ∉ X.C)
include hi
theorem send {a : rounds.At} {x x' : Val} (e : x' = clear (X.live a.1.sid) x) (q : X.task a.1.sid = none → x .dw = 0) :
    Both (own Q ks) X i (fun _ _ => True) (act (.send a x)) (act (.send a x')) := fun z z' s => by
  show Lock _ (run Q _ i _ z) (run Q _ i _ z')
  rw [run_send hi, run_send hi]
  exact .ret ⟨trivial, s.send _ i (by rw [e]; rfl) (by rintro _ ⟨⟩; exact q)⟩
/-- All other acts read no sent value. -/
theorem other {x : Act rounds Val F} (hx : ∀ a v, x ≠ .send a v) : Both (own Q ks) X i Eq (act x) (act x) := fun z z' s => by
  show Lock _ (run Q _ i _ z) (run Q _ i _ z')
  cases x with
  | send a v => exact absurd rfl (hx a v)
  | commit a δ => exact (link_other hi (y := .commit (Sum.inl a.1, a.2) δ) nofun s).bind fun _ _ h => .ret h
  | follow n => exact (link_other hi (y := .follow n) nofun s).bind fun _ _ h => .ret h
  | release a => exact (link_other hi (y := .release (Sum.inl a.1, a.2)) nofun s).bind fun _ _ h => .ret h
  | passes a => exact (link_other hi (y := .passes (Sum.inl a.1, a.2)) nofun s).bind fun _ _ h => .ret h
/-- A fetch fails in both games, or gives related machines. -/
theorem fetch {m m' : Machine} (h : MRel X i m m') (sid t new) : Both (own Q ks) X i
    (fun o o' => o = none ∧ o' = none ∨ ∃ m₁ m₁', o = some m₁ ∧ o' = some m₁' ∧ MRel X i m₁ m₁' ∧ X.task sid = some t ∧
      (if new then Receives t i else i ∈ t.S) ∧ m₁.stored = m.stored)
    (m.fetch sid t new) (m'.fetch sid t new) := fun z z' s => by
  obtain ⟨⟨b, k⟩, d⟩ := z
  obtain ⟨⟨b', k'⟩, d'⟩ := z'
  have e (b : Prep) (k d) (m : Machine) : run Q (· ∈ X.C) i (m.fetch sid t new) ((b, k), d) =
      (fun r => (r.1.map fun f => { m with got := update m.got sid (update (m.got sid) new f) }, r.2, d)) <$>
        (protocol Q).ideal (· ∈ X.C) (some i) (.fetch sid t new) (b, k) := by
    show Prog.bind (Prog.bind (Prog.bind (_ <$> _) _) _) _ = _
    simp only [Prog.map_eq, Prog.bind_assoc]; rfl
  show Lock _ (run Q _ i _ _) (run Q _ i _ _)
  rw [e, e]
  have n1 : (b.named sid).map Prod.fst = X.task sid := s.named sid
  have n2 : (b'.named sid).map Prod.fst = X.task sid := congrArg (fun n => (n sid).map Prod.fst) s.named'
  have f2 : b'.fetched = b.fetched := s.fetched
  by_cases ok : X.task sid = some t ∧ (i, sid, new) ∉ b.fetched ∧ if new then Receives t i else i ∈ t.S
  · obtain ⟨f, d1, d2⟩ := s.drawn sid t ok.1
    obtain ⟨N, e1⟩ : ∃ N, b.named sid = some (t, N) := by
      obtain ⟨⟨_, N⟩, e1, c⟩ := Option.map_eq_some_iff.1 (n1.trans ok.1); exact ⟨N, c ▸ e1⟩
    obtain ⟨N', e2⟩ : ∃ N, b'.named sid = some (t, N) := by
      obtain ⟨⟨_, N⟩, e3, c⟩ := Option.map_eq_some_iff.1 (n2.trans ok.1); exact ⟨N, c ▸ e3⟩
    have m1 : b.may (· ∈ X.C) i sid t new = some N := by rw [Prep.may, e1, Option.bind_some, if_pos ⟨rfl, hi, ok.2⟩]
    have m2 : b'.may (· ∈ X.C) i sid t new = some N' := by rw [Prep.may, e2, Option.bind_some, if_pos ⟨rfl, hi, f2 ▸ ok.2⟩]
    simp only [Prep.answer, m1, m2, Option.elim_some, show b.drawn sid = _ from d1, show b'.drawn sid = _ from d2]
    have part : i ∉ X.C ∧ (i ∈ t.S ∨ Receives t i) := ⟨hi, by have := ok.2.2; split_ifs at this; exacts [.inr this, .inl this]⟩
    refine .ret ⟨.inr ⟨_, _, rfl, rfl, ⟨?_, fun o n ho => ?_, h.stored, h.runs⟩, ok.1, ok.2.2, rfl⟩,
      s.named', s.count', s.named, s.count, congrArg (insert _) f2, s.side, fun o t' ho => ?_, s.board, s.quiet⟩
    · rw [h.eq]
      refine congrArg (fun g => ({ m with got := g } : Machine)) ?_
      funext o n
      by_cases ho : o = sid
      · subst ho
        by_cases hn : n = new
        · subst hn
          simp only [update_self, Frame.cut, ok.1, Option.elim_some]
          exact if_pos part
        · simp [hn]
      · simp [ho]
    · have : o ≠ sid := fun e => by rw [e, ok.1] at ho; cases ho
      simpa [this] using h.fresh o n ho
    · by_cases e : o = sid
      · subst e
        obtain rfl := Option.some.inj (ho.symm.trans ok.1)
        exact ⟨f, by simp [Prep.give], by simp [Prep.give]⟩
      · simpa [Prep.give, e] using s.drawn o t' ho
  · have no (b : Prep) (n : (b.named sid).map Prod.fst = X.task sid)
        (ok : ¬ (X.task sid = some t ∧ (i, sid, new) ∉ b.fetched ∧ if new then Receives t i else i ∈ t.S)) :
        b.may (· ∈ X.C) i sid t new = none := by
      rw [Prep.may]
      cases e : b.named sid with
      | none => rfl
      | some x => exact if_neg fun c => ok ⟨by rw [← n, e, ← c.1]; rfl, c.2.2⟩
    simp only [Prep.answer, no b n1 ok, no b' n2 (f2 ▸ ok), Option.elim_none]
    exact .ret ⟨.inl ⟨rfl, rfl⟩, s⟩
/-- An honest party joins in both games. -/
theorem enter (sid) : Both (own Q ks) X i Eq (Machine.enter sid) (Machine.enter sid) := fun z z' s => by
  have e (z : Sh) : run Q (· ∈ X.C) i (Machine.enter sid) z = .ret ((), (z.1.1.join sid, z.1.2), z.2) := by
    show Prog.bind (Prog.bind (link Q _ i (.inl (.inr (.join sid))) z) _) _ = _
    rw [link_join, if_neg hi]; rfl
  show Lock _ (run Q _ i _ z) (run Q _ i _ z')
  rw [e, e]
  exact .ret ⟨rfl, s.named', s.count', s.named, s.count, s.fetched, ⟨congrArg (insert _) s.side.1, s.side.2⟩, s.drawn, s.board, s.quiet⟩
end Own
instance : Laws (own Q ks) := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun hi _ _ h => Own.send hi (clear_eq h).symm fun _ => h, Own.other, Own.fetch, Own.enter⟩
/-- The steps of an attempt, with their acts caught. -/
abbrev held : Left := ⟨_, fun _ _ => catcher, fun _ _ => catcher, fun _ l l' => l' = l⟩
instance : Laws held := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ e => .ret ⟨trivial, e ▸ rfl⟩, fun _ _ _ _ _ e => .ret ⟨rfl, e ▸ rfl⟩,
  fun _ _ _ _ _ _ _ _ _ e => .ret ⟨.inl ⟨rfl, rfl⟩, e⟩, fun _ _ _ _ e => .ret ⟨rfl, e⟩⟩
variable {X : Frame} {i n : ℕ} (hi : i ∉ X.C)
include hi
theorem lock_turns {x : MoulinTracked.Signer.Slot → Command τ ⊕ In} (l) (ho : ∀ a ∈ l, ∀ hd S msg sid b, x a = .inl (.sign ⟨hd, S, msg, .attempt sid b⟩) → X.live sid b)
    (nb : ∀ a sid old S k, x a ≠ .inl (.other (.batch sid old S k))) {m m'} (h : MRel X i m m') :
    Lock (fun r r' => r'.1 = r.1 ∧ MRel X i r.2 r'.2) (turns (fun a m => caught (m.step i (Requests.run n a) (x a))) l m)
      (turns (fun a m => caught (m.step i (Requests.run n a) (x a))) l m') := by
  induction l generalizing m m' with
  | nil => exact .ret ⟨rfl, h⟩
  | cons a l ih =>
    rw [turns, turns, caught_eq, caught_eq, bind_map_left, bind_map_left]
    refine (step_step (Y := held) hi h (x a) (ho a List.mem_cons_self) (fun _ _ _ _ e => (nb _ _ _ _ _ e).elim) [] [] rfl).bind fun r r' e => ?_
    exact (ih (fun b hb => ho b (List.mem_cons_of_mem _ hb)) e.1.2).bind fun y y' f => .ret ⟨by rw [e.2, f.1], f.2⟩
omit hi in
theorem serve_oracles {bad} (q : Prog Oracle Oracle.Answer α) (z : Sh) :
    (q.via fun y => (.ask (.inl (.inl y)) .ret : Requests.Party' _)).serve (link Q bad i) z = (·, z) <$> q := by
  induction q with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem lock_step {s s' : State} (h : MRel X i s.1 s'.1) (e : s'.2 = s.2) (x)
    (ho : ∀ hd S msg sid l, x = .inl (.sign ⟨hd, S, msg, .inr (sid, l)⟩) → ∀ a ∈ l, X.live sid a) {z z'} (r : SRel ks X z z') :
    Lock (fun a b => (b.1.1 = a.1.1 ∧ MRel X i a.1.2.1 b.1.2.1 ∧ b.1.2.2 = a.1.2.2) ∧ SRel ks X a.2 b.2)
      ((Requests.step i n s x).serve (link Q (· ∈ X.C) i) z) ((Requests.step i n s' x).serve (link Q (· ∈ X.C) i) z') := by
  obtain ⟨m, w⟩ := s; obtain ⟨m', w'⟩ := s'; obtain rfl : w = w' := e.symm
  have as (y) (ns : ∀ r, y ≠ .inl (.sign r)) : Lock (fun a b => (b.1.1 = a.1.1 ∧ MRel X i a.1.2.1 b.1.2.1 ∧ b.1.2.2 = a.1.2.2) ∧ SRel ks X a.2 b.2)
      ((Requests.aside i n (m, w) y).serve (link Q (· ∈ X.C) i) z) ((Requests.aside i n (m', w) y).serve (link Q (· ∈ X.C) i) z') := by
    rw [Requests.aside, Requests.aside, serve_map, serve_map, serve_via, serve_via]
    exact (step_step (Y := own Q ks) hi h y (fun _ _ _ _ _ e => (ns _ e).elim) (fun _ _ _ _ _ => Own.send) z z' r).bind
      fun a b f => .ret ⟨⟨by dsimp only; rw [f.1.1], f.1.2, rfl⟩, f.2⟩
  have ro (o : Requests.Order) (y : _ → Command τ ⊕ In) (l) (ho : ∀ a ∈ o.list, ∀ hd S msg sid b, y a = .inl (.sign ⟨hd, S, msg, .attempt sid b⟩) → X.live sid b)
      (nb : ∀ a sid old S k, y a ≠ .inl (.other (.batch sid old S k))) : Lock (fun a b => (b.1.1 = a.1.1 ∧ MRel X i a.1.2.1 b.1.2.1 ∧ b.1.2.2 = a.1.2.2) ∧ SRel ks X a.2 b.2)
      ((Requests.round i n (m, w) o y l).serve (link Q (· ∈ X.C) i) z) ((Requests.round i n (m', w) o y l).serve (link Q (· ∈ X.C) i) z') := by
    rw [Requests.round, Requests.round, serve_seq, serve_seq, serve_oracles, serve_oracles, bind_map_left, bind_map_left]
    refine (lock_turns (n := n) hi o.list ho nb h).bind fun ⟨a, u⟩ ⟨a', u'⟩ ⟨e, f⟩ => ?_
    obtain rfl : a = a' := e.symm
    dsimp only
    cases c : Requests.placeOf o (Requests.sends a) with
    | none => exact .ret ⟨⟨rfl, f, rfl⟩, r⟩
    | some q =>
      have put {z z'} (r : SRel ks X z z') (v) : Lock (fun a b => SRel ks X a.2 b.2) (link Q (· ∈ X.C) i (.inr (.send q (0, v))) z)
          (link Q (· ∈ X.C) i (.inr (.send q (0, v))) z') := by
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 c
        rw [link_act, link_act, if_neg hi, if_neg hi]; exact .ret (r.send _ i rfl nofun)
      cases Requests.follows a with
      | none => exact (put r _).bind fun _ _ r => .ret ⟨⟨rfl, f, rfl⟩, r⟩
      | some k => exact (link_other hi (y := .follow k) nofun r).bind fun _ _ r => (put r.2 _).bind fun _ _ r => .ret ⟨⟨rfl, f, rfl⟩, r⟩
  have sp : m'.spent = m.spent := by rw [show m' = _ from h.eq]
  rcases x with c | x | y
  · by_cases s : ∃ hd S msg sid l, c = .sign ⟨hd, S, msg, .inr (sid, l)⟩
    · obtain ⟨hd, S, msg, sid, l, rfl⟩ := s
      simp only [Requests.step, sp]
      split_ifs
      · exact ro _ _ _ (by rintro a ha _ _ _ _ _ ⟨⟩; exact ho _ _ _ _ _ rfl a ha) nofun
      · exact .ret ⟨⟨rfl, h, rfl⟩, r⟩
    · rw [Requests.step, Requests.step]
      any_goals exact fun _ _ _ _ _ e => s ⟨_, _, _, _, _, e⟩
      cases e : Requests.plain c
      · exact .ret ⟨⟨rfl, h, rfl⟩, r⟩
      · refine as _ ?_
        rintro _ ⟨⟩; unfold Requests.plain at e; split at e <;> cases e
  · exact as _ nofun
  · simp only [Requests.step]
    cases w n
    exacts [.ret ⟨⟨rfl, h, rfl⟩, r⟩, ro _ _ _ nofun nofun]
end Block.Listed
