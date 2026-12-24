import Block.Joined.Proof.Game.Plan
/-! # The relation between the two games, and the calls of an honest party -/
noncomputable section
namespace Block.Joined
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
variable [p : Params] {Q : Caps} {α β α' β' : Type} {ks : List (ℕ × kit.Pub)}

/-- What a step keeps: the corrupt parties, the live attempts, and the names and counts of the joined game. -/
structure Frame where (C : Finset ℕ) (live : Lives) (named : ℕ → Option (Task × Named)) (count : ℕ × ℕ × ℕ)
def Frame.task (X : Frame) (sid : ℕ) : Option Task := (X.named sid).map Prod.fst
abbrev Receives (t : Task) (i : ℕ) : Prop := ∃ c ∈ t.receivers, i ∈ c.parties
/-- What party `i` holds of the session in the joined game. -/
def Frame.cut (X : Frame) (i sid : ℕ) (x : Fetched) : Fetched :=
  (X.task sid).elim x fun t => trim t (X.live sid) (Receives t i) x
abbrev Shared := (Prep × Pair) × Board rounds
structure SRel (ks : List (ℕ × kit.Pub)) (X : Frame) (z z' : Shared) : Prop where
  named' : z'.1.1.named = X.named
  count' : z'.1.1.count = X.count
  named : ∀ sid, (z.1.1.named sid).map Prod.fst = X.task sid
  count : z.1.1.count = X.count
  fetched : z'.1.1.fetched = z.1.1.fetched
  side : z'.1.1.joined = z.1.1.joined ∧ z'.1.1.coins = ks ∧ z.1.1.coins = ks
  drawn : ∀ sid t, X.task sid = some t →
    ∃ f, z.1.1.drawn sid = some f ∧ z'.1.1.drawn sid = some (kept X.C t (X.live sid) f)
  board : z'.2 = { z.2 with sent := fun a j => (z.2.sent a j).map (clear (X.live a.1.sid)) }
  quiet : ∀ a j v, z.2.sent a j = some v → X.task a.1.sid = none → v .dw = 0
def Run.Fine (X : Frame) (i : ℕ) : Run → Prop
  | .keying sid t _ => X.task sid = some t ∧ i ∈ t.S
  | .joining sid t _ listed => listed → X.task sid = some t ∧ Receives t i
  | .batch sid .. => X.task sid ≠ none
  | .online sid a .. => X.live sid a
  | .gathering .. => True
structure MRel (X : Frame) (i : ℕ) (m m' : Machine) : Prop where
  eq : m' = { m with got := fun sid new => X.cut i sid (m.got sid new) }
  fresh : ∀ sid new, X.task sid = none → m.got sid new = default
  stored : ∀ o x, m.stored o = some x → ∃ t, X.task o = some t ∧ Receives t i
  runs : ∀ n r, m.runs n = some r → Run.Fine X i r

/-- A party's program, with its calls answered. -/
def run (Q : Caps) (bad : ℕ → Prop) (i : ℕ) (p : Party α) (z : Shared) : Prog Oracle Oracle.Answer (α × Shared) :=
  p.serve (fun y z => ((protocol Q).route y).serve ((scheme Q).link bad i) z) z
theorem run_bind (bad i) (p : Party α) (k : α → Party β) (z) :
    run Q bad i (p >>= k) z = run Q bad i p z >>= fun r => run Q bad i (k r.1) r.2 := Prog.serve_bind ..
theorem run_act {bad i} (hi : ¬ bad i) (x : Act rounds Val F) (z : Shared) :
    run Q bad i (act x) z = .ret ((z.2.act bad i x).1, z.1, (z.2.act bad i x).2) := by
  show Prog.bind (Prog.bind (pure (if bad i then _ else _)) _) _ = _
  rw [if_neg hi]; rfl
/-- The first of the two games: its shared state, its answers to a party's calls, and the relation to the joined game. -/
structure Left where
  (caps : Caps) (σ : Type)
  link : (ℕ → Prop) → ℕ → (y : (Oracle ⊕ Ask) ⊕ Act rounds Val F) → σ →
    Prog Oracle Oracle.Answer (Two (Two Oracle.Answer Ask.Ans) (Act.Ans rounds) y × σ)
  S : Frame → σ → Shared → Prop
/-- The scheme's own game, with the coins `ks`. -/
abbrev own (Q : Caps) (ks : List (ℕ × kit.Pub)) : Left :=
  ⟨Q, Shared, fun bad i y z => ((protocol Q).route y).serve ((scheme Q).link bad i) z, SRel ks⟩
/-- The two programs run in lockstep from related shared states. -/
def Both (Y : Left) (X : Frame) (i : ℕ) (P : α → β → Prop) (p : Party α) (p' : Party β) : Prop := ∀ z z', Y.S X z z' →
  Lock (fun r r' => P r.1 r'.1 ∧ Y.S X r.2 r'.2) (p.serve (Y.link (· ∈ X.C) i) z) (run Y.caps (· ∈ X.C) i p' z')
/-- What the steps ask of the first game. -/
class Laws (Y : Left) : Prop where
  oracle : ∀ bad i x z, Y.link bad i (.inl (.inl x)) z = .ask x fun r => .ret (r, z)
  send : ∀ {X i}, i ∉ X.C → ∀ {a : rounds.At} {x x' : Val}, x' = clear (X.live a.1.sid) x → (X.task a.1.sid = none → x .dw = 0) →
    Both Y X i (fun _ _ => True) (act (.send a x)) (act (.send a x'))
  other : ∀ {X i}, i ∉ X.C → ∀ {x : Act rounds Val F}, (∀ a v, x ≠ .send a v) → Both Y X i Eq (act x) (act x)
  fetch : ∀ {X i}, i ∉ X.C → ∀ {m m' : Machine}, MRel X i m m' → ∀ sid t new, Both Y X i
    (fun o o' => o = none ∧ o' = none ∨ ∃ m₁ m₁', o = some m₁ ∧ o' = some m₁' ∧ MRel X i m₁ m₁' ∧ X.task sid = some t ∧
      (if new then Receives t i else i ∈ t.S) ∧ m₁.stored = m.stored) (m.fetch sid t new) (m'.fetch sid t new)
  enter : ∀ {X i}, i ∉ X.C → ∀ sid, Both Y X i Eq (Machine.enter sid) (Machine.enter sid)
/-- Marks the calls that go past the oracles. -/
def past : (Oracle ⊕ Ask) ⊕ Act rounds Val F → Bool | .inl (.inl _) => false | _ => true

namespace Both
variable {Y : Left} {X : Frame} {i : ℕ} {P : α → β → Prop} {P' : α' → β' → Prop}
theorem pure {a b} (h : P a b) : Both Y X i P (Pure.pure a) (Pure.pure b) := fun _ _ s => .ret ⟨h, s⟩
theorem bind {p p' k k'} (h : Both Y X i P p p') (hk : ∀ a b, P a b → Both Y X i P' (k a) (k' b)) :
    Both Y X i P' (p >>= k) (p' >>= k') := fun z z' s => by
  rw [run_bind, serve_seq]; exact (h z z' s).bind fun r r' e => hk _ _ e.1 _ _ e.2
theorem same {p : Party α} {k : α → Party α'} {k' : α → Party β'} (h : Both Y X i Eq p p)
    (hk : ∀ a, Both Y X i P' (k a) (k' a)) : Both Y X i P' (p >>= k) (p >>= k') := h.bind fun a _ e => e ▸ hk a
variable [Laws Y]
theorem oracles {p : Party α} (h : p.Calls past 0) : Both Y X i Eq p p := by
  induction p with
  | ret a => exact pure rfl
  | draw d k ih => exact fun z z' s => .draw d fun c => ih c (h c) z z' s
  | ask x k ih =>
    rcases x with (x | x) | x
    · intro z z' s
      show Lock _ (Prog.bind (Y.link _ i (.inl (.inl x)) z) _) _
      rw [Laws.oracle]; exact .ask x fun c => ih c (h.2 c) z z' s
    · exact absurd h.1 (by simp [past])
    · exact absurd h.1 (by simp [past])
theorem ora (x : Oracle) : Both Y X i Eq (ora x) (ora x) := oracles ⟨le_rfl, fun _ => trivial⟩
theorem send (hi : i ∉ X.C) {a : rounds.At} {x x' : Val} (e : x' = clear (X.live a.1.sid) x) (q : X.task a.1.sid = none → x .dw = 0) :
    Both Y X i (fun _ _ => True) (act (.send a x)) (act (.send a x')) := Laws.send hi e q
theorem other (hi : i ∉ X.C) {x : Act rounds Val F} (hx : ∀ a v, x ≠ .send a v) : Both Y X i Eq (act x) (act x) := Laws.other hi hx
theorem fetch (hi : i ∉ X.C) {m m' : Machine} (h : MRel X i m m') (sid t new) : Both Y X i
    (fun o o' => o = none ∧ o' = none ∨ ∃ m₁ m₁', o = some m₁ ∧ o' = some m₁' ∧ MRel X i m₁ m₁' ∧ X.task sid = some t ∧
      (if new then Receives t i else i ∈ t.S) ∧ m₁.stored = m.stored) (m.fetch sid t new) (m'.fetch sid t new) := Laws.fetch hi h sid t new
theorem enter (hi : i ∉ X.C) (sid) : Both Y X i Eq (Machine.enter sid) (Machine.enter sid) := Laws.enter hi sid
end Both
namespace Own
variable {X : Frame} {i : ℕ}
variable (hi : i ∉ X.C)
include hi
theorem send {a : rounds.At} {x x' : Val} (e : x' = clear (X.live a.1.sid) x) (q : X.task a.1.sid = none → x .dw = 0) :
    Both (own Q ks) X i (fun _ _ => True) (act (.send a x)) (act (.send a x')) := fun z z' s => by
  show Lock _ (run Q _ i _ z) _
  rw [run_act hi, run_act hi]
  refine .ret ⟨trivial, s.named', s.count', s.named, s.count, s.fetched, s.side, s.drawn, ?_, fun b j v hv => ?_⟩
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
/-- All other acts read no sent value. -/
theorem other {x : Act rounds Val F} (hx : ∀ a v, x ≠ .send a v) : Both (own Q ks) X i Eq (act x) (act x) := fun z z' s => by
  show Lock _ (run Q _ i _ z) _
  rw [run_act hi, run_act hi]
  obtain ⟨⟨b', k'⟩, d'⟩ := z'
  obtain rfl : d' = _ := s.board
  have keep {d : Board rounds} (e : d.sent = z.2.sent) :
      SRel ks X (z.1, d) ((b', k'), { d with sent := fun a j => (z.2.sent a j).map (clear (X.live a.1.sid)) }) :=
    ⟨s.named', s.count', s.named, s.count, s.fetched, s.side, s.drawn, by rw [e], e ▸ s.quiet⟩
  cases x with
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
    show Prog.bind (Prog.bind (_ <$> _) _) _ = _
    simp only [Prog.map_eq, Prog.bind_assoc]; rfl
  show Lock _ (run Q _ i _ _) _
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
  have e (z : Shared) : run Q (· ∈ X.C) i (Machine.enter sid) z = .ret ((), (z.1.1.join sid, z.1.2), z.2) := by
    show Prog.bind (Prog.bind (_ <$> (protocol Q).ideal _ _ (.join sid) z.1) _) _ = _
    rw [join_honest (bad := (· ∈ X.C)) Q sid z.1 hi]; rfl
  show Lock _ (run Q _ i _ z) _
  rw [e, e]
  exact .ret ⟨rfl, s.named', s.count', s.named, s.count, s.fetched, ⟨congrArg (insert _) s.side.1, s.side.2⟩, s.drawn, s.board, s.quiet⟩
end Own
instance : Laws (own Q ks) := ⟨fun _ _ _ _ => rfl, Own.send, Own.other, Own.fetch, Own.enter⟩
end Block.Joined
