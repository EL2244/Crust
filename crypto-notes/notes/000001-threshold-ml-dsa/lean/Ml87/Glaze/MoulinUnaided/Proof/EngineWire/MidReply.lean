import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.MidEmit
-- A copy of `MoulinUnaided.Proof.EngineWire.MidReply`, cut to what is used here, with no constant changed.
/-! # The invariant after a reply -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
variable {G : Setup} {Γ : Suite G} {L : Limits} {x x' : Core Γ} {c k : ℕ} {a b : Run G} {m : Seen G} {T : Option (Tag G)}

/-- The message opens no late commitment. -/
def Still (x x' : Core Γ) (a : Run G) (T : Option (Tag G)) : Prop :=
  (∀ t ∈ T, t.echo ≠ .final → a.party ∉ Γ.plan.late (nameOf a.dg, t.echo)) ∧ x'.vowed = x.vowed ∧ x'.opened = x.opened ∧
    x'.done = x.done ∧ x'.fours = x.fours ∧ x'.rows = x.rows
/-- The message opens a late commitment. -/
structure Late (x x' : Core Γ) (c : ℕ) (a : Run G) (t : Tag G) (v : Value G) (last : Prop) : Prop where
  ne : t.echo ≠ .final
  late : a.party ∈ Γ.plan.late (nameOf a.dg, t.echo)
  vowed : ∃ c₀ r, x.vowed ((nameOf a.dg, t.echo), a.party) = some (c₀, none) ∧ x'.vowed ((nameOf a.dg, t.echo), a.party) = some (c₀, some r)
  vowed' : ∀ p ≠ ((nameOf a.dg, t.echo), a.party), x'.vowed p = x.vowed p
  opened : x'.opened ((nameOf a.dg, t.echo), a.party) = some (view t.echo a.dg)
  opened' : ∀ p ≠ ((nameOf a.dg, t.echo), a.party), x'.opened p = x.opened p
  done : last → x'.done (nameOf a.dg, t.echo) = some (view t.echo a.dg, v)
  done' : ∀ p, (last → p ≠ (nameOf a.dg, t.echo)) → x'.done p = x.done p
  lead : t.echo ≠ .four → last ∧ t.coin = some v.1.1 ∧ x'.fours = x.fours
  four : t.echo = .four → (last ↔ Near x'.tags a.dg.1.new .four a.dg) ∧ x'.fours = if last then (a.dg.near, v.1.2) :: x.fours else x.fours
  rows : ∀ p y, x.rows p = some y → x'.rows p = some y
  rows' : ∀ p, x'.rows p ≠ none → x.rows p ≠ none ∨ t.echo = .two ∧ p.1 = cnt x.runs c + 1 ∧ a.dg.1.to.isSome
  planted : t.echo = .two → ∀ j ∈ a.dg.1.new, x'.rows (row (cnt x.runs c + 1) j) = some (nth v.2 (G.point j - 1))
structure Emitted (x x' : Core Γ) (c : ℕ) (a b : Run G) (T : Option (Tag G)) : Prop where
  runs : x'.runs = x.runs.set c b
  tags : x'.tags = T.toList ++ x.tags
  own : ∀ c' ≠ c, x'.own c' = x.own c'
  own' : ∀ t ∈ T, x'.own c = t.dealing a.party
  nonces : x'.nonces = x.nonces
  listed : ∀ c' ≠ c, x'.listed c' = x.listed c'
  seeded : ∀ h k m, x'.seeded (h, k) = some m → ∀ j ∈ G.on h, x.rows (row k j) = some (nth m (G.point j - 1))
  table : ∀ y, x'.table y ≠ none → x.table y ≠ none ∨ ∃ t ∈ T, ∃ j v, y = .inl (t.echo, a.party, j, between a.party j a.dg, v)
  seals : ∀ p y, x'.seals p = some y → x.seals p = some y ∨ ∃ t ∈ T, t.echo = .one ∧ ∃ j, p = (nameOf a.dg, a.party, j) ∧ t.dealing j = y.2
  seals' : ∀ p, x.seals p ≠ none → x'.seals p ≠ none
  sealed : ∀ t ∈ T, t.echo = .one → a.party ∈ a.dg.1.old → ∀ j ∈ a.dg.1.new.erase a.party \ G.C, x'.seals (nameOf a.dg, a.party, j) ≠ none
  toss : Still x x' a T ∨ ∃ t v last, T = some t ∧ Late x x' c a t v last

theorem home_new {t : Task G} {j} (h : j ∈ t.new) : t.to = some (G.home j) := by
  unfold Task.new at h
  rcases e : t.to with _ | ρ <;> rw [e] at h
  · cases h
  · rw [(mem_filter.1 h).2]
theorem Inv.reply (I : Inv L x) (hG : G.Ok) (P : Pre x c k a) (M : Moved a b a.dg.2.length k m T) (E : Emitted x x' c a b T) :
    Inv L x' := by
  obtain ⟨ok, mem, non, cap⟩ := P.facts I
  obtain ⟨a₀, r₀, p₀, t₀, rid₀⟩ := P.was
  have lt := (List.getElem?_eq_some_iff.1 r₀).1
  have sub (τ) (h : τ ∈ x.tags) : τ ∈ x'.tags := E.tags ▸ mem_logged.2 (.inr h)
  have sub' (τ) (h : τ ∈ T) : τ ∈ x'.tags := E.tags ▸ mem_logged.2 (.inl h)
  have split {τ} (h : τ ∈ x'.tags) : τ ∈ T ∨ τ ∈ x.tags := mem_logged.1 (E.tags ▸ h)
  have cn (c') : cnt x'.runs c' = cnt x.runs c' := E.runs ▸ cnt_set r₀ (M.party.trans p₀) (M.dg ▸ t₀) c'
  have at_c : x'.runs[c]? = some b := by rw [E.runs, List.getElem?_set_self lt]
  have other {c'} (e : c' ≠ c) : x'.runs[c']? = x.runs[c']? := by rw [E.runs, List.getElem?_set_ne e.symm]
  have len : x'.runs.length = x.runs.length := by rw [E.runs, List.length_set]
  have mine (t) (h : t ∈ T) : Mine c a.party t := ⟨(M.tag t h).1, (M.tag t h).2.1 ▸ P.ne, (M.tag t h).2.1 ▸ non⟩
  have new (t) (h : t ∈ T) (f : t.echo ≠ .final) {τ} (m : τ ∈ x.tags) (p : τ.party = a.party) (nm : nameOf τ.dg = nameOf a.dg) :
      τ.echo ≠ t.echo := P.new I ((M.tag t h).2.2.2.1 f).1 f m p nm
  have vow (p v) (h : x.vowed p = some v) : ∃ v', x'.vowed p = some v' ∧ v'.1 = v.1 := by
    rcases E.toss with q | ⟨t, v, last, -, l⟩
    · exact ⟨_, q.2.1 ▸ h, rfl⟩
    · obtain ⟨c₀, r, h1, h2⟩ := l.vowed
      by_cases e : p = ((nameOf a.dg, t.echo), a.party)
      · subst e; cases h.symm.trans h1; exact ⟨_, h2, rfl⟩
      · exact ⟨_, (l.vowed' p e).trans h, rfl⟩
  have rows (p y) (h : x.rows p = some y) : x'.rows p = some y := E.toss.elim (fun q => q.2.2.2.2.2 ▸ h) fun ⟨_, _, _, _, l⟩ => l.rows p y h
  have runs (c' : ℕ) (a') (r : x.runs[c']? = some a') : ∃ b', x'.runs[c']? = some b' ∧ b'.party = a'.party ∧ b'.dg.1 = a'.dg.1 ∧
      (a'.dg.2 ≠ [] → b'.dg.rid = a'.dg.rid) := by
    by_cases e : c' = c
    · subst e; cases r₀.symm.trans r; exact ⟨b, at_c, M.party.trans p₀, M.dg ▸ t₀, M.dg ▸ rid₀⟩
    · exact ⟨a', (other e).trans r, rfl, rfl, fun _ => rfl⟩
  have near {S d} (h : ∀ t ∈ T, t.echo = .four → t.dg.near ≠ d.near) (n : Near x'.tags S .four d) : Near x.tags S .four d := fun j hj =>
    let ⟨τ, m, r⟩ := n j hj; ⟨τ, (split m).resolve_left fun c => h τ c r.2.1 r.2.2, r⟩
  have four {τ} (m : τ ∈ x'.tags) (e : τ.echo = .four) (n : Near x'.tags τ.dg.1.new .four τ.dg) : (x'.fours.lookup τ.dg.near).isSome := by
    rcases E.toss with q | ⟨t, v, last, rfl, l⟩
    · have no (t) (h : t ∈ T) (e : t.echo = .four) : False := q.1 t h (by simp [e]) (by
        have := ((M.tag t h).2.2.2.1 (by simp [e])).2.2
        rw [e] at this ⊢; rw [mem_late hG ok, if_pos rfl]; exact ⟨this, (mem_sdiff.1 mem).2⟩)
      have m := (split m).resolve_left fun h => no τ h e
      exact q.2.2.2.2.1 ▸ (I.tags τ m).four e (near (fun t h e => (no t h e).elim) n)
    have dg := (M.tag t rfl).2.1
    by_cases s : t.echo = .four ∧ a.dg.near = τ.dg.near
    · rw [(l.four s.1).2, if_pos ((l.four s.1).1.2 (task_of_near s.2 ▸ n.congr s.2.symm)), s.2]; simp
    have m := (split m).resolve_left fun h => by cases h; exact s ⟨e, by rw [dg]⟩
    have := (I.tags τ m).four e (near (by rintro _ ⟨⟩ e' c; exact s ⟨e', dg ▸ c⟩) n)
    by_cases f : t.echo = .four
    · rw [(l.four f).2]; split_ifs
      · rw [List.lookup_cons]; split <;> simp [this]
      · exact this
    · exact (l.lead f).2.2 ▸ this
  refine ⟨fun c' a' r => ?_, fun c' le => E.nonces ▸ I.fresh c' (len ▸ le), fun τ h => ?_, fun τ h τ' h' p e f nm => ?_,
    fun e i j v y h => ?_, fun n i j y h => ?_, fun n e i k h => ?_, fun n i c h => ?_, fun n e i c r h l => ?_, fun d g h => ?_,
    fun h k m e j hj => rows _ _ (E.seeded h k m e j hj), fun s z h => ?_⟩
  · by_cases e : c' = c
    swap
    · exact (I.runs c' a' ((other e).symm.trans r)).mono (cn c') (by rw [E.nonces]) len.ge sub
        (fun τ h y => (split h).resolve_left fun h => e (y.unique (mine τ h))) (E.own c' e) vow (E.listed c' e)
    subst e
    cases at_c.symm.trans r
    have pa := M.party; have dg := M.dg
    refine ⟨dg ▸ ok, dg ▸ pa ▸ mem, fun l e => cn _ ▸ cap (by simpa [Run.Leads, dg, pa] using l) (dg ▸ e),
      fun _ => dg ▸ E.nonces ▸ P.named, fun ns n => ?_, dg ▸ pa ▸ P.filled, fun e f w => ?_, fun h => ⟨(M.kept h).1, ?_⟩,
      fun h => dg ▸ (P.past (dg ▸ h)).mono sub, fun h => absurd (dg ▸ h) P.ne, fun _ e f h => ?_⟩
    · rw [len, pa, p₀]; exact (I.runs _ a₀ r₀).nonce ns (E.nonces ▸ n)
    · obtain ⟨k', a1, a2, a3, a4, a5⟩ := M.wait e f w
      rw [dg, pa]
      refine ⟨k', a2, fun τ h y => (split h).elim (a3 τ) fun h => (P.rank τ h y).trans a1, a4, fun e' h => ⟨(a5 e' h).1, P.ne, fun s => ?_⟩⟩
      obtain ⟨t, h, e⟩ := (a5 e' h).2.2 s
      exact ⟨t, sub' t h, (M.tag t h).1, e, (M.tag t h).2.1, E.own' t h⟩
    · obtain ⟨t, h, e⟩ := (M.kept h).2
      exact ⟨t, sub' t h, (M.tag t h).1.trans pa.symm, e, (M.tag t h).2.1.trans dg.symm⟩
    · rw [dg, pa] at *
      obtain ⟨v, h1, h2⟩ := P.vows e f h
      obtain ⟨v', h3, h4⟩ := vow _ v h1
      exact ⟨v', h3, h2.trans h4.symm⟩
  · rcases split h with h' | h'
    · obtain ⟨pa, dg, -⟩ := M.tag τ h'
      refine ⟨fun e => absurd (dg ▸ e) P.ne, fun _ => ⟨c, b, at_c, M.party.trans pa.symm, by rw [dg, M.dg]⟩, dg ▸ pa ▸ P.filled,
        by rw [dg, pa]; exact E.sealed τ h', fun f l => ?_, fun e l => ?_, four h⟩ <;> rw [dg, pa] at *
      · rcases E.toss with q | ⟨t, v, last, rfl, l'⟩
        · exact absurd l (q.1 τ h' f)
        · cases h'; exact l'.opened
      · have f : τ.echo ≠ .four ∧ τ.echo ≠ .final := by simp at e; rcases e with e | e | e <;> simp [e]
        rcases E.toss with q | ⟨t, v, last, rfl, l'⟩
        · refine absurd ((mem_late hG ok).2 ⟨?_, by rwa [if_neg f.1]⟩) (q.1 τ h' f.2)
          have := (mem_sdiff.1 (head_mem l)).1
          rcases e' : τ.echo <;> simp_all [Echo.pieces, nameOf]
        · cases h'
          refine ⟨v, (l'.done (l'.lead f.1).1).trans (by rw [view, if_neg f.1]), (l'.lead f.1).2.1, fun c' n e j hj => ?_⟩
          cases non.symm.trans n
          rw [cn]; exact l'.planted e j hj
    · refine (I.tags τ h').mono (fun c a r => let ⟨b, r⟩ := runs c a r; ⟨b, r.1, r.2.1, r.2.2.2⟩) E.seals' (fun f => ?_) (fun e l => ?_) rows
        (fun _ c _ => cn c) (four h) <;> rcases E.toss with q | ⟨t, v, last, rfl, l'⟩
      · rw [q.2.2.1]
      · exact l'.opened' _ fun e => by simp only [Prod.mk.injEq] at e; exact new t rfl l'.ne h' e.2 e.1.1 e.1.2
      · rw [q.2.2.2.1]
      · refine l'.done' _ fun _ e' => ?_
        simp only [Prod.mk.injEq] at e'
        have := ((mem_late hG ok).1 l'.late).2
        rw [if_neg (by rw [← e'.2]; simp at e; rcases e with e | e | e <;> simp [e])] at this
        exact new t rfl l'.ne h' (Option.some.inj ((task_of_name e'.1 ▸ l).symm.trans this)) e'.1 e'.2
  · rcases split h with h | h <;> rcases split h' with h' | h'
    · exact Option.mem_unique h h'
    · exact absurd e.symm (new τ h f h' (p.symm.trans (M.tag τ h).1) (nm.symm.trans (by rw [(M.tag τ h).2.1])))
    · exact absurd e (new τ' h' (e ▸ f) h (p.trans (M.tag τ' h').1) (nm.trans (by rw [(M.tag τ' h').2.1])))
    · exact I.uniq τ h τ' h' p e f nm
  · rcases E.table _ h with h | ⟨t, g, j', v', e⟩
    · obtain ⟨τ, m, r⟩ := I.table e i j v y h; exact ⟨τ, sub τ m, r⟩
    · cases e; exact ⟨t, sub' t g, (M.tag t g).1, rfl, by rw [(M.tag t g).2.1]⟩
  · rcases E.seals _ _ h with h | ⟨t, g, e, j', e', d⟩
    · obtain ⟨τ, m, r⟩ := I.sealed n i j y h; exact ⟨τ, sub τ m, r⟩
    · cases e'; exact ⟨t, sub' t g, (M.tag t g).1, e, by rw [(M.tag t g).2.1], d⟩
  · have old (h : x.opened ((n, e), i) = some k) := (I.opened n e i k h).imp fun τ => And.imp_left (sub τ)
    rcases E.toss with q | ⟨t, v, last, rfl, l⟩
    · exact old (q.2.2.1 ▸ h)
    by_cases c : ((n, e), i) = ((nameOf a.dg, t.echo), a.party)
    · cases c; cases l.opened.symm.trans h
      exact ⟨t, sub' t rfl, (M.tag t rfl).1, rfl, l.ne, by rw [(M.tag t rfl).2.1], by rw [(M.tag t rfl).2.1]⟩
    · exact old ((l.opened' _ c).symm.trans h)
  · rcases E.toss with q | ⟨t, v, last, rfl, l⟩
    · exact I.pending n i c (q.2.1 ▸ h)
    by_cases e : (n, i) = ((nameOf a.dg, t.echo), a.party)
    · cases e; exact l.late
    · exact I.pending n i c ((l.vowed' _ e).symm.trans h)
  · have old (h : x.vowed ((n, e), i) = some (c, some r)) := (I.shown n e i c r h l).imp fun τ => And.imp_left (sub τ)
    rcases E.toss with q | ⟨t, v, last, rfl, l'⟩
    · exact old (q.2.1 ▸ h)
    by_cases c : ((n, e), i) = ((nameOf a.dg, t.echo), a.party)
    · cases c; exact ⟨t, sub' t rfl, (M.tag t rfl).1, rfl, l'.ne, by rw [(M.tag t rfl).2.1]⟩
    · exact old ((l'.vowed' _ c).symm.trans h)
  · have old (h : x.fours.lookup d = some g) (e : x'.done (nameOf d, .four) = x.done (nameOf d, .four)) :
      Near x'.tags d.1.new .four d ∧ ∃ v, x'.done (nameOf d, .four) = some (d, v) ∧ v.1.2 = g :=
      ⟨(I.fours d g h).1.mono sub, e ▸ (I.fours d g h).2⟩
    rcases E.toss with q | ⟨t, v, last, rfl, l⟩
    · exact old (q.2.2.2.2.1 ▸ h) (by rw [q.2.2.2.1])
    by_cases f : t.echo = .four
    swap
    · exact old ((l.lead f).2.2 ▸ h) (l.done' _ fun _ e => f (Prod.mk.inj e).2.symm)
    have keep (h : x.fours.lookup d = some g) := old h (l.done' _ fun _ e => by
      have nm := (Prod.mk.inj e).1
      have := (mem_late hG ok).1 l.late
      rw [f, if_pos rfl] at this
      obtain ⟨τ, m, p, e, nr⟩ := (I.fours d g h).1 a.party (task_of_name nm ▸ mem_sdiff.2 this)
      exact new t rfl l.ne m p ((name_of_near nr).trans nm) (e.trans f.symm))
    rw [(l.four f).2] at h
    split_ifs at h with la
    swap
    · exact keep h
    by_cases e : d = a.dg.near
    · subst e
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      have := l.done la
      rw [f, view, if_pos rfl] at this
      exact ⟨near_task a.dg ▸ ((l.four f).1.1 la).congr (Digest.near_near _).symm, v, nameOf_near a.dg ▸ this, h⟩
    · exact keep (by rwa [List.lookup_cons, show (d == a.dg.near) = false by simpa using e] at h)
  · have old (h : x.rows s ≠ none) : ∃ (c : ℕ) (b : Run G), x'.runs[c]? = some b ∧ b.Leads ∧ b.dg.1.to.isSome ∧
        s.1 = cnt x'.runs c + 1 ∧ ∃ τ ∈ x'.tags, Mine c b.party τ ∧ τ.echo = .two := by
      obtain ⟨c', a', r, l, e, eq, τ, m, y⟩ := I.rows s z h
      obtain ⟨b', r', p', t', -⟩ := runs c' a' r
      exact ⟨c', b', r', by simpa [Run.Leads, p', t'] using l, t' ▸ e, cn c' ▸ eq, τ, sub τ m, p' ▸ y⟩
    rcases E.toss with q | ⟨t, v, last, rfl, l⟩
    · exact old (q.2.2.2.2.2 ▸ h)
    refine (l.rows' _ h).elim old fun ⟨e, eq, hj⟩ => ⟨c, b, at_c, ?_, M.dg ▸ hj, cn c ▸ eq, t, sub' t rfl, M.party ▸ mine t rfl, e⟩
    have := ((mem_late hG ok).1 l.late).2
    rw [if_neg (by simp [e])] at this
    rw [Run.Leads, M.dg, M.party]; exact this
end MoulinUnaided.EngineWire
