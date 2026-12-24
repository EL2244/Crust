import Pingo.Game.Wire.Step.RevealExposeClosing

/-! # Pingo: the state after an opening -/
noncomputable section
namespace Pingo.Game.Expose
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {X : Ctx Γ} {h : Ghost Γ} {s s' : Mir Γ} {L L' : Rec Γ} {J : Job Γ} {p : Place Γ} {r : Option Cells}

theorem Closes.quiet (c : Closes J X s L p r) (q : Quiet X.C s L s' L') : Closes J X s' L' p r := by
  obtain ⟨t, cs, l, b, rfl⟩ := q.form
  cases r with
  | none => exact fun o => (c o).imp fun _ k => k.mono q.record
  | some r =>
    obtain ⟨a, b, sum, sd, gs, gc, e⟩ := c
    exact ⟨a, b, sum, sd, gs.mono q.record, fun a => (gc a).mono q.record, e⟩
theorem shutBut_quiet {ct} (S : ShutBut X.C s ct p) (q : Quiet X.C s L s' L') : ShutBut X.C s' ct p := by
  have e := q.place
  obtain ⟨t, cs, l, b, rfl⟩ := q.form
  intro c j ne rp gt
  exact S c j ne rp fun y hy => gt y (e ▸ hy)

/-- The place is ready to open. -/
structure Ripe (J : Job Γ) (X : Ctx Γ) (s : Mir Γ) (p : Place Γ) : Prop where
  place : s.ledger.place J.ct = some (J.pid, J.b, J.Y)
  replied : s.book.replied J.ct p
  closed : ¬ s.book.opened J.ct p
  gated : p ∈ Γ.keepers J.b → ∀ l, J.Y.S l ∉ X.C → ¬ Γ.Active J.b l → s.book.gated J.ct l p
theorem Ripe.quiet (R : Ripe J X s p) (q : Quiet X.C s L s' L') : Ripe J X s' p := by
  have e := q.place
  obtain ⟨t, cs, l, b, rfl⟩ := q.form
  exact ⟨e ▸ R.place, R.replied, R.closed, R.gated⟩
theorem Ripe.allowed (R : Ripe J X s p) (K : J.Known X h s L) (H : X.Held h s L) (c : Closes J X s L p r) :
    s.ledger.Allows X.C s.truth.tapes s.truth.pick (.opens J.ct p (r.map (J.msg, ·))) := by
  refine ⟨(H.names.replied _ _).1.1 R.replied, _, R.place, ?_, fun k l hl ac => (H.names.gated _ _ _).1 (R.gated k l hl ac), fun u => ?_⟩
  · rintro ⟨ct, Y, z, e, m⟩
    cases place_ext e R.place
    cases H.legal.bind_unique e R.place (H.legal.opens_bind m) ((H.names.replied _ _).2 R.replied).1
    exact R.closed ((H.names.opened _ _).1.2 ⟨z, m⟩)
  · cases r with
    | none => cases u
    | some r =>
      obtain ⟨lv, bd, -⟩ := c
      obtain ⟨-, lst, j, y, Y, e, -, -, -, -, -, ts⟩ := H.names.live _ _ lv
      cases K.layout.symm.trans e
      refine ⟨ts _ K.lt, fun l hl => ⟨(H.names.bound _ _).1.1 (bd l hl).1, fun ac ne => ?_⟩⟩
      obtain ⟨z, m⟩ := (H.names.opened _ _).1.1 ((bd l hl).2 ac ne)
      exact ⟨_, _, z, R.place, m⟩

/-- The true game after the opening. -/
def next (J : Job Γ) (X : Ctx Γ) (t : Truth Γ) (p : Place Γ) : Option Cells → Truth Γ
  | none => t
  | some c => { t with
      pick := update t.pick J.pid (update (t.pick J.pid) J.b fun k => if k < J.Y.size then
        (pickOn X.g X.p.key J.mu (nonceCells X.p.key t J.pid J.b p k + c k)).map (·.c) else none)
      msgs := J.msg :: t.msgs }
theorem yields (K : J.Known X h s L) (H : X.Held h s L) (pl : s.ledger.place J.ct = some (J.pid, J.b, J.Y)) :
    Yields X.g (truth X.C X.p.key X.part s.ledger (.opens J.ct p (r.map (J.msg, ·))) s.truth)
      ((s.truth.sd J.pid J.b p, s.truth.pad J.pid J.b p), next J X s.truth p r) := by
  cases r with
  | none => exact opens_none pl
  | some c =>
    obtain ⟨o, o', u, v, e⟩ := K.digests
    have := opens_some (g := X.g) (C := X.C) (key := X.p.key) (part := X.part) (t := s.truth) (j := p) pl J.msg c
    rwa [← H.tabs.hashes _ _ u, ← H.tabs.hashes _ _ v, ← e] at this
theorem alike_next {t : Truth Γ} : t.Alike (next J X t p r) := by cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem alters_next {t : Truth Γ} {l : Ledger Γ} (pl : l.place J.ct = some (J.pid, J.b, J.Y)) :
    Alters l (.opens J.ct p (r.map (J.msg, ·))) t (next J X t p r) := by
  cases r with
  | none => exact ⟨rfl, rfl, fun _ _ _ _ => .inl rfl, nofun, fun _ _ _ => .inl rfl, fun _ _ _ _ => .inl rfl, fun _ _ _ => .inl rfl,
      fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ => .inl⟩
  | some c =>
    refine ⟨rfl, rfl, fun _ _ _ _ => .inl rfl, nofun, fun _ _ _ => .inl rfl, fun _ _ _ _ => .inl rfl, fun _ _ _ => .inl rfl,
      fun _ _ => .inl rfl, fun pid b => ?_, fun m hm => (List.mem_cons.1 hm).symm.imp_right fun e => ⟨J.ct, p, c, by subst e; rfl⟩⟩
    by_cases e : pid = J.pid
    · subst e
      by_cases e : b = J.b
      · subst e; exact .inr ⟨_, _, _, _, rfl, pl⟩
      · exact .inl (by simp only [next, update_self, update_of_ne e])
    · exact .inl (by simp only [next, update_of_ne e])

/-- The mirror after the opening, with the table `t`. -/
def after (J : Job Γ) (X : Ctx Γ) (s : Mir Γ) (p : Place Γ) (r : Option Cells) (t : Tab (Ora.Ans (Γ := Γ))) : Mir Γ :=
  { s with
    book := { s.book with table := t, opened := fun c l => s.book.opened c l ∨ (c, l) = (J.ct, p) }
    ledger := ⟨.opens J.ct p (r.map (J.msg, ·)), (s.truth.sd J.pid J.b p, s.truth.pad J.pid J.b p)⟩ :: s.ledger
    truth := next J X s.truth p r }
theorem held_after (R : Ripe J X s p) (K : J.Known X h s L) (H : X.Held h s L) (nb : ¬ Broken X.C s L) (S : ShutBut X.C s J.ct p)
    (c : Closes J X s L p r) (i : L.Idle X.g L') {t}
    (cm : t (.other (.digest (.commit J.pid J.b (J.Y.S p) (s.truth.sd J.pid J.b p)))) = some (s.book.cm J.pid J.b p))
    (pads : ∀ k < J.Y.size, t (.other (.pad J.pid J.b (J.Y.S p) (s.truth.sd J.pid J.b p) k)) = some (s.truth.pad J.pid J.b p k))
    (rest : ∀ z, z ≠ .other (.digest (.commit J.pid J.b (J.Y.S p) (s.truth.sd J.pid J.b p))) →
      (∀ k < J.Y.size, z ≠ .other (.pad J.pid J.b (J.Y.S p) (s.truth.sd J.pid J.b p) k)) → t z = s.book.table z) :
    X.Held h (after J X s p r t) L' ∧ Shut X.C (after J X s p r t) ∧ Change X.C (J.opens p) s L h (after J X s p r t) L' h := by
  have ok := R.allowed K H c
  have T : Tabs X.g X.C X.p.key (after J X s p r t) L' :=
    (H.tabs.plain i).on_opens H.legal ok R.place rfl alike_next ⟨rfl, rfl, rfl, rfl⟩ cm pads rest
  have c₁ := Change.push (V := J.opens p) (h := h) (s.truth.sd J.pid J.b p, s.truth.pad J.pid J.b p) H.lawful ok
    (alters_next (X := X) R.place) (.inr ⟨_, rfl⟩) i.record
  have keep z a (e : s.book.table z = some a) : t z = some a := by
    by_cases e₁ : z = .other (.digest (.commit J.pid J.b (J.Y.S p) (s.truth.sd J.pid J.b p)))
    · subst e₁; exact cm.trans (congrArg some ((T.value cm).trans (H.tabs.value e).symm))
    by_cases e₂ : ∃ k < J.Y.size, z = .other (.pad J.pid J.b (J.Y.S p) (s.truth.sd J.pid J.b p) k)
    · obtain ⟨k, hk, rfl⟩ := e₂; exact (pads k hk).trans (congrArg some ((T.value (pads k hk)).trans (H.tabs.value e).symm))
    · rw [rest z e₁ fun k hk q => e₂ ⟨k, hk, q⟩, e]
  have ch : Change X.C (J.opens p) s L h (after J X s p r t) L' h := c₁.trans (Change.book (B := (after J X s p r t).book) c₁.lawful
    (table := keep) (opened := fun c j => ⟨.inl, fun m => m.imp_right fun e => by cases e; exact ⟨none, none, rfl⟩⟩))
  have pl : (after J X s p r t).ledger.place J.ct = some (J.pid, J.b, J.Y) := ch.legal.place_later ch.suffix R.place
  have head : (after J X s p r t).ledger.Has (.opens J.ct p (r.map (J.msg, ·))) := has_cons.2 (.inl rfl)
  refine ⟨⟨by cases r <;> exact H.fine, T, H.names.frame ch (opened := ?_) (closed := ?_) (picks := ?_)⟩, fun ct j rp gt => ?_, ch⟩
  · rintro ct j x ⟨z, ⟨⟩⟩ -
    exact iff_of_true (.inr rfl) ⟨_, head⟩
  · rintro ct j x ⟨z, ⟨⟩⟩ y hy o
    cases pl.symm.trans hy
    cases r with
    | some r => exact .inl ⟨_, _, head⟩
    | none =>
      obtain ⟨a, k⟩ := c fun l hl ac ne => (o l hl ac).resolve_right fun e => ne (Prod.mk.inj e).2
      exact .inr ⟨_, _, _, _, p, a, K.content.mono i.record, k.mono i.record⟩
  · rintro ct j z ⟨z', ⟨⟩⟩ n y hy
    cases pl.symm.trans hy
    have e := (has_cons.1 n.1).resolve_right n.2
    cases r with
    | none => cases e
    | some r =>
      cases e
      obtain ⟨lv, bd, sum, sd, gs, gc, e⟩ := c
      refine ⟨fun l hl ac => (Classical.em (l = p)).elim (fun q => .inr (q ▸ rfl)) fun q => .inl ((bd l hl).2 ac q), ⟨_, _, _, _, sum, sd,
        K.content.mono i.record, gs.mono i.record, fun a => (gc a).mono i.record, lv, fun k hk => ?_⟩, fun l hl => ?_⟩
      · simp only [after, next, update_self, if_pos hk, e k hk]
      · obtain ⟨-, n, m, a, d⟩ := H.names.ready_of_bound (H.single nb) R.place K.content ((H.names.bound _ _).1.1 (bd l hl).1)
        exact ⟨n, m, a, d.inj K.digests fun u => nb (.inl (.inr (.inr (.inl u))))⟩
  · by_cases e : (ct, j) = (J.ct, p)
    · exact .inr e
    · exact .inl (S ct j e rp fun y hy => gt y (ch.legal.place_later ch.suffix hy))
end Pingo.Game.Expose
