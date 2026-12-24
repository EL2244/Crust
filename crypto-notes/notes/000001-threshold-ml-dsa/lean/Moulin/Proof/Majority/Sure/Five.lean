import Moulin.Proof.Majority.Sure.Patch
open Moulin Moulin.Proof MoulinUnaided.Box MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.StrongWin
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.FirmUp (Book Plea Entry)
open Moulin.Proof.Real.Firm.Scribe (Sure Shown shown_step)
open MoulinUnaided.Box.KeepWave (led_iff)
variable {G : Setup} {D : Owed} {s : Box.State G} {a b : Request G} {c c' : ℕ} {κ K : Tally G} {l : Book} {u : Run G} {y : Tn → F}
  {ts : Tn → Option Covered} {d : Key G} {p : Long}

abbrev spot (u : Run G) (a : Request G) (y : Tn → F) : Key G := (u.parties, a.run, .four y :: a.seen)
abbrev own (a : Request G) (ts : Tn → Option Covered) (y : Tn → F) : Long := vec (field (.four y :: a.seen) (fifth a ts y))
def bump (K : Tally G) (d : Key G) (j : Party G) (v : Long) : Tally G := update K d (insert j (K d).1, (K d).2 + v)
structure Waits (s : Box.State G) (c : ℕ) (u : Run G) (a : Request G) (ts : Tn → Option Covered) : Prop where
  (wave : s.requests[c]? = some a) (run : s.runs[a.run]? = some u) (tries : a.attempts = .four ts)
theorem Waits.answer (W : Waits s c u a ts) : Box.answer (.turn c (.four y)) s = pure (some (fifth a ts y), s.request c (closed y a)) := by
  simp only [Box.answer, State.inRequest, W.wave, Option.elim, State.inRun, W.run, State.turn, W.tries]; rfl
theorem Waits.form (W : Waits s c u a ts) (I : Lone s) :
    (∃ y y', a.seen = .three y' :: .two y :: a.start) ∧ ∀ i, (ts i).isSome → (a.picks i).isSome := by
  cases I.form a (List.mem_of_getElem? W.wave) with
  | four h1 h2 h3 => cases W.tries.symm.trans h1; exact ⟨⟨_, _, h2⟩, h3⟩
  | two h | ended h | three h | done h => cases W.tries.symm.trans h
theorem Waits.alone (W : Waits s c u a ts) (I : Lone s) (hb : s.requests[c']? = some b) (e₁ : b.party = a.party) (e₂ : b.run = a.run)
    (e : b.seen = a.seen ∨ b.seen = .four y :: a.seen) : c' = c := by
  obtain ⟨⟨y₁, y₂, ea⟩, -⟩ := W.form I
  obtain ⟨_, _, _, _, _, _, eb, -⟩ := I.start b (List.mem_of_getElem? hb)
  refine I.same hb W.wave e₁ e₂ ?_
  rw [ea] at e
  cases I.form b (List.mem_of_getElem? hb) with
  | two _ h => rw [h, eb] at e; rcases e with e | e <;> cases e
  | ended _ h | three _ h => rw [h] at e; rcases e with e | e <;> cases e
  | four _ h | done _ h => rw [h] at e; rcases e with e | e <;> simp_all
theorem Waits.unsent (W : Waits s c u a ts) (I : Lone s) : a.party ∉ senders s (spot u a y) := fun h => by
  obtain ⟨-, -, b, hb, e₁, e₂, e₃⟩ := mem_filter.1 h
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
  cases W.alone I hn e₁ e₂ (.inr e₃)
  cases hn.symm.trans W.wave
  simpa using congrArg List.length e₃
theorem Books.waits (B : Books D κ K s l) (h : D c = some (y, p)) : ∃ u a ts, Waits s c u a ts ∧ lead u.parties = some a.party ∧
    κ (spot u a y) = (insert a.party (K (spot u a y)).1, (K (spot u a y)).2 + (p - own a ts y)) :=
  let ⟨u, a, ts, h1, h2, h3⟩ := B.owed c y p h; ⟨u, a, ts, ⟨(led_iff.1 h1).1, (led_iff.1 h1).2.1, h2⟩, (led_iff.1 h1).2.2, h3⟩
theorem Books.held_eq (B : Books D κ K s l) (W : Waits s c u a ts) (hl : lead u.parties = some a.party) {y' p u' a'}
    (hl' : s.led c' = some (u', a')) (e : spot u a y = spot u' a' y') (_ : D c' = some (y', p)) : c' = c := by
  obtain ⟨h1, h2, h3⟩ := led_iff.1 hl'
  simp only [Prod.mk.injEq, List.cons.injEq] at e
  exact W.alone (y := y) B.lone h1 (Option.some.inj (h3.symm.trans (e.1 ▸ hl))) e.2.1.symm (.inl e.2.2.2.symm)
theorem Books.upper (B : Books D κ K s l) (f : Four d.2.2) : (κ d).1 = senders (patch D s) d := by
  have mem (j) : j ∈ senders (patch D s) d ↔ j ∈ senders s d ∨
      ∃ c y p u a, D c = some (y, p) ∧ s.led c = some (u, a) ∧ d = spot u a y ∧ j = a.party := by
    rw [senders, senders, mem_filter, mem_filter]
    simp only [mem_univ, true_and, patch_runs]
    constructor
    · rintro ⟨h, b, hb, rfl, e₂, e₃⟩
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
      rw [patch_at] at hn
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hn
      rcases e : D n with _ | ⟨y, p⟩ <;> simp only [e, Option.elim] at e₂ e₃ ⊢
      · exact .inl ⟨h, a, List.mem_of_getElem? ha, rfl, e₂, e₃⟩
      obtain ⟨u, a', ts, h1, -⟩ := B.owed n y p e
      cases ha.symm.trans (led_iff.1 h1).1
      rw [← e₂, show (closed y a).run = a.run from rfl, (led_iff.1 h1).2.1] at h
      exact .inr ⟨n, y, p, u, a, e, h1, Prod.ext (Option.some.inj h).symm (Prod.ext e₂.symm e₃.symm), rfl⟩
    · rintro (⟨h, b, hb, e₁, e₂, e₃⟩ | ⟨n, y, p, u, a, e, h1, rfl, rfl⟩)
      · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
        obtain ⟨b', hb', e⟩ := B.keeps.old n b hn (.inr (e₃ ▸ f))
        exact ⟨h, b', List.mem_of_getElem? hb', (core_eq e).1.trans e₁, (core_eq e).2.1.trans e₂, (core_eq e).2.2.2.1.trans e₃⟩
      · exact ⟨by rw [(led_iff.1 h1).2.1]; rfl, closed y a,
          List.mem_of_getElem? (i := n) (by rw [patch_at, (led_iff.1 h1).1, e]; rfl), rfl, rfl, rfl⟩
  ext j
  rw [mem, ← B.sent d f]
  by_cases h : ∃ c y p u a, D c = some (y, p) ∧ s.led c = some (u, a) ∧ d = spot u a y
  · obtain ⟨c, y, p, u, a, e, h1, rfl⟩ := h
    obtain ⟨u', a', ts, h2, h3, h4⟩ := B.owed c y p e
    cases h1.symm.trans h2
    rw [h4, mem_insert, or_comm]
    refine or_congr_right ⟨fun e' => ⟨c, y, p, u, a, e, h1, rfl, e'⟩, fun ⟨c', y', p', u', a', e', h5, h6, h7⟩ => ?_⟩
    cases B.held_eq ⟨(led_iff.1 h1).1, (led_iff.1 h1).2.1, h3⟩ (led_iff.1 h1).2.2 h5 h6 e'
    cases h1.symm.trans h5
    exact h7
  · rw [B.free d f fun c y p u a e h1 h2 => h ⟨c, y, p, u, a, e, h1, h2⟩]
    exact (or_iff_left fun ⟨c, y, p, u, a, e, h1, h2, _⟩ => h ⟨c, y, p, u, a, e, h1, h2⟩).symm
theorem Books.hold (B : Books D κ K s l) (W : Waits s c u a ts) (hc : D c = none) (hl : lead u.parties = some a.party) (p) :
    Books (update D c (some (y, p))) (bump κ (spot u a y) a.party (p - own a ts y)) K s l := by
  have off {c' y' p' u' a'} (e : D c' = some (y', p')) (h : s.led c' = some (u', a')) : spot u a y ≠ spot u' a' y' := fun n => by
    cases B.held_eq W hl h n e; cases hc.symm.trans e
  have led : s.led c = some (u, a) := led_iff.2 ⟨W.wave, W.run, hl⟩
  refine ⟨B.lone, B.shown, B.sent, fun c' y' p' e => ?_, fun d f h => ?_, B.counted⟩
  · by_cases n : c' = c
    · subst n
      rw [update_self] at e; cases e
      exact ⟨u, a, ts, led, W.tries, by rw [bump, update_self, B.free (spot u a y) trivial fun _ _ _ _ _ => off]⟩
    · rw [update_of_ne n] at e
      obtain ⟨u', a', ts', h1, h2, h3⟩ := B.owed c' y' p' e
      exact ⟨u', a', ts', h1, h2, (update_of_ne (off e h1).symm ..).trans h3⟩
  · refine (update_of_ne (h c y p u a (update_self ..) led) ..).trans (B.free d f fun c' y' p' u' a' e => h c' y' p' u' a' ?_)
    rwa [update_of_ne fun n : c' = c => by rw [n, hc] at e; cases e]
theorem Books.turned (B : Books D κ K s l) (W : Waits s c u a ts)
    (hl : lead u.parties = some a.party → u.parties \ G.C ⊆ insert a.party (K (spot u a y)).1) (v m s₁) :
    let s' := s.request c (closed y a)
    Lone s' ∧ Shown s' ∧ (∀ d, Four d.2.2 → (bump K (spot u a y) a.party v d).1 = senders s' d) ∧
    (∀ e ∈ FirmUp.adds (.turn c (.four y)) (some m) s s₁ l, e.counted → Complete s' e) ∧ ∀ c' ≠ c, s'.led c' = s.led c' := by
  intro s'
  have go : Went (.turn c (.four y)) s s' := by have := went (x := .turn c (.four y)) trivial s; rw [W.answer] at this; exact this
  have sh : Shown s' := by have := shown_step (.turn c (.four y)) s B.shown; rw [W.answer] at this; exact this
  have k := go.keeps B.lone
  have lt := (List.getElem?_eq_some_iff.1 W.wave).1
  have here : s'.requests[c]? = some (closed y a) := List.getElem?_set_self lt
  have other {n} (h : n ≠ c) : s'.requests[n]? = s.requests[n]? := List.getElem?_set_ne h.symm
  have sent (d : Key G) (f : Four d.2.2) (j) : j ∈ senders s' d ↔ j ∈ senders s d ∨ d = spot u a y ∧ j = a.party := by
    simp only [senders, mem_filter, mem_univ, true_and, go.1]
    constructor
    · rintro ⟨h, b, hb, rfl, e₂, e₃⟩
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
      by_cases e : n = c
      · cases (e ▸ hn).symm.trans here
        rw [← e₂, show (closed y a).run = a.run from rfl, W.run] at h
        exact .inr ⟨Prod.ext (Option.some.inj h).symm (Prod.ext e₂.symm e₃.symm), rfl⟩
      · exact .inl ⟨h, b, List.mem_of_getElem? (other e ▸ hn), rfl, e₂, e₃⟩
    · rintro (⟨h, b, hb, e₁, e₂, e₃⟩ | ⟨rfl, rfl⟩)
      · obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
        obtain ⟨b', hb', e⟩ := k.old n b hn (.inr (e₃ ▸ f))
        exact ⟨h, b', List.mem_of_getElem? hb', (core_eq e).1.trans e₁, (core_eq e).2.1.trans e₂, (core_eq e).2.2.2.1.trans e₃⟩
      · exact ⟨by rw [W.run]; rfl, _, List.mem_of_getElem? here, rfl, rfl, rfl⟩
  refine ⟨go.lone B.lone, sh, fun d f => Finset.ext fun j => ?_, fun e he n => ?_, fun n h => by simp only [State.led, other h, go.1]⟩
  · rw [sent d f, ← B.sent d f]
    by_cases e : d = spot u a y
    · subst e; simp [bump, or_comm]
    · simp [bump, e]
  have old (h : e ∈ l) := k.complete (B.counted e h n)
  simp only [FirmUp.adds] at he
  split at he
  swap; · exact old he
  rename_i u' a' led
  obtain ⟨h1, h2, h3⟩ := led_iff.1 led
  cases h1.symm.trans W.wave
  cases h2.symm.trans W.run
  simp only [W.tries] at he
  split_ifs at he with o
  swap; · exact old he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  split_ifs at n old ⊢ with q
  swap; · exact old he'
  obtain ⟨w, hw, t⟩ := B.shown a (List.mem_of_getElem? W.wave)
  cases W.run.symm.trans hw
  simp only [W.tries] at t
  refine ⟨u, closed y a, y, a.seen, q.1 ▸ led_iff.2 ⟨here, W.run, h3⟩, (W.form B.lone).2 _ q.2, rfl, t.1 o.1, t.2.1.1 o.2.1,
    t.2.2.1 o.2.2, fun j hj => ?_⟩
  have : j ∈ senders s' (spot u a y) := (sent (spot u a y) trivial j).2
    ((mem_insert.1 (hl h3 hj)).symm.imp (B.sent (spot u a y) trivial ▸ id) fun e => ⟨rfl, e⟩)
  obtain ⟨-, -, b, hb, e₁, e₂, e₃⟩ := mem_filter.1 this
  exact ⟨b, hb, e₁, e₂, y, e₃⟩
theorem Books.send (B : Books D κ K s l) (W : Waits s c u a ts) (hc : D c = none)
    (hl : lead u.parties = some a.party → u.parties \ G.C ⊆ insert a.party (K (spot u a y)).1) (v m s₁) :
    Books D (bump κ (spot u a y) a.party v) (bump K (spot u a y) a.party v) (s.request c (closed y a))
      (FirmUp.adds (.turn c (.four y)) (some m) s s₁ l) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := B.turned W hl v m s₁
  have ne {c' w} (e : D c' = some w) : c' ≠ c := fun n => by rw [n, hc] at e; cases e
  refine ⟨h1, h2, h3, fun c' y' p e => ?_, fun d f h => ?_, h4⟩
  · obtain ⟨u', a', ts', e1, e2, e3⟩ := B.owed c' y' p e
    refine ⟨u', a', ts', (h5 c' (ne e)).trans e1, e2, ?_⟩
    by_cases n : spot u' a' y' = spot u a y
    · simp only [bump, ← n, update_self, e3, insert_comm a.party, add_right_comm]
    · simp only [bump, update_of_ne n, e3]
  · have := B.free d f fun c' y' p u' a' e e' => h c' y' p u' a' e ((h5 c' (ne e)).trans e')
    by_cases n : d = spot u a y
    · subst n; simp only [bump, update_self, this]
    · simp only [bump, update_of_ne n, this]
theorem Books.release (B : Books D κ K s l) (W : Waits s c u a ts) (hc : D c = some (y, p))
    (hl : u.parties \ G.C ⊆ insert a.party (K (spot u a y)).1) (v m s₁) {κ'} (h0 : κ' (spot u a y) = bump K (spot u a y) a.party v (spot u a y))
    (h1 : ∀ d ≠ spot u a y, κ' d = κ d) : Books (update D c none) κ' (bump K (spot u a y) a.party v) (s.request c (closed y a))
      (FirmUp.adds (.turn c (.four y)) (some m) s s₁ l) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := B.turned W (fun _ => hl) v m s₁
  obtain ⟨u', a', ts', led, -⟩ := B.owed c y p hc
  cases (led_iff.1 led).1.symm.trans W.wave
  cases (led_iff.1 led).2.1.symm.trans W.run
  have ne {c' w} (e : update D c none c' = some w) : c' ≠ c ∧ D c' = some w := by
    by_cases n : c' = c
    · rw [n, update_self] at e; cases e
    · exact ⟨n, update_of_ne n none D ▸ e⟩
  refine ⟨g1, g2, g3, fun c' y' p' e => ?_, fun d f h => ?_, g4⟩
  · obtain ⟨n, e⟩ := ne e
    obtain ⟨u', a', ts', e1, e2, e3⟩ := B.owed c' y' p' e
    have off : spot u' a' y' ≠ spot u a y := fun q => n (B.held_eq W (led_iff.1 led).2.2 e1 q.symm e)
    exact ⟨u', a', ts', (g5 c' n).trans e1, e2, by rw [h1 _ off, bump, update_of_ne off]; exact e3⟩
  · by_cases n : d = spot u a y
    · exact n ▸ h0
    rw [h1 d n, bump, update_of_ne n]
    refine B.free d f fun c' y' p' u' a' e e' => ?_
    by_cases q : c' = c
    · subst q; cases led.symm.trans e'; cases hc.symm.trans e; exact n
    · exact h c' y' p' u' a' ((update_of_ne q ..).trans e) ((g5 c' q).trans e')
end MoulinUnaided.Whole.StrongWin
