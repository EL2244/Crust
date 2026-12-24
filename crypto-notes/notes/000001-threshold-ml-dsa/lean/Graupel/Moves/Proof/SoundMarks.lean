import Graupel.Moves.Proof.SoundTrails
/-! # The marks of runs and of shares -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

section
variable {F : Prims E L kem.CT} {a b : Log (scheme F)} (sub : a.events ⊆ b.events)
include sub
theorem started_mono {i r t} (h : a.Started i r t) : b.Started i r t := let ⟨_, _, k⟩ := h; ⟨_, _, sub k⟩
theorem holds_mono (h : Holds a s) : Holds b s := by
  induction h with
  | dealt j => exact .dealt j
  | moved _ c d e f g h ih => exact let ⟨_, _, _, h, k⟩ := h; .moved ih (started_mono sub c) (sub d) (sub e) (started_mono sub f) (sub g) ⟨_, _, _, sub h, k⟩
omit sub in
theorem not_honest {h : Threshold.Holding (types L kem.EK)} {c} : ¬ (model F).Honest a h c ↔ a.Corrupt c := by
  simp [Model.Honest, Log.Party, scheme, model]
theorem covered_mono (pub : b.pub = a.pub) {c} (h : Covered a c) : Covered b c := by
  rcases h with h | ⟨j, aux, h, n, e, run, t, x, d, k, k'⟩
  · exact .inl h
  refine .inr ⟨j, aux, holds_mono sub h, n, e.trans (card_le_card fun x => ?_), run, t, x, d, pub ▸ started_mono sub k, sub k'⟩
  simp only [mem_filter, not_honest, pub]
  exact fun u => ⟨u.1, u.2.imp (fun ⟨r, k⟩ => ⟨r, started_mono sub k⟩) fun k => sub k⟩
end
/-- What the marks say. A run has the mark true if its first reader dealt a share of the key. It has the mark false if this
reader dealt another share, or if it was a new party that heard all honest dealers. -/
structure Signed (C : Scene E L kem) (g : Players C.F) (w : World E L kem) : Prop where
  bare : ∀ s, (g.core s).held = none → ¬ g.marks.holds s
  holds : ∀ i, (g.core i).held.isSome →
    if g.marks.holds i then w.v.Inner ((w.v.origin i).map (·.1)) else w.v.Outer ((w.v.origin i).map (·.1))
  holder : ∀ i, g.marks.holds i → Holds g.log i ∧ Covered g.log i.1
  inner : w.v.inner = g.marks.runs
  yes : ∀ d, g.marks.runs d = some true → ∃ me s r y, At w d me s r y ∧ me.val < 128 ∧ g.marks.holds s ∧
    (∃ t x e, .step s r (.inr (.inr (.tags t))) (.inr (.points x e)) [] ∈ g.log.events) ∧ Covered g.log y.o.q.new
  no : ∀ d, g.marks.runs d = some false → ∃ me s r y, At w d me s r y ∧ ((me.val < 128 ∧ ¬ g.marks.holds s) ∨
    ∀ k, y.o.q.Old k → y.o.q.seat k ∉ w.v.fallen → ∃ s' r' y', At w d k s' r' y' ∧ y'.dealt)
  added : ∀ i r, ∀ d ∈ Mirror.later ((g.core i).runs r), (g.marks.runs d).isSome
variable {Γ : Mirror.Ghost L} {g g' : Players C.F}
theorem seat_old {q : Request L} {k : Number} (h : k.val < 128) : (q.seat k).1 = q.old := if_pos h
theorem seat_new {q : Request L} {k : Number} (h : 128 ≤ k.val) : (q.seat k).1 = q.new := if_neg h.not_gt
/-- An old signer holds a share. -/
theorem Played.held (p : Played C g w) (f : Fine C w) {y} (e : w.g s r = some y) (o : y.o.me.val < 128) : (g.core s).held.isSome := by
  obtain ⟨_, k, -⟩ := ((p.inv.base f).runs s r y e).keeps o
  exact Option.isSome_iff_ne_none.2 fun n => let h := (p.sits f s).bare n; h.2 (k.2 h.1)
/-- Two old signers of one run hold shares with one mark. -/
theorem Signed.alike (a : Signed C g w) (p : Played C g w) (f : Fine C w) {d me me' s' r' y y'} (u : At w d me s r y) (u' : At w d me' s' r' y')
    (o : me.val < 128) (o' : me'.val < 128) (h : g.marks.holds s) : g.marks.holds s' := by
  have b := p.inv.base f
  obtain ⟨x, k, root⟩ := (b.runs _ _ _ u.1).keeps (u.2.2 ▸ o)
  obtain ⟨x', k', root'⟩ := (b.runs _ _ _ u'.1).keeps (u'.2.2 ▸ o')
  obtain rfl := (Root.unique f.1 b.top root ((u.request b f u').1 ▸ root')).2
  have i := a.holds s (p.held f u.1 (u.2.2 ▸ o)); have i' := a.holds s' (p.held f u'.1 (u'.2.2 ▸ o'))
  by_contra n
  rw [if_pos h, ← k.1] at i; rw [if_neg n, ← k'.1] at i'
  obtain ⟨d, m, e⟩ := i'
  simp [i d m] at e
/-- The marks that were set stay, and each new mark of a run has its reason. -/
theorem Signed.grow (a : Signed C g w) (p : Played C g w) (f : Fine C w) (m : Le w w') (pub : g'.log.pub = g.log.pub)
    (sub : g.log.events ⊆ g'.log.events) (inner : w'.v.inner = g'.marks.runs) (runs : ∀ d v, g.marks.runs d = some v → g'.marks.runs d = some v)
    (stay : ∀ i, (g.core i).held.isSome → g'.marks.holds i = g.marks.holds i)
    (bare : ∀ i, (g'.core i).held = none → ¬ g'.marks.holds i)
    (fresh : ∀ i, (g.core i).held = none → (g'.core i).held.isSome → if g'.marks.holds i then
      w'.v.Inner ((w'.v.origin i).map (·.1)) ∧ Holds g'.log i ∧ Covered g'.log i.1 else w'.v.Outer ((w'.v.origin i).map (·.1)))
    (yes : ∀ d, g.marks.runs d = none → g'.marks.runs d = some true → ∃ me s r y, At w' d me s r y ∧ me.val < 128 ∧ g'.marks.holds s ∧
      (∃ t x e, .step s r (.inr (.inr (.tags t))) (.inr (.points x e)) [] ∈ g'.log.events) ∧ Covered g'.log y.o.q.new)
    (no : ∀ d, g.marks.runs d = none → g'.marks.runs d = some false → ∃ me s r y, At w' d me s r y ∧ ((me.val < 128 ∧ ¬ g'.marks.holds s) ∨
      ∀ k, y.o.q.Old k → y.o.q.seat k ∉ w'.v.fallen → ∃ s' r' y', At w' d k s' r' y' ∧ y'.dealt))
    (added : ∀ i r, ∀ d ∈ Mirror.later ((g'.core i).runs r), (g'.marks.runs d).isSome) : Signed C g' w' := by
  have held (i) (h : g.marks.holds i) : (g.core i).held.isSome := Option.isSome_iff_ne_none.2 fun n => a.bare i n h
  refine ⟨bare, fun i h => ?_, fun i h => ?_, inner, fun d e => ?_, fun d e => ?_, added⟩
  · cases n : (g.core i).held with
    | none => have := fresh i n h; split at this <;> simp_all
    | some st =>
      obtain ⟨o, k, -⟩ := ((p.sits f i).held st n).2
      have := a.holds i (by simp [n])
      rw [stay i (by simp [n]), (m.keeps i o k).1]
      split at this <;> rename_i c
      · rw [if_pos c]; exact fun d u => inner ▸ runs d _ (a.inner ▸ this d u)
      · rw [if_neg c]; exact this.imp fun d u => ⟨u.1, inner ▸ runs d _ (a.inner ▸ u.2)⟩
  · cases n : (g.core i).held with
    | none => have := fresh i n (Option.isSome_iff_ne_none.2 fun k => bare i k h); rw [if_pos h] at this; exact this.2
    | some st => exact let u := a.holder i (stay i (by simp [n]) ▸ h); ⟨holds_mono sub u.1, covered_mono sub pub u.2⟩
  · cases n : g.marks.runs d with
    | none => exact yes d n e
    | some v =>
      obtain rfl : v = true := Option.some.inj ((runs d v n).symm.trans e)
      obtain ⟨me, s, r, y, u, o, h, ⟨t, x, z, k⟩, c⟩ := a.yes d n
      obtain ⟨y', u', l⟩ := u.mono m
      exact ⟨me, s, r, y', u', o, stay s (held s h) ▸ h, ⟨t, x, z, sub k⟩, l.o ▸ covered_mono sub pub c⟩
  · cases n : g.marks.runs d with
    | none => exact no d n e
    | some v =>
      obtain rfl : v = false := Option.some.inj ((runs d v n).symm.trans e)
      obtain ⟨me, s, r, y, u, h⟩ := a.no d n
      obtain ⟨y', u', l⟩ := u.mono m
      refine ⟨me, s, r, y', u', h.imp (fun ⟨o, h⟩ => ⟨o, by rwa [stay s (p.held f u.1 (by rwa [u.2.2]))]⟩) fun h k o n => ?_⟩
      obtain ⟨s', r', z, v, e⟩ := h k (l.o ▸ o) fun c => n (l.o ▸ m.fallen c)
      exact let ⟨z', v', l'⟩ := v.mono m; ⟨s', r', z', v', l'.dealt e⟩
/-- A move that sets no mark. -/
theorem Signed.same (a : Signed C g w) (p : Played C g w) (f : Fine C w) (m : Le w w') (pub : g'.log.pub = g.log.pub)
    (sub : g.log.events ⊆ g'.log.events) (inner : w'.v.inner = w.v.inner) (marks : g'.marks = g.marks)
    (held : ∀ i, (g'.core i).held.isSome = (g.core i).held.isSome)
    (added : ∀ i r, ∀ d ∈ Mirror.later ((g'.core i).runs r), ∃ r', d ∈ Mirror.later ((g.core i).runs r')) : Signed C g' w' :=
  a.grow p f m pub sub (marks ▸ inner.trans a.inner) (fun _ _ h => marks ▸ h) (fun _ _ => marks ▸ rfl)
    (fun i h => marks ▸ a.bare i (by simpa [h] using held i)) (fun i h k => by simp [held i, h] at k)
    (fun d h k => by simp [marks, h] at k) (fun d h k => by simp [marks, h] at k)
    fun i r d h => (added i r d h).elim fun r' k => marks ▸ a.added i r' d k
/-- The old signers that are honest were asked for the move, so it is agreed. -/
theorem Trailed.covered (a : Trailed C Γ g w) (p : Played C g w) (f : Fine C w) {d me y} (u : At w d me s r y) (o : me.val < 128)
    (h : Holds g.log s) {t x e} (dealt : .step s r (.inr (.inr (.tags t))) (.inr (.points x e)) [] ∈ g.log.events) (all : ∀ k, y.o.q.Old k → k ≠ me → y.o.q.seat k ∉ w.v.fallen → ∃ s' r' y', At w d k s' r' y') :
    Covered g.log y.o.q.new := by
  have b := p.inv.base f
  have y₀ := b.runs _ _ _ u.1
  have old : s.1 = y.o.q.old := y₀.seat ▸ seat_old (u.2.2 ▸ o)
  have mine : y.o.q.Old y.o.me := y₀.part.resolve_right fun n => (u.2.2 ▸ o).not_ge n.1
  have ask {d' k s' r' y' c} (v : At w d' k s' r' y') (e : y'.o.q = y.o.q) (z : c = s') : ∃ run, g.log.Started c run
      (.reshare ⟨g.log.pub.1.pk, committee s.1⟩ (committee y.o.q.new) (.inr (y.o.q.signers, y.o.q.handle))) :=
    ⟨r', by rw [p.table, old, ← e, z]; exact a.asked _ _ _ v.1⟩
  refine .inr ⟨s, .inr (y.o.q.signers, y.o.q.handle), h, old ▸ y₀.admits.1 _ (y₀.seat ▸ mine.2), ?_, r, t, x, e,
    by rw [p.table, old]; exact a.asked _ _ _ u.1, dealt⟩
  refine (old ▸ y₀.admits.2.1 : L.t s.1 ≤ _).trans (card_le_card_of_injOn (s.1, ·) (fun j m => ?_) fun _ _ _ _ e => (Prod.mk.inj e).2)
  have seat : y.o.q.seat (oldNo j) = (s.1, j) := by rw [Request.seat, if_pos (old_lt j), party_old, old]
  refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, rfl, old ▸ y₀.admits.1 j m⟩, ?_⟩)
  by_cases n : oldNo j = me
  · exact .inl (ask u rfl (seat.symm.trans (by rw [n, ← u.2.2, ← y₀.seat])))
  by_cases c : (s.1, j) ∈ w.v.fallen
  · exact .inr (not_honest.2 ((p.fallen _).1 c))
  obtain ⟨s', r', y', v⟩ := all _ ⟨old_lt j, (party_old j).symm ▸ m⟩ n (seat ▸ c)
  have e := (v.request b f u).1
  exact .inl (ask v e (seat.symm.trans (by rw [← e, ← v.2.2, ← (b.runs _ _ _ v.1).seat])))
end Graupel.Reshare.Moves.Sound
