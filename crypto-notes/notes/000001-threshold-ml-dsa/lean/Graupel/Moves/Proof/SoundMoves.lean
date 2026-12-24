import Graupel.Moves.Proof.SoundRounds
/-! # One move of the players over the stores -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

/-- The invariant of the players after the change. -/
structure Played (C : Scene E L kem) (g : Players C.F) (w : World E L kem) : Prop where
  (tr : w.tr = g.trace) (handle : g.handle = C.handle) (table : g.log.pub.1 = C.table) (inv : Inv C w)
  fallen : ∀ s, s ∈ w.v.fallen ↔ g.log.Corrupt s
  seat : ∀ s, (g.core s).seat = s ∧ (g.core s).table = C.table
  kept : ∀ s, Kept C w s (g.core s)
  sits : Fine C w → ∀ s, Sits C w s (g.core s)
  started : Fine C w → ∀ s r, (w.g s r).isSome → ∃ t, g.log.Started s r t
/-- A move in which no machine takes a step. -/
def Idle (C : Scene E L kem) (g : Players C.F) (w : World E L kem) (g' : Players C.F) (w' : World E L kem) : Prop :=
  (g'.log = g.log ∨ ∃ s, g'.log = g.log.add (.corrupt s)) ∧ g'.core = g.core ∧ g'.marks = g.marks ∧ Le w w' ∧
    w'.g = w.g ∧ w'.v.origin = w.v.origin ∧ w'.v.inner = w.v.inner
/-- What a move did. -/
def Moved (C : Scene E L kem) (g : Players C.F) (w : World E L kem) :
    (x : Move (scheme C.F)) → x.Reply → Players C.F → World E L kem → Prop
  | .step s r x, some y, g', w' => Steps C.F g.log s r x ∧ g'.log = g.log.add (.step s r x y.1 (notes C.table.pk y.1)) ∧
      (∀ s' ≠ s, g'.core s' = g.core s') ∧ g'.marks = g.marks.after (g.core s) r y.1 ∧ Step C s r w w' ∧
      (Fine C w' → (∀ r' ≠ r, (g'.core s).runs r' = (g.core s).runs r') ∧ Did C (g.marks.holds s) w w' s r (g.core s) (g'.core s) x y.1)
  | _, _, g', w' => Idle C g w g' w'

theorem Inv.traced (i : Inv C w) (h : Quiet w w') (l : w'.l = w.l) (v : w'.v = w.v) : Inv C w' :=
  ⟨by rw [l, v]; exact i.log, l ▸ i.clean, fun f => (i.base (f.anti h.toGrows)).quiet h fun e m => .inl (l ▸ m)⟩
section
variable {c : Core E L} (m : Le w w') (g : w'.g = w.g) (ring : w'.v.ring = w.v.ring) (dest : w'.v.dest = w.v.dest)
  (link : w'.v.link = w.v.link) (origin : w'.v.origin = w.v.origin)
include m g ring dest link origin in
theorem Sits.same (h : Sits C w s c) : Sits C w' s c :=
  ⟨by rw [origin]; exact h.bare, fun st e => let ⟨⟨n, x, a, b⟩, d⟩ := h.held st e
      ⟨⟨n, x, a, by rw [origin]; exact b.mono m.hashed⟩, d.mono m⟩,
    fun r => (h.stage r).mono m (by rw [g]) (by rw [ring]) (by rw [dest]) (by rw [link]),
    fun r y e o => (h.tied r y (g ▸ e) o).mono m⟩
include m ring origin in
theorem Kept.same (h : Kept C w s c) : Kept C w' s c := fun o e =>
  let ⟨st, a, b⟩ := h o (origin ▸ e); ⟨st, a, by rw [ring]; exact m.l.subset b⟩
end
variable {g : Players C.F}
/-- A change of the stores that leaves all keys and names alone. -/
theorem Played.same (p : Played C g w) {g' : Players C.F} (i : Inv C w') (m : Le w w') (e : w'.g = w.g) (ring : w'.v.ring = w.v.ring)
    (dest : w'.v.dest = w.v.dest) (link : w'.v.link = w.v.link) (origin : w'.v.origin = w.v.origin) (tr : w'.tr = g'.trace)
    (handle : g'.handle = g.handle) (core : g'.core = g.core) (pub : g'.log.pub = g.log.pub) (log : g.log.events ⊆ g'.log.events)
    (fallen : ∀ s, s ∈ w'.v.fallen ↔ g'.log.Corrupt s) : Played C g' w' :=
  ⟨tr, handle ▸ p.handle, pub ▸ p.table, i, fallen, core ▸ p.seat, fun s => core ▸ (p.kept s).same m ring origin,
    fun f s => core ▸ (p.sits (f.anti m.toGrows) s).same m e ring dest link origin,
    fun f s r a => let ⟨t, o, n, b⟩ := p.started (f.anti m.toGrows) s r (e ▸ a); ⟨t, o, n, log b⟩⟩
theorem Played.quiet (p : Played C g w) (i : Inv C w') (h : Quiet w w') (tr : w'.tr = w.tr) : Played C g w' :=
  p.same i h.le h.g h.ring h.dest h.link h.origin (tr.trans p.tr) rfl rfl rfl (fun _ a => a) (h.still ▸ p.fallen)
/-- Calls of oracles, those of the PRF among them. -/
theorem queries {α : Type} (p : Prog (Query kem.CT) Query.Ans α) (i : Inv C w) : Must (atop Oracles.Ans (Does C)) (p.via oracles)
    (fun _ z => Inv C { w with v := z.1, l := z.2 } ∧ Quiet w { w with v := z.1, l := z.2 }) (w.v, w.l) := by
  refine Must.via (H := fun x s y s' => match x, y with | .inl _, _ => s' = s | .inr x, y => Does C (.ask x.1 x.2) s y s') ?_
    (Must.keeps (J := fun z : Vault L kem × List (Mark L kem.CT) => Inv C { w with v := z.1, l := z.2 } ∧ Quiet w { w with v := z.1, l := z.2 }) ?_ p ⟨i, .refl w⟩)
  · rintro (x | x) s <;> exact fun _ _ h => h
  · rintro (x | x) s y s' j h
    · exact h ▸ j
    · have := call_ask (w := { w with v := s.1, l := s.2 }) j.1 h
      exact ⟨this.1, j.2.trans this.2⟩
theorem Did.base {b ek x y} {c c' : Core E L} {t} (h : Did C b { w with tr := t } w' s r (knowing C.F ek c) c' x y) : Did C b w w' s r c c' x y := by
  cases h with
  | signed a b c d e => exact .signed a b c d e
  | refused a b c d => exact .refused a b c d
  | dropped a b c d => exact .dropped a b c d
  | greeted a b c d e f => exact .greeted a b c d e f
  | joined a b c d e f => exact .joined a b c d e f
  | dealt a b c d e f g => exact .dealt a b c d e f g
  | added a b c d e f g => exact .added a b c d e f g
  | weighed a b c d e => exact .weighed a b c d e
  | listed a b c d e f => exact .listed a b c d e f
  | stored a b c d e f g => exact .stored a b c d e f g
/-- An entry is made at a request alone. -/
theorem Did.entry {b x y} {c c' : Core E L} (h : Did C b w w' s r c c' x y) (a : (w'.g s r).isSome) : (w.g s r).isSome ∨ ∃ t, x = .inl t := by
  cases h with
  | greeted => exact .inr ⟨_, rfl⟩
  | signed _ _ e | refused _ _ e | dropped _ _ e | added _ _ _ _ _ e | listed _ _ _ _ e | stored _ _ _ _ _ _ e => exact .inl (e ▸ a)
  | joined _ _ _ _ _ e | dealt _ _ _ _ _ e | weighed _ _ _ _ e => exact .inl (by simpa [e] using a)
/-- One move keeps the invariant. -/
theorem plays (hL : Sized L) (test) (p : Played C g w) (x : Move (scheme C.F)) :
    Must (atop Oracles.Ans (Does C)) (playing C.F test x g) (fun y z => ∃ e, Played C y.2 ⟨y.2.trace, z.1, z.2, e⟩ ∧
      Moved C g w x y.1 y.2 ⟨y.2.trace, z.1, z.2, e⟩) (w.v, w.l) := by
  obtain ⟨tr, v, l, e⟩ := w
  obtain rfl : tr = g.trace := p.tr
  have stay : Le (⟨g.trace, v, l, e⟩ : World E L kem) ⟨g.trace, v, l, e⟩ := .refl _
  cases x with
  | oracle z =>
    have := queries (C := C) (call z) p.inv
    rw [via_call] at this
    exact this.map fun y z h => ⟨e, p.quiet h.1 h.2 rfl, .inl rfl, rfl, rfl, h.2.le, rfl, h.2.origin, h.2.inner⟩
  | ideal c x =>
    exact ⟨e, p.same p.inv stay rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ a => a) p.fallen, .inl rfl, rfl, rfl, stay, rfl, rfl, rfl⟩
  | corrupt s =>
    refine Must.ite (fun _ => (Must.bind_iff ..).2 fun ring z h => ?_) fun _ => ⟨e, p, .inl rfl, rfl, rfl, stay, rfl, rfl, rfl⟩
    obtain ⟨i, m, fell, a, b, c, d, f⟩ := call_fall (w := ⟨g.trace, v, l, e⟩) p.inv h fun o k => by
      obtain ⟨st, u, k⟩ := p.kept s o k
      rwa [shareOf, Option.mem_def.1 u]
    refine (queries _ i).map fun y z' h => ⟨e, p.same h.1 (m.trans h.2.le) rfl (h.2.ring.trans a) (h.2.dest.trans b) (h.2.link.trans c)
      (h.2.origin.trans d) rfl rfl rfl rfl (List.subset_cons_self ..) fun s' => ?_, ?_⟩
    · rw [show z'.1.fallen = _ from h.2.still.trans fell, mem_insert, p.fallen]
      simp [Log.Corrupt, Log.add]
    · exact ⟨.inr ⟨s, rfl⟩, rfl, rfl, m.trans h.2.le, rfl, h.2.origin.trans d, h.2.inner.trans f⟩
  | step s r x =>
    refine Must.ite (fun ok => (Must.bind_iff ..).2 fun string => ?_) fun _ => ⟨e, p, .inl rfl, rfl, rfl, stay, rfl, rfl, rfl⟩
    generalize hr : g.roll.after g.log.Corrupt (.inr (told x)) = roll
    let w₀ : World E L kem := ⟨{ g.trace with hashed := (told x).toList.map (fun r => .inr (roster roll.1 r)) ++ g.trace.hashed }, v, l, e⟩
    have q₀ : Quiet ⟨g.trace, v, l, e⟩ w₀ := ⟨⟨⟨List.suffix_refl _, List.subset_append_right .., List.suffix_refl _, fun _ a => a,
      fun _ a => a, fun _ => rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, ∀ q', action (knowing C.F roll.1 (g.core s)) x = some (.start q') → q = q' := by
      rcases action (knowing C.F roll.1 (g.core s)) x with _ | _ | q | _
      pick_goal 3
      · exact ⟨q, fun _ h => by cases h; rfl⟩
      all_goals exact ⟨⟨0, 0, ∅, 0⟩, nofun⟩
    have := steps (w := w₀) (c := knowing C.F roll.1 (g.core s)) (ek := roll.1) (r := r) (q := q) (b := g.marks.holds s) (p.inv.traced q₀ rfl rfl) (fun k => ok.1 ((p.fallen s).1 k)) hL
      (p.seat s).1 (p.seat s).2 rfl hq (p.kept s) (fun f => ⟨?_, fun a => ?_, fun c a => ?_⟩) string
    · refine Must.bind (p.handle ▸ served this) fun y z ⟨e', i, st, a, b, k, fine⟩ => ⟨e', ⟨rfl, p.handle, p.table, i, fun s' => ?_,
        fun s' => ?_, fun s' => ?_, fun f s' => ?_, fun f s' r' u => ?_⟩, ok, by rw [← p.table], fun s' n => update_of_ne n .., rfl,
        ((q₀.even s r).toStep.trans st :), fun f => ?_⟩
      · rw [show z.1.fallen = v.fallen from st.still, p.fallen]; simp [Log.Corrupt, Log.add]
      · by_cases n : s' = s
        · subst n; simpa using ⟨a, b⟩
        · simpa [n] using p.seat s'
      · by_cases n : s' = s
        · subst n; simpa using k
        · simpa [n] using (p.kept s').other ((q₀.even s r).toStep.trans st) n
      · by_cases n : s' = s
        · subst n; simpa using (fine f).1
        · have st' := (q₀.even s r).toStep.trans st
          simpa [n] using (p.sits (f.anti st'.toGrows) s').other st' f n
      · have old := p.started ((f.anti st.toGrows).anti q₀.toGrows)
        by_cases n : (s', r') = (s, r)
        · cases n
          rcases (fine f).2.2.entry u with u | ⟨t, rfl⟩
          · exact (old _ _ u).imp fun t ⟨o, n, b⟩ => ⟨o, n, List.mem_cons_of_mem _ b⟩
          · exact ⟨t, _, _, List.mem_cons_self⟩
        · exact (old s' r' ((st.apart s' r' n).1 ▸ u)).imp fun t ⟨o, n, b⟩ => ⟨o, n, List.mem_cons_of_mem _ b⟩
      · simpa using ⟨(fine f).2.1, (fine f).2.2.base⟩
    · have := (p.sits (f.anti q₀.toGrows) s).same q₀.le rfl rfl rfl rfl rfl
      exact ⟨this.bare, this.held, this.stage, this.tied⟩
    · by_contra n
      obtain ⟨t, u⟩ := p.started (f.anti q₀.toGrows) s r (Option.isSome_iff_ne_none.2 n)
      exact ok.2.2 a t u
    · exact List.mem_append_left _ (List.mem_map.2 ⟨c, mem_toList.2 a, rfl⟩)
end Graupel.Reshare.Moves.Sound
