import Graupel.Moves.Proof.SoundStart
import Graupel.Moves.Proof.MirrorSane
/-! # The entries of runs and the log of the game -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

/-- The part of an entry that a trail holds. -/
def trail (y : Entry L CT) : Mirror.Trail L := ⟨y.o, y.tid, y.nonce, y.rid, y.view⟩
/-- The command that starts a run on the request. -/
abbrev request (C : Scene E L kem) (q : Request L) : Command (types L kem.EK) :=
  .reshare ⟨C.table.pk, committee q.old⟩ (committee q.new) (.inr (q.signers, q.handle))
/-- What the log says of the entries. -/
structure Trailed (C : Scene E L kem) (Γ : Mirror.Ghost L) (g : Players C.F) (w : World E L kem) : Prop where
  ghost : ∀ s r, Γ s r = (w.g s r).map trail
  once : ∀ i r t t', g.log.Started i r t → g.log.Started i r t' → t = t'
  noted : ∀ i r x o n d, .step i r x o n ∈ g.log.events → .release d ∈ n → ∃ q, x = .inl (.sign q) ∧ i ∈ q.signers
  asked : ∀ s r, ∀ y ∈ w.g s r, g.log.Started s r (request C y.o.q)
  joined : ∀ s r, ∀ y ∈ w.g s r, ∀ d ∈ y.rid, ∃ u caps t, .step s r (.inr (.inr (.greetings u caps))) (.inr (.tags t)) [] ∈ g.log.events ∧
    .inr (.run y.tid u) ∈ w.tr.hashed ∧ d = C.F.hash (.inr (.run y.tid u))
variable {Γ : Mirror.Ghost L} {g g' : Players C.F}
theorem Idle.events (h : Idle C g w g' w') : g'.log.pub = g.log.pub ∧ g.log.events ⊆ g'.log.events ∧
    ∀ i r x o n, .step i r x o n ∈ g'.log.events → .step i r x o n ∈ g.log.events := by
  rcases h.1 with e | ⟨s, e⟩ <;> simp [e, Log.add]
theorem Trailed.idle (a : Trailed C Γ g w) (h : Idle C g w g' w') : Trailed C Γ g' w' := by
  obtain ⟨-, sub, back⟩ := h.events
  obtain ⟨-, -, -, m, e, -⟩ := h
  exact ⟨e ▸ a.ghost, fun i r t t' ⟨_, _, u⟩ ⟨_, _, u'⟩ => a.once i r t t' ⟨_, _, back _ _ _ _ _ u⟩ ⟨_, _, back _ _ _ _ _ u'⟩,
    fun i r x o n d u => a.noted i r x o n d (back _ _ _ _ _ u), fun s r y u => let ⟨_, _, k⟩ := a.asked s r y (e ▸ u); ⟨_, _, sub k⟩,
    fun s r y u d k => let ⟨_, _, _, x, z, v⟩ := a.joined s r y (e ▸ u) d k; ⟨_, _, _, sub x, m.hashed z, v⟩⟩
/-- A stage that stays leaves the trail as it is. -/
theorem after_same {x : Stage L} (h : Stands w s r x) (e : Γ s r = (w.g s r).map trail) : Γ.after s r x s r = Γ s r := by
  simp only [Mirror.Ghost.after, update_self]
  cases x with
  | greeted o tid n => obtain ⟨⟨y, u, rfl, rfl, rfl, a, b, -⟩, -⟩ := h; simp [e, Option.mem_def.1 u, trail, a, b]
  | joined o rid => obtain ⟨y, ⟨u, a, -⟩, -⟩ := h; simp [e, u, trail, a]
  | weighed o rid view => obtain ⟨⟨y, ⟨u, -⟩, -, a, -⟩, -⟩ := h; simp [e, u, trail, a]
  | _ => rfl
/-- The entry after a step, from the entry before it. -/
theorem Did.source {b x o} {c c' : Core E L} (h : Did C b w w' s r c c' x o) (st : Stands w s r (c.runs r)) {y'} (e : w'.g s r = some y') :
    (x = .inl (request C y'.o.q) ∧ y'.rid = none) ∨ ∃ y ∈ w.g s r, y'.o = y.o ∧ y'.tid = y.tid ∧ (y'.rid = y.rid ∨ ∃ u caps t,
      x = .inr (.inr (.greetings u caps)) ∧ o = .inr (.tags t) ∧ .inr (.run y.tid u) ∈ w'.tr.hashed ∧
      y'.rid = some (C.F.hash (.inr (.run y.tid u)))) := by
  cases h with
  | greeted _ _ _ a => cases a.symm.trans e; exact .inl ⟨rfl, rfl⟩
  | signed _ _ a | refused _ _ a | dropped _ _ a | added _ _ _ _ _ a | listed _ _ _ _ a | stored _ _ _ _ _ _ a =>
    exact .inr ⟨y', a.symm.trans e, rfl, rfl, .inl rfl⟩
  | dealt _ _ _ _ _ a | weighed _ _ _ _ a =>
    obtain ⟨y, u, rfl⟩ := Option.map_eq_some_iff.1 (a.symm.trans e)
    exact .inr ⟨y, u, rfl, rfl, .inl rfl⟩
  | joined _ _ k _ m a =>
    obtain ⟨y, u, rfl⟩ := Option.map_eq_some_iff.1 (a.symm.trans e)
    rw [k] at st
    obtain ⟨⟨y, u', -, rfl, -⟩, -⟩ := st
    cases u.symm.trans u'
    exact .inr ⟨_, u, rfl, rfl, .inr ⟨_, _, _, rfl, rfl, m, rfl⟩⟩
theorem Did.trail {b x o} {c c' : Core E L} (h : Did C b w w' s r c c' x o) (st : Stands w s r (c.runs r))
    (e : Γ s r = (w.g s r).map trail) : Γ.after s r (c'.runs r) s r = (w'.g s r).map trail := by
  cases h with
  | signed _ _ a k | refused _ _ a k => rw [k, after_same st e, a, e]
  | dropped _ _ a k | greeted _ _ _ a k | joined _ _ _ k _ a | dealt _ _ _ k _ a | added _ _ _ k _ a | weighed _ _ _ k a
  | listed _ _ _ k a | stored _ _ _ _ _ k a =>
    simp only [k, Mirror.Ghost.after, update_self, e, a, Option.map_map, Option.map_some]
    all_goals rfl
theorem Trailed.moved (a : Trailed C Γ g w) (p : Played C g w) (f : Fine C w') {x y} (h : Moved C g w x y g' w') :
    Trailed C (Γ.moved g' x y) g' w' := by
  cases x with
  | oracle | corrupt | ideal => exact a.idle h
  | step s r x =>
    rcases y with _ | y
    · exact a.idle h
    obtain ⟨ok, log, -, -, st, did⟩ := h
    obtain ⟨-, did⟩ := did f
    have stage := (p.sits (f.anti st.toGrows) s).stage r
    have sub : g.log.events ⊆ g'.log.events := log ▸ List.subset_cons_self ..
    have new : .step s r x y.1 (notes C.table.pk y.1) ∈ g'.log.events := log ▸ List.mem_cons_self
    have back {e} (u : e ∈ g'.log.events) : e = .step s r x y.1 (notes C.table.pk y.1) ∨ e ∈ g.log.events := List.mem_cons.1 (log ▸ u :)
    refine ⟨fun s' r' => ?_, ?_, fun i r' x' o n d u k => ?_, fun s' r' y' u => ?_, fun s' r' y' u d k => ?_⟩
    · by_cases n : (s', r') = (s, r)
      · cases n; exact did.trail stage (a.ghost s r)
      · rw [(st.apart s' r' n).1, ← a.ghost]
        by_cases k : s' = s
        · subst k; simp [Mirror.Ghost.moved, Mirror.Ghost.after, show r' ≠ r from fun e => n (e ▸ rfl)]
        · simp [Mirror.Ghost.moved, Mirror.Ghost.after, k]
    · rintro i r' t t' ⟨o, n, u⟩ ⟨o', n', u'⟩
      rcases back u with e | u <;> rcases back u' with e' | u'
      · cases e; cases e'; rfl
      · cases e; exact (ok.2.2 rfl _ ⟨_, _, u'⟩).elim
      · cases e'; exact (ok.2.2 rfl _ ⟨_, _, u⟩).elim
      · exact a.once _ _ _ _ ⟨_, _, u⟩ ⟨_, _, u'⟩
    · rcases back u with e | u
      · cases e
        generalize y.1 = o at did k
        cases did with
        | @signed _ z _ _ _ _ c => cases z <;> first | exact c _ _ _ rfl | simp [notes] at k
        | _ => simp [notes] at k
      · exact a.noted _ _ _ _ _ _ u k
    · have old (y) (u : y ∈ w.g s' r') : g'.log.Started s' r' (request C y.o.q) := let ⟨_, _, k⟩ := a.asked _ _ y u; ⟨_, _, sub k⟩
      by_cases n : (s', r') = (s, r)
      · cases n
        rcases did.source stage u with ⟨rfl, -⟩ | ⟨z, u, e, -⟩
        · exact ⟨_, _, new⟩
        · exact e ▸ old z u
      · exact old y' ((st.apart s' r' n).1 ▸ u)
    · have old (y) (u : y ∈ w.g s' r') (k : d ∈ y.rid) := a.joined _ _ y u d k
      by_cases n : (s', r') = (s, r)
      · cases n
        rcases did.source stage u with ⟨-, e⟩ | ⟨z, u, -, e, e' | ⟨v, caps, t, rfl, o, m, e'⟩⟩
        · simp [e] at k
        · obtain ⟨_, _, _, i, j, l⟩ := old z u (e' ▸ k); exact ⟨_, _, _, sub i, e ▸ st.hashed j, e ▸ l⟩
        · rw [o] at new; exact ⟨v, caps, t, new, e ▸ m, e ▸ Option.some.inj (k.symm.trans e')⟩
      · obtain ⟨_, _, _, i, j, l⟩ := old y' ((st.apart s' r' n).1 ▸ u) k; exact ⟨_, _, _, sub i, st.hashed j, l⟩
theorem Moved.grows {x y} (h : Moved C g w x y g' w') : Grows w w' ∧ (Fine C w' → Le w w') := by
  cases x with
  | oracle | corrupt | ideal => exact ⟨h.2.2.2.1.toGrows, fun _ => h.2.2.2.1⟩
  | step s r x =>
    rcases y with _ | y
    · exact ⟨h.2.2.2.1.toGrows, fun _ => h.2.2.2.1⟩
    · exact ⟨h.2.2.2.2.1.toGrows, h.2.2.2.2.1.le⟩
theorem Trailed.grows {Γ'} (a : Trailed C Γ g w) (a' : Trailed C Γ' g' w') (m : Le w w') : Γ.Grows Γ' := by
  intro s r y u
  obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 ((a.ghost s r).symm.trans u)
  obtain ⟨z', e', l⟩ := m.g s r z e
  exact ⟨trail z', (a'.ghost s r).trans (congrArg _ e'), l.o, l.tid, l.nonce, l.rid, l.view⟩
end Graupel.Reshare.Moves.Sound
