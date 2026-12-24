import Graupel.Moves.Proof.SoundMoves
/-! # The players make no clash before a rare event -/
noncomputable section
namespace Graupel.Reshare.Moves.Sound
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.AfterKeygen (title)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {C : Scene E L kem} {w w' w'' : World E L kem} {s : Seat L} {r : ℕ}

/-- Stores that no machine has called. -/
structure Blank (v : Vault L kem) (l : List (Mark L kem.CT)) : Prop where
  sent : ∀ s r k, (v.ring s).sent r k = none
  pairs : ∀ a b, (v.ring (0, a)).held b = (v.ring (0, b)).held a
  names : (v.dest = fun _ _ _ => none) ∧ (v.link = fun _ _ _ => none) ∧ v.origin = fun _ => none
  log : ∀ e, e ∈ v.log ↔ .event e ∈ l
  marks : ∀ e ∈ l, (∃ k x, e = .event (.asked k x)) ∨ ∃ s, e = .fell s
variable {v : Vault L kem} {l : List (Mark L kem.CT)}
theorem Blank.clean (h : Blank v l) : Clean C l := by
  rintro ⟨e, l', m, c, -⟩
  rcases h.marks e (m.subset List.mem_cons_self) with ⟨k, x, rfl⟩ | ⟨s, rfl⟩ <;> simp [Clash, Mark.Uses, Mark.Claims] at c
/-- The state at the change. -/
theorem Blank.played (h : Blank v l) {g : Players C.F} {ek x} (top : title C.handle C.table ∈ g.trace.hashed) (handle : g.handle = C.handle)
    (table : g.log.pub.1 = C.table) (core : g.core = AfterKeygen.machines C.F ek C.table (C.F.hash (title C.handle C.table)) x)
    (fallen : ∀ s, s ∈ v.fallen ↔ g.log.Corrupt s) : Played C g ⟨g.trace, v, l, fun _ _ => none⟩ := by
  obtain ⟨dest, link, origin⟩ := h.names
  refine ⟨rfl, handle, table, ⟨h.log, h.clean, fun _ => ⟨top, fun e m => ?_, nofun, nofun, nofun, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, fallen,
    fun s => core ▸ ⟨rfl, rfl⟩, fun s o => by simp [origin], fun _ s => ⟨?_, ?_, fun r => core ▸ trivial, nofun⟩, nofun⟩
  · rcases h.marks e m with ⟨k, x, rfl⟩ | ⟨s, rfl⟩ <;> trivial
  · simp [h.sent]
  · simp [dest]
  · simp [link]
  · simp [link]
  · simp [origin]
  · rintro c a b o - ⟨-, k⟩ -
    obtain rfl : c = 0 := k (by simp [origin])
    exact h.pairs a b
  · simp +contextual [core, AfterKeygen.machines, cores, origin]
  · obtain ⟨c, j⟩ := s
    intro st e
    by_cases n : c = 0
    · subst n
      obtain rfl : _ = st := by simpa [core, AfterKeygen.machines, cores] using e
      exact ⟨⟨_, _, rfl, by simp [origin, Titled]⟩, none, ⟨by simp [origin], fun _ => rfl⟩, .base ⟨rfl, rfl⟩, fun _ => trivial, nofun⟩
    · simp [core, AfterKeygen.machines, cores, n] at e
/-- The invariant before the change. -/
structure Early {F : Prims E L kem.CT} (g : Waiting F) (z : Vault L kem × List (Mark L kem.CT)) : Prop where
  (blank : Blank z.1 z.2) (ring : z.1.ring = z.1.start) (fallen : ∀ s, s ∈ z.1.fallen ↔ g.log.Corrupt s)
theorem waits {g : Waiting C.F} {z} (p : Early g z) (x : Move (scheme C.F)) :
    Must (atop Oracles.Ans (Does C)) (waiting C.F x g) (fun y z => Early y.2 z) z := by
  let w : World E L kem := ⟨⟨[], []⟩, z.1, z.2, fun _ _ => none⟩
  obtain ⟨⟨sent, pairs, names, log, marks⟩, ring, fallen⟩ := p
  cases x with
  | oracle x =>
    refine (Must.map_iff ..).2 ?_
    rcases x with x | x
    · rintro y _ rfl; exact ⟨⟨sent, pairs, names, log, marks⟩, ring, fallen⟩
    · rintro y ⟨v, l⟩ h
      obtain ⟨rfl, rfl⟩ := ask_spec (w := w) h
      exact ⟨⟨sent, pairs, names, by simp [w, Vault.note, log], by simpa [w] using marks⟩, ring, fallen⟩
  | step => exact ⟨⟨sent, pairs, names, log, marks⟩, ring, fallen⟩
  | ideal => exact ⟨⟨sent, pairs, names, log, marks⟩, ring, fallen⟩
  | corrupt s =>
    refine Must.ite (fun _ => (Must.map_iff ..).2 ?_) fun _ => ⟨⟨sent, pairs, names, log, marks⟩, ring, fallen⟩
    rintro y ⟨v, l⟩ h
    have := fall_spec (w := w) h
    simp only [w, names.2.2, Option.elim] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨⟨sent, pairs, ⟨names.1, names.2.1, rfl⟩, by simp [log], List.forall_mem_cons.2 ⟨.inr ⟨s, rfl⟩, marks⟩⟩, ring,
      by simp [fallen, Log.Corrupt, Log.add]⟩
theorem Early.picked {g : Waiting C.F} {z keys y v l} (p : Early g z) (h : Does C (.pick keys) z y (v, l)) :
    Blank v l ∧ ∀ s, s ∈ v.fallen ↔ g.log.Corrupt s := by
  obtain ⟨rfl, rfl⟩ := pick_spec (w := ⟨⟨[], []⟩, z.1, z.2, fun _ _ => none⟩) h
  refine ⟨⟨fun s r k => p.ring ▸ p.blank.sent s r k, fun a b => ?_, p.blank.names, p.blank.log, p.blank.marks⟩, p.fallen⟩
  simp only [Moves.picked, ← p.ring, p.blank.pairs a b, min_comm a b, max_comm a b, true_and, iff_comm (a := (0, a) ∈ z.1.fallen)]
theorem blank_rings {T : (z : Spot L kem.CT) → z.Ans} {k} (e : Ends T (closed (rings L kem)) k) : Blank (Vault.first k.1 k.2) [] := by
  simp only [rings, closed, via_bind, via_pure, ends_bind, ends_pure] at e
  obtain ⟨_, -, _, -, _, -, rfl⟩ := e
  exact ⟨fun _ _ _ => rfl, fun a b => by simp [Vault.first, min_comm, max_comm], ⟨rfl, rfl, rfl⟩, by simp [Vault.first], nofun⟩
/-- Code that calls the oracles alone. -/
theorem apart {Z α σ Q Z' : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {H : Host R σ}
    (g : (z : Z') → Prog (Q ⊕ Z) (Two R V) (V' z)) (w : ∀ z s, Must (atop V H) (g z) (fun _ s' => s' = s) s) (p : Prog Z' V' α) (s : σ) :
    Must (atop V H) (p.via g) (fun _ s' => s' = s) s :=
  Must.via (H := fun _ s _ s' => s' = s) w (Must.keeps (J := (· = s)) (fun _ _ _ _ a b => b.trans a) p rfl)
instance (z : Spot L kem.CT) : Nonempty z.Ans := ⟨z.law.support_nonempty.some⟩
section
variable {F : Prims E L kem.CT} (T : (z : Spot L kem.CT) → z.Ans)
/-- The invariant at each stage. -/
def Phase : Bool × Waiting F ⊕ Bool × Players F → Vault L kem × List (Mark L kem.CT) → Prop
  | .inl s, z => Early s.2 z
  | .inr s, z => ∃ h t e, Played ⟨F, T, h, t⟩ s.2 ⟨s.2.trace, z.1, z.2, e⟩
/-- The stores on hidden keys with their ledger. -/
abbrev booked : Host (Door.Reply (L := L) (kem := kem)) (Vault L kem × List (Mark L kem.CT)) := does T fun x s =>
  (fun r => (r.1, r.2, ledger F s.2 s.1 r.2 x r.1)) <$> stores F (tabled call) x s.1
variable (S : Source) (rel : Bool)
theorem phase_first {k} (e : Ends T (closed (rings L kem)) k) : Must (atop Oracles.Ans (booked (F := F) T)) ((checked F S rel).first k.1)
    (fun r => Phase T r.2) (Vault.first k.1 k.2, []) := by
  refine (Must.map_iff ..).2 ((Must.map_iff ..).2 ((apart _ (fun _ _ _ _ h => h) _ _).mono ?_))
  rintro d _ rfl
  exact ⟨blank_rings e, rfl, by simp [Vault.first, Log.Corrupt]⟩
theorem phase_host (hL : Sized L) (x s z) (j : Phase T s z) :
    Must (atop Oracles.Ans (booked (F := F) T)) ((checked F S rel).host x s) (fun r => Phase T r.2) z := by
  rcases x with (x | d) | c <;> rcases s with ⟨b, g⟩ | ⟨b, g⟩
  · exact (waits (C := ⟨F, T, none, g.κ.table⟩) j x).map fun _ _ h => h
  · obtain ⟨h, t, e, p⟩ := j
    exact (plays hL _ p x).map fun _ _ ⟨e, p, _⟩ => ⟨h, t, e, p⟩
  · cases b
    · exact j
    · refine (Must.map_iff ..).2 ((Must.map_iff ..).2 fun y z' h => ?_)
      have := Early.picked (C := ⟨F, T, none, g.κ.table⟩) j h
      exact ⟨d.handle, d.table g.κ.table, _, this.1.played (C := ⟨F, T, _, _⟩) List.mem_cons_self rfl rfl rfl this.2⟩
  · exact j
  · cases b
    · exact fun y => ⟨j.blank, j.ring, j.fallen⟩
    · exact j
  · exact j
theorem phase_last (a s z) : Must (atop Oracles.Ans (booked (F := F) T)) ((checked F S rel).last a s) (fun _ z' => z' = z) z := by
  rcases s with s | ⟨_ | _, s⟩
  exacts [rfl, rfl, apart _ (fun _ _ _ _ h => h) _ _]
variable {T} in
theorem Phase.clean {s z} (j : Phase (F := F) T s z) : ¬ Ever z.2 fun l e => Clash l e ∧ ¬ Ever (e :: l) Steady.Rare ∧
    twins F (records ((e :: l).filterMap fun | .event y => some y | _ => none)) = none := by
  rcases s with s | s
  exacts [j.blank.clean (C := ⟨F, T, none, s.2.κ.table⟩), let ⟨_, _, _, p⟩ := j; p.inv.clean]
end
theorem sound : Moves.Sound := by
  intro S E L kem F A _ _ _ hL _ rel
  refine chance_zero _ _ _ _ (checked F S rel) Phase (fun T y e => ?_) (fun T => phase_host T S rel hL) (fun T a s z j => ?_) A
  · obtain ⟨k, e', rfl⟩ := (ends_map ..).1 e
    exact phase_first T S rel e'
  · refine (phase_last T S rel a s z).mono ?_
    rintro b _ rfl w
    obtain ⟨e, l, m, c, n, r⟩ := of_decide_eq_true ((ends_pure ..).1 w).symm
    exact j.clean ⟨e, l, m, c, Steady.never_rare n, r⟩
end Graupel.Reshare.Moves.Sound
