import Graupel.Moves.Proof.MirrorStepBase
/-! # Across resharing: steps that touch no attempt -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Setting Memory At Live Content Fixed Seeds Handle Slot handle Grows)
variable {E : Evaluator} {L : Line} {kem : Kem} {m m' : Memory E L}

theorem handle_some {k n} (h : n < caps.blocks) : ∃ y : Handle, handle k n = some y := ⟨_, dif_pos h⟩
theorem slot_ne {f : Party → Seed → Option (Slot E L)} {i z y z'} (n : z' ≠ z) : update f i (update (f i) z y) i z' = f i z' := by
  rw [update_self, update_of_ne n]
theorem slot_self {f : Party → Seed → Option (Slot E L)} {i z y} : update f i (update (f i) z y) i z = y := by
  rw [update_self, update_self]
/-- A slot of machine i is set. -/
theorem slots_set {i : Seat L} {z} {y : Slot E L} (new : y.t.c = i.1) (old : ∀ a ∈ m.slot i.2 z, a.t.c = i.1) (j z') (a : Slot E L)
    (n : (a.t.c, j) ≠ i) : update m.slot i.2 (update (m.slot i.2) z (some y)) j z' = some a ↔ m.slot j z' = some a := by
  by_cases c : j = i.2
  · subst c
    by_cases c' : z' = z
    · subst c'; rw [slot_self]
      exact ⟨fun e => (n (Prod.ext (Option.some.inj e ▸ new) rfl)).elim, fun e => (n (Prod.ext (old a e) rfl)).elim⟩
    · rw [slot_ne c']
  · rw [update_of_ne c]
namespace World
variable {G : World E L kem} {l l' : List (Hashed E L)} {w w' : Log (scheme G.F)}
/-- The link after a step that leaves run with no signing state. -/
theorem Link.change {k : Who L} {s s' fx fx' run} (h : G.Link k w l m s fx) (sw : w.events ⊆ w'.events) (sl : l ⊆ l') (g : Grows m m')
    (same : s'.secrets = s.secrets) (runs : ∀ r ≠ run, s'.run r = s.run r) (plain : Plain (s'.run run))
    (slots : ∀ r ≠ run, ∀ z ∈ runString (s.run r), m'.slot k.i.2 z = m.slot k.i.2 z ∧ z ∉ runString (s'.run run))
    (coin : ∀ t z tid o c, s'.run run = .coinCommitted t z tid o c → tid = G.P.tid (k.job t) ∧
      ∃ no, m'.slot k.i.2 z = some ⟨k.job t, no, c, none, none⟩)
    (listed : ∀ t z tid o y, s'.run run = .coinOpened t z tid o y → tid = G.P.tid (k.job t) ∧ On (· ∈ t.signers) y ∧
      ∃ no c, m'.slot k.i.2 z = some ⟨k.job t, no, c, some y, none⟩)
    (kept : ∀ B : Fixed E L, B.t.c = k.i.1 → (m.bound k.i.2 B).isSome → m'.tries k.i.2 B = m.tries k.i.2 B ∧ fx' (B.rid G.P) = fx (B.rid G.P))
    (bound : ∀ B : Fixed E L, B.t.c = k.i.1 → (m'.bound k.i.2 B).isSome → s'.batch (B.rid G.P) ≠ none)
    (committed : ∀ rid t kept, s'.batch rid = some (.committed t kept) → s.batch rid = some (.committed t kept) ∨
      ∃ B ∈ fx' rid, ∃ z ∈ m'.bound k.i.2 B, rid = B.rid G.P ∧ k.job t = B.t ∧
        ∀ a, kept a = (m'.tries k.i.2 B a).fixed.map (fun f => (⟨z, f.1, 0, 0⟩, f.2)) ∧ (m'.tries k.i.2 B a).asked = none)
    (ready : ∀ rid t view x kept, s'.batch rid = some (.ready t view x kept) → s.batch rid = some (.ready t view x kept) ∨
      ∃ B ∈ fx' rid, ∃ z ∈ m'.bound k.i.2 B, rid = B.rid G.P ∧ k.job t = B.t ∧ view = G.P.F.hash (.bodies rid x) ∧
        .inl (.bodies rid x) ∈ l' ∧ ∀ a, ∀ y ∈ kept a, ∃ f ∈ (m'.tries k.i.2 B a).fixed, y = ⟨z, f.1, 0, 0⟩ ∧
          (m'.tries k.i.2 B a).asked = none ∧ On (· ∈ t.signers) (x a).2 ∧ (x a).2 k.i.2 = some f.2) : G.Link k w' l' m' s' fx' := by
  have other {r X} (e : s'.run r = X) (n : ¬ Plain X) : s.run r = X := by
    by_cases c : r = run
    · subst c; exact (n (e ▸ plain)).elim
    · exact (runs r c).symm.trans e
  have use {r d a} (u : Uses (s'.run r) d a) : Uses (s.run r) d a := by
    rw [other rfl fun p => by revert u p; cases s'.run r <;> simp [Uses, Plain]]; exact u
  refine ⟨same ▸ h.secrets, fun r t z tid o c e => ?_, fun r t z tid o y e => ?_, fun r r' z u u' => ?_, bound, fun rid t y e => ?_,
    fun rid t view x y e => ?_, fun r t rid view μ x y e => ?_, fun r t rid view live e => ?_,
    fun r r' d a u u' => h.uses r r' d a (use u) (use u')⟩
  · by_cases q : r = run
    · subst q; exact coin _ _ _ _ _ e
    · rw [runs r q] at e; rw [(slots r q z (by rw [e]; rfl)).1]; exact h.coin _ _ _ _ _ _ e
  · by_cases q : r = run
    · subst q; exact listed _ _ _ _ _ e
    · rw [runs r q] at e; rw [(slots r q z (by rw [e]; rfl)).1]; exact h.listed _ _ _ _ _ _ e
  · by_cases q : r = run <;> by_cases q' : r' = run
    · exact q.trans q'.symm
    · subst q; rw [runs r' q'] at u'; exact ((slots r' q' z u').2 u).elim
    · subst q'; rw [runs r q] at u; exact ((slots r q z u).2 u').elim
    · rw [runs r q] at u; rw [runs r' q'] at u'; exact h.strings r r' z u u'
  · refine (committed rid t y e).elim (fun e => ?_) id
    obtain ⟨B, u, z, v, rfl, e2, e3⟩ := h.committed rid t y e
    obtain ⟨a, b⟩ := kept B (congrArg (·.c) e2).symm (Option.isSome_of_mem v)
    exact ⟨B, b ▸ u, z, g.bound _ _ _ v, rfl, e2, a ▸ e3⟩
  · refine (ready rid t view x y e).elim (fun e => ?_) id
    obtain ⟨B, u, z, v, rfl, e2, e3, e4, e5⟩ := h.ready rid t view x y e
    obtain ⟨a, b⟩ := kept B (congrArg (·.c) e2).symm (Option.isSome_of_mem v)
    exact ⟨B, b ▸ u, z, g.bound _ _ _ v, rfl, e2, e3, sl e4, a ▸ e5⟩
  · obtain ⟨W, msg, u, z, v, rfl, e2, e3, e4, e5, e6, e7⟩ := h.opened r t rid view μ x y (other e id)
    obtain ⟨a, b⟩ := kept _ (congrArg (·.c) e2).symm (Option.isSome_of_mem v)
    exact ⟨W, msg, b ▸ u, z, g.bound _ _ _ v, rfl, e2, e3, e4, e5, e6.mono sw, a ▸ e7⟩
  · obtain ⟨W, msg, o, u, v, rfl, e2, e3, e4, e5, ⟨x, e6⟩, e7⟩ := h.told r t rid view live (other e id)
    obtain ⟨a, b⟩ := kept _ (congrArg (·.c) e2).symm v
    obtain ⟨z, v⟩ := Option.isSome_iff_exists.1 v
    refine ⟨W, msg, o, b ▸ u, Option.isSome_of_mem (g.bound _ _ _ v), rfl, e2, e3, sl e4, e5.mono sw, ⟨x, sw e6⟩, fun y k q => ?_⟩
    obtain ⟨y', f1, f2⟩ := e7 y k q
    exact ⟨y', g.live f1, a ▸ f2⟩
/-- Another run does not hold the string of this one. -/
theorem Link.other {k s fx run z} (h : G.Link k w l m s fx) (e : z ∈ runString (s.run run)) {r} (n : r ≠ run) {z'}
    (u : z' ∈ runString (s.run r)) : z' ≠ z := fun q => n (h.strings r run z' u (q ▸ e))
theorem Link.slot {k s fx r z} (h : G.Link k w l m s fx) (u : z ∈ runString (s.run r)) : (m.slot k.i.2 z).isSome := by
  cases e : s.run r <;> rw [e] at u <;> cases u
  · obtain ⟨-, _, q⟩ := h.coin _ _ _ _ _ _ e; exact Option.isSome_of_mem q
  · obtain ⟨-, -, _, _, q⟩ := h.listed _ _ _ _ _ _ e; exact Option.isSome_of_mem q
variable {Γ : Ghost L} {s : Left G.F} {t : G.Right} {i : Seat L} {run : ℕ} {x₀ : Input' L kem} {z : Seed} {x : Input} {p : State E}
  {v' : Vault L kem} (S : G.Begins Γ s t i run x₀ z x p)
include S
/-- A step that changes no attempt and no note. -/
theorem Begins.quiet {out : Output} {s' : State E}
    (runs : go (G.host t i x₀) (thin G.P i.1 p t.h.notes run x z) (t.h.vault, t.m, t.b) = ((out, s', t.h.notes), v', m', t.b))
    (real : eval (G.code s.v i) (stepWith (G.fill (t.who i p) p) run x z) = (out, G.fill (t.who i p) s')) (same : s'.secrets = p.secrets)
    (mid : G.Mid' s i run x₀ z v' m' t.b) (grown : t.h.vault.log ⊆ v'.log)
    (done : Only' (G.code s.v i) (Done s.v v' i) (stepWith (G.fill (t.who i p) p) run x z)) (only : Only i t.m m') (tries : m'.tries = t.m.tries)
    (settled : m'.settled = t.m.settled) (next : m'.next = t.m.next ∨ ∃ k, x = .start k ∧ m'.next = t.m.next + k.extra + 1)
    (strings : ∀ y, (m'.slot i.2 y).isSome → (t.m.slot i.2 y).isSome ∨ y = z ∧
      z ∈ begun (G.code s.v i) (stepWith (G.fill (t.who i p) p) run x z) ∧ ∀ u k, Done s.v v' i i.2 (.coins i.2 z u k))
    (link : G.Link (t.who i p) (G.added s i run x₀ out) (G.hashed' s i run x₀ z) m' s' (t.h.notes.fixed i)) : G.Ends Γ s t i run x₀ z :=
  S.ends runs real same mid ⟨rfl, rfl⟩ grown done
    (S.rel.tidy.keep S.rel.low.good only.grows only.marked settled fun _ _ _ => by rw [took, tries]) only (fun _ _ => rfl)
    ⟨List.Subset.refl _, fun B a _ u => S.rel.signs.tries _ B a (tries ▸ u)⟩
    ⟨List.Subset.refl _, fun B a _ W u => S.rel.signs.views _ B a W (by rw [took, ← tries]; exact u)⟩ next strings link
    (fun _ _ _ _ u => .inl (tries ▸ u)) fun _ _ _ _ u => .inl (tries ▸ u)
/-- A refusal. -/
theorem Begins.refuse (runs : thin (CT := kem.CT) G.P i.1 p t.h.notes run x z = pure (.refused, p, t.h.notes))
    (real : stepWith (G.fill (t.who i p) p) run x z = pure (.refused, G.fill (t.who i p) p)) : G.Ends Γ s t i run x₀ z :=
  S.quiet (out := .refused) (s' := p) (by rw [runs]; rfl) (by rw [real]; rfl) rfl S.mid (List.Subset.refl _) (real ▸ only_pure _) (.refl ..)
    rfl rfl (.inl rfl) (fun _ => .inl) (S.link.still (G.added_sub ..) S.hashed_sub)
/-- The run stops, and the memory changes at most at the slot of its string. -/
theorem Begins.stop (runs : go (G.host t i x₀) (thin G.P i.1 p t.h.notes run x z) (t.h.vault, t.m, t.b) =
      ((.dropped, p.put run .idle, t.h.notes), t.h.vault, m', t.b))
    (real : eval (G.code s.v i) (stepWith (G.fill (t.who i p) p) run x z) = (.dropped, (G.fill (t.who i p) p).put run .idle))
    (mid : G.Mid' s i run x₀ z t.h.vault m' t.b) (done : Only' (G.code s.v i) (Done s.v t.h.vault i) (stepWith (G.fill (t.who i p) p) run x z))
    (only : Only i t.m m') (tries : m'.tries = t.m.tries) (settled : m'.settled = t.m.settled) (bound : m'.bound = t.m.bound)
    (next : m'.next = t.m.next) {y} (own : y ∈ runString (p.run run)) (slot : ∀ y', y' ≠ y → m'.slot i.2 y' = t.m.slot i.2 y') :
    G.Ends Γ s t i run x₀ z := by
  refine S.quiet runs (real.trans (congrArg _ (fill_put _ _ run .idle))) rfl mid (List.Subset.refl _) done only tries settled (.inl next)
    (fun y' u => .inl ?_)
    (S.link.change (run := run) (G.added_sub ..) S.hashed_sub only.grows rfl (fun _ => put_ne _ _) (by rw [put_self]; trivial)
      (fun r n y' u => ⟨slot y' (S.link.other own n u), by rw [put_self]; nofun⟩) (by rw [put_self]; nofun) (by rw [put_self]; nofun)
      (fun _ _ _ => ⟨by rw [tries], rfl⟩) (bound ▸ S.link.bound) (fun _ _ _ => .inl) fun _ _ _ _ _ => .inl)
  by_cases c : y' = y
  exacts [c ▸ S.link.slot own, slot y' c ▸ u]
end World
end Graupel.Reshare.Moves.Mirror
