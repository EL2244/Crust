import Pingo.Game.Wire.Logic
import Pingo.Game.Wire.Frame
import Pingo.Game.Wire.Tables.Clash
import Pingo.Game.Wire.Step.RevealLive

/-! # Pingo: the data of a step Reveal, and what stays true along it -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {X : Ctx Γ} {h : Ghost Γ} {s s' : Mir Γ} {L L' : Rec Γ} {V : Touch Γ → Prop}

theorem Ctx.Held.single (H : X.Held h s L) (n : ¬ Broken X.C s L) : L.Single :=
  fun _ _ _ a b => a.inj b H.tabs.once fun c => n (.inl (.inl c))
theorem Ctx.Held.lawful (H : X.Held h s L) : Lawful X.C s.truth.tapes s.ledger := H.names.lawful
theorem Ctx.Held.legal (H : X.Held h s L) : Legal X.C s.ledger := H.names.legal
/-- The place of a content that the change does not name stays. -/
theorem Change.place_eq {C h' ct} (c : Change C V s L h s' L' h') (v : ∀ p b, ¬ V (.call (.content ct p b))) :
    s'.ledger.place ct = s.ledger.place ct := by
  by_cases n : s.ledger.place ct = none
  · rcases e : s'.ledger.place ct with _ | y
    · exact n.symm
    · exact (c.before.place_eq_none.1 n _ _ (c.old (place_mem e) (v _ _))).elim
  · exact place_now c.lawful.legal c.suffix n

/-- All states that can open have opened, apart from that of place `p` on the content `ct`. -/
def ShutBut (C : Finset (Party Γ)) (s : Mir Γ) (ct : Dig) (p : Place Γ) : Prop := ∀ c j, (c, j) ≠ (ct, p) → s.book.replied c j →
  (∀ y ∈ s.ledger.place c, j ∈ Γ.keepers y.2.1 → ∀ l, y.2.2.S l ∉ C → ¬ Γ.Active y.2.1 l → s.book.gated c l j) → s.book.opened c j

/-- The data of a step: the signer, the pool, the block, the content with its input, and the message. -/
structure Job (Γ : Family) where
  (Y : Layout Γ) (j : Place Γ) (pid tr ct d : Dig) (b : Serial) (mu msg : Bytes) (cm : Slot Γ → Dig)
namespace Job
variable (J : Job Γ)
/-- What is known once the content is hashed. -/
structure Known (X : Ctx Γ) (h : Ghost Γ) (s : Mir Γ) (L : Rec Γ) : Prop where
  layout : s.ledger.layout J.pid = some J.Y
  lt : J.b < J.Y.blocks
  owner : h.owner J.pid J.j ≠ none
  ready : h.ready J.pid J.j = some J.tr
  turned : ∃ m, L.Turned J.tr J.pid J.Y m
  content : L.Gave (.content J.tr J.b J.mu J.cm J.d) J.ct
  note : ⟨.note (List.ofFn J.cm), ()⟩ ∈ L
  approved : ∃ n r, (s.book.desk (J.Y.S J.j)).approved n = some (univ.map J.Y.S.toEmbedding, r) ∧ format r = J.msg
  digests : L.Digests X.p.key J.msg J.mu
  only : ∀ x, s.ledger.place x = some (J.pid, J.b, J.Y) → s.ledger.Has (.bind x J.j) → x = J.ct
/-- The calls that name the content and bind the signer. -/
@[simp] def enters (t : Touch Γ) : Prop := t = .call (.content J.ct J.pid J.b) ∨ t = .call (.bind J.ct J.j)
/-- The call that opens the state of place `p`. -/
@[simp] def opens (p : Place Γ) (t : Touch Γ) : Prop := ∃ x, t = .call (.opens J.ct p x)
/-- All calls of the step. -/
@[simp] def all (t : Touch Γ) : Prop := J.enters t ∨ (∃ p, t = .call (.gate J.ct J.j p)) ∨ (∃ x, t = .call (.reply J.ct J.j x)) ∨
  ∃ p, J.opens p t
variable {J}
theorem Known.honest (K : J.Known X h s L) (H : X.Held h s L) : J.Y.S J.j ∉ X.C := H.names.honest K.owner K.layout
/-- The content has no other place. -/
theorem Known.place (K : J.Known X h s L) (H : X.Held h s L) (n : ¬ Broken X.C s L) {y} (e : s.ledger.place J.ct = some y) :
    y = (J.pid, J.b, J.Y) := by
  obtain ⟨-, tr, m, mu, cm, x, t, c, -⟩ := (H.names.content _).2 y e
  obtain ⟨m', t'⟩ := K.turned
  obtain ⟨rfl, e₁, -⟩ := Point.content.inj (H.single n _ _ _ K.content c)
  obtain ⟨e₂, e₃, -⟩ := t.inj t' H.tabs.once fun c => n (.inl (.inl c))
  exact Prod.ext e₂ (Prod.ext e₁.symm e₃)
theorem Known.frame (K : J.Known X h s L) (c : Change X.C V s L h s' L' h) (v : ∀ t, V t → J.all t) : J.Known X h s' L' := by
  obtain ⟨m, t⟩ := K.turned
  obtain ⟨n, r, a, e⟩ := K.approved
  refine ⟨c.lawful.legal.layout_later c.suffix K.layout, K.lt, K.owner, K.ready, ⟨m, t.mono c.record⟩, K.content.mono c.record,
    c.record.subset K.note, ⟨n, r, ?_, e⟩, K.digests.mono c.record, fun x p b => by_contra fun ne => ne (K.only x ?_ ?_)⟩
  · rcases c.approved (J.Y.S J.j) n with q | ⟨q, -⟩
    · exact q.trans a
    · simp [a] at q
  · rwa [c.place_eq fun p b q => by simpa [ne] using v _ q] at p
  · exact c.old b fun q => by simpa [ne] using v _ q
end Job
end Pingo.Game
