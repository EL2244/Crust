-- Counterpart under static corruption: `MoulinHelped.Proof.Invariants.Take`.
import MoulinHelped.Adaptive.Static.Proof.FlowMove
import MoulinHelped.Adaptive.Static.Proof.Packed.SizeForms
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games
variable {G : Setup} {H O Q β : Type} {R : Q → Type}

def Run.Clears (a : Run G H O Q R β) (tags : List (Tag G)) (apart : Party G → Prop) (p : Private G) (s : Outgoing G O) (b : Message G)
    (l : Party G → MoulinMajority.Vals) : Prop :=
  ¬ (s.lists ∧ l a.party ≠ b.entry a.party) ∧ ∀ j ∈ s.echo.erase a.party, j ∉ p.spoiled ∧
    (j ∉ G.corrupt → ¬ apart j ∧ ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = l j)
variable {a : Run G H O Q R β} {tags : List (Tag G)} {apart : Party G → Prop} {r : Broadcast G} {p : Private G}
theorem take_inr {q : PartySteps G O Q R β} : a.take tags apart r p = some (.inr q) ↔ ∃ k s b, a.wait = some k ∧
    a.log.head? = some (s, b) ∧ a.Clears tags apart p s b (if s.spread then p.received false else r.list) ∧
    q = k r (if s.spread then p.received false else r.list) := by
  unfold Run.take
  rcases hk : a.wait with _ | k
  · simp
  rcases hl : a.log.head? with _ | ⟨s, b⟩
  · simp
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  have key : (s.echo.erase a.party).filter (fun j => j ∈ p.spoiled ∨ j ∉ G.corrupt ∧ (apart j ∨ ∀ τ ∈ tags, ¬ (τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = (if s.spread then p.received false else r.list) j))) = ∅ ↔ ∀ j ∈ s.echo.erase a.party, j ∉ p.spoiled ∧
      (j ∉ G.corrupt → ¬ apart j ∧ ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = (if s.spread then p.received false else r.list) j) := by
    rw [Finset.filter_eq_empty_iff]
    refine forall₂_congr fun j _ => ?_
    simp only [not_or, not_and, not_forall, not_not, exists_prop]
  constructor
  · intro h
    by_cases h1 : s.lists ∧ (if s.spread then p.received false else r.list) a.party ≠ b.entry a.party
    · simp only [if_pos h1] at h; cases h
    · simp only [if_neg h1] at h
      by_cases he : (s.echo.erase a.party).filter (fun j => j ∈ p.spoiled ∨ j ∉ G.corrupt ∧ (apart j ∨ ∀ τ ∈ tags, ¬ (τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = (if s.spread then p.received false else r.list) j))) = ∅
      · rw [he] at h
        have h' : Sum.inr (k r (if s.spread then p.received false else r.list)) = Sum.inr q := h
        cases h'
        exact ⟨k, s, b, rfl, rfl, ⟨h1, key.1 he⟩, rfl⟩
      · obtain ⟨m, hm⟩ := Finset.min_of_nonempty (Finset.nonempty_of_ne_empty he)
        rw [hm] at h
        have h' : (Sum.inl (Response.complaint m) : Response G ⊕ PartySteps G O Q R β) = Sum.inr q := h
        cases h'
  · rintro ⟨k', s', b', e1, e2, ⟨h1, h2⟩, rfl⟩
    cases e1; cases e2
    simp only [if_neg h1]
    rw [key.2 h2]
    rfl

variable {w : World G} {c : ℕ}
theorem hears_inr {q : PreCommit G (PrepResult G)} : w.hears c r p = some (.inr q) ↔ ∃ a, w.runs[c]? = some a ∧
    a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr q) ∧
    (a.transcript.past.length = 0 → r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) := by
  constructor
  · intro h
    rcases ha : w.runs[c]? with _ | a
    · simp [World.hears, ha] at h
    rcases hy : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
    · simp [World.hears, ha, hy] at h
    have h' : (if a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) then (.inl .quiet : Response G ⊕ PreCommit G (PrepResult G)) else y) = .inr q := by
      simpa [World.hears, ha, hy] using h
    by_cases hc : a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)
    · rw [if_pos hc] at h'; cases h'
    · rw [if_neg hc] at h'; subst h'
      exact ⟨a, rfl, hy, fun h0 => by by_contra hn; exact hc ⟨h0, hn⟩⟩
  · rintro ⟨a, ha, hy, hn⟩
    have hc : ¬ (a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)) := fun ⟨h0, h⟩ => h (hn h0)
    unfold World.hears
    rw [ha]
    simp only [Option.bind_eq_bind, Option.bind_some, hy, Option.pure_def]
    rw [if_neg hc]
theorem hears_inl {x : Response G} (h : w.hears c r p = some (.inl x)) : ∃ a, w.runs[c]? = some a := by
  rcases ha : w.runs[c]? with _ | a
  · simp [World.hears, ha] at h
  · exact ⟨a, rfl⟩
end MoulinHelped.Adaptive
