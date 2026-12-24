import MoulinHelped.Adaptive.Proof.LinkOldWins
/-! # Lemmas of the static proof, for the relation with real tags -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
namespace MoulinHelped.Adaptive.Link
open MoulinHelped.Adaptive.UpBrief
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s s₂ : State G} {ds : List (Due G)} {C : Crowd G} {a : OnlineRun G} {d d' : Transcript G}
  {j : Party G} {τ n : ℕ} {γ : Gap G} {l : List Box.KeyState}
theorem held_of {no : ℕ} (h : ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = no) : ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = no ∧ s.sharesOf no j = b.own.2 ∧
    (s.down γ l).sharesOf no j = b.own.2 - γ no j := by
  have e : (s.down γ l).sharesOf no j = (s.runs.find? fun b => b.party = j ∧ b.own.1 = no).elim 0 fun b => (b.less γ).own.2 := by
    rw [State.sharesOf, less_runs, List.find?_map]
    show (Option.map _ (s.runs.find? fun b => b.party = j ∧ b.own.1 = no)).elim _ _ = _
    cases s.runs.find? fun b => b.party = j ∧ b.own.1 = no <;> rfl
  rw [e, State.sharesOf]
  cases hx : s.runs.find? fun b => b.party = j ∧ b.own.1 = no with
  | none => obtain ⟨b, hb, h⟩ := h; exact absurd (decide_eq_true h) (List.find?_eq_none.1 hx b hb)
  | some b =>
    have hp := List.find?_some hx
    simp only [decide_eq_true_eq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨b, List.mem_of_find?_eq_some hx, rfl, rfl, rfl, rfl⟩
variable (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C)
include W hC
variable (ha : a ∈ s.runs) (na : a.own.1 = C.no) (sh : C.Short a.transcript)
include ha na
include sh
theorem held_at (hj : j ∈ C.t.parties \ G.corrupt) {x : Output} (h1 : x ≠ .part) (h2 : x ≠ .wideMask) : s.sharesOf C.no j x = C.E j x := by
  obtain ⟨b, hb, rfl, nb, e, -⟩ := held_of (γ := ⟨0, 0, [], []⟩) (l := []) (entered W hC ha na sh hj)
  rw [e, own_at W hC hb nb h1 h2]
theorem less_held (hj : j ∈ C.t.parties \ G.corrupt) : (s.down γ l).sharesOf C.no j = s.sharesOf C.no j - γ C.no j := by
  obtain ⟨b, -, -, -, e, e'⟩ := held_of (γ := γ) (l := l) (entered W hC ha na sh hj)
  rw [e, e']
end MoulinHelped.Adaptive.Link
