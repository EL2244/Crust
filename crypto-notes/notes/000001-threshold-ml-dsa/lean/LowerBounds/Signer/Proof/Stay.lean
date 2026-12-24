import LowerBounds.Signer.Statement.Stay
import LowerBounds.Signer.Proof.Deadline
/-! # Proof of the deadlines for members who stay

Finitely many committees are named at any tick, so each item is held for a finite time. -/
noncomputable section
namespace LowerBounds.Signer.Deadline.Proof
open Classical Function

variable {P : Type} {T : Terms P}

theorem not_allLeave [Finite P] (h : ∀ e, (T.committee e).Nonempty ∧ T.named e ≤ T.stop e) : ¬ T.AllLeave := fun hL => by
  choose g hg using fun e => (h e).1
  obtain ⟨p, hp⟩ := Finite.exists_infinite_fiber g
  have hp : (g ⁻¹' {p}).Infinite := Set.infinite_coe_iff.1 hp
  obtain ⟨e₀, he₀⟩ := hp.nonempty
  obtain ⟨b, hb⟩ := hL e₀ _ (hg e₀)
  obtain ⟨e, he, hlt⟩ := hp.exists_gt b
  have h1 : g e = g e₀ := (Set.mem_singleton_iff.1 he).trans (Set.mem_singleton_iff.1 he₀).symm
  have h2 := hb.2 e (h1 ▸ hg e)
  have h3 : e ≤ T.named e := T.inTurn.le_apply
  have h4 := (h e).2
  omega

/-- There is a tick at which the terms of all committees named at tick `s` have ended. -/
theorem all_ended (s : ℕ) : ∃ t, ∀ e, T.named e ≤ T.height s → T.stop e ≤ T.height t := by
  obtain ⟨t, ht⟩ := T.passes ((Finset.range (T.height s + 1)).sup T.stop)
  exact ⟨t, fun e he => (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le (T.inTurn.le_apply.trans he)))).trans ht⟩

theorem stay : Stay := by
  refine fun P T => ⟨fun _ => not_allLeave, fun D init f hU => ?_⟩
  intro S
  have all : ∀ s p d m, Sends D S init s p d m → ∃ t, Arrived D S init t s p d m := fun s p d m hm => ⟨_, arrives hm rfl⟩
  have fair : Fair D S init f := by
    refine ⟨fun s p q m hm _ => all _ _ _ _ hm, fun m G hG h => ?_⟩
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < G.card)
    obtain ⟨s, -, hs⟩ := h p hp 0
    obtain ⟨t, ht⟩ := all _ _ _ _ hs
    exact ⟨t, s, p, ht⟩
  have none : ∀ q t, ¬ ReadsInTerm T D S init q t := by
    rintro q t ⟨-, s, p, d, m, e, hm, -, -, hp, h1, h2⟩
    rw [hU] at h1 h2
    rcases (arrived_iff.1 hm).2.2 with h | h
    · simp [hp] at h
    · simp only [S, late] at h
      exact absurd ((Nat.sInf_mem (all_ended s) e h1).trans (T.rises (by exact_mod_cast h))) (not_le.2 h2)
  exact ⟨fair, all, fun s p d m hm hp => arrived_iff.2 ⟨hm, by omega, .inl hp⟩, none, fun hN t ht => by
    obtain ⟨q, u, -, h⟩ := hN _ fair t ht
    exact none q u h⟩

end LowerBounds.Signer.Deadline.Proof
