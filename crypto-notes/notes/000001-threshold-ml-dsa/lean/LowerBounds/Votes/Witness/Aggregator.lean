import LowerBounds.Votes.Witness.Network
/-! # The count needs one hop: an aggregator passes it

Of 25 validators, the node is validator 0, the leader validator 1 and the aggregator validator 2. A batch says yes or
nothing. A validator that holds a proposal says yes to the aggregator, and the aggregator says yes to all once each
other peer has said yes. The node accepts on the aggregator's yes. All batches take one step, and `D = 3`. -/
noncomputable section
namespace LowerBounds.Votes.Network.Witness
open Classical Finset MeasureTheory
open scoped ENNReal

/-- Some batch says yes. -/
def Yes (w : ℕ → Option (ℕ × Prop)) : Prop := ∃ s b m, w s = some (b, m) ∧ m

/-- The chain with an aggregator. -/
def gather : Chain 25 Unit Prop Unit where
  P := 0
  l := 1
  ne := by decide
  μ := PMF.pure ()
  start _ := 0
  D := 3
  calm := ⟨fun t _ _ => t + 1, fun _ _ _ => Nat.lt_succ_self _⟩
  code _ x _ v y := Heard 1 v ∧ if x = 2 then ∀ i, i ∉ ({0, 1, 2} : Finset (Fin 25)) → Yes fun s => v s i else y = 2
  voted _ x v := x = 1 ∨ Heard 1 v
  accepts _ v := Yes fun s => v s 2
  recovers _ _ w := if Yes w then {()} else ∅

theorem yes_of {S : Schedule 25} {t : ℕ} {x i : Fin 25} (h : Yes fun s => gather.inbox S () t x s i) :
    ∃ s < t, gather.code () i s (gather.inbox S () s i) x := by
  obtain ⟨s, b, m, h1, h2⟩ := h
  exact ⟨s, (inbox_some h1).1, (inbox_some h1).2 ▸ h2⟩

theorem heard_calm {t : ℕ} {x : Fin 25} (hx : x ≠ 1) (ht : 1 ≤ t) : Heard 1 (gather.inbox gather.calm () t x) :=
  ⟨0, inbox_ne_none.2 ⟨hx.symm, ht⟩⟩

/-- **All premises but one hop hold with `ε = 0`, and the count fails.** The node always accepts, on new signatures
from fewer than 15 peers. -/
theorem two_hops : gather.VotesInformed ∧ gather.Safe 17 0 ∧ gather.ReadsSignatures ∧
    gather.Pr (fun ω => gather.accepts ω (gather.seen ω) ∧ (gather.signers ω).card < 17 - 2) = 1 := by
  refine ⟨fun S ω x hx h => ?_, fun S hS => ?_, fun ω v i _ _ h0 ha => ?_, ?_⟩
  · exact Heard.informed (C := gather) (fun _ => rfl) (h.resolve_left hx)
  · refine le_of_eq (measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty)
    obtain ⟨s, hs, h1, h2⟩ := yes_of hω
    refine absurd (hS ω) (not_lt.2 (le_trans ?_ (card_le_card (s := univ \ {0}) fun x hx => ?_)))
    · decide
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      by_cases e1 : x = 1
      · exact Or.inl e1
      by_cases e2 : x = 2
      · exact Or.inr (e2 ▸ h1.mono hs.le)
      · obtain ⟨r, hr, h3, -⟩ := yes_of ((if_pos rfl ▸ h2) x (by simp_all))
        exact Or.inr (h3.mono (hr.trans hs).le)
  · obtain ⟨s, b, m, h1, h2⟩ := ha
    refine ⟨s, b, m, (if_neg ?_).trans h1, h2⟩
    rintro ⟨e, hI⟩
    rw [mem_singleton] at e
    subst e
    have : Yes (gather.late 2 v) := ⟨s, b, m, (if_pos hI).trans h1, h2⟩
    exact singleton_ne_empty () ((if_pos this).symm.trans h0)
  · refine (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun ω _ => ⟨?_, ?_⟩
    · refine ⟨2, _, _, inbox_of (by decide) (le_refl 3), heard_calm (by decide) (by norm_num), ?_⟩
      rw [if_pos rfl]
      intro i hi
      have h : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by simpa using hi
      exact ⟨1, _, _, inbox_of h.2.2 (le_refl 2), heard_calm h.2.1 le_rfl, by rw [if_neg h.2.2]⟩
    · refine lt_of_le_of_lt (card_le_card (t := {2}) fun i hi => ?_) (by simp)
      have h1 : Yes (gather.late i (gather.seen ω)) := by
        by_contra hn
        simp only [Chain.signers, mem_filter] at hi
        exact hi.2 (if_neg hn)
      obtain ⟨s, b, m, h2, h3⟩ := h1
      simp only [Chain.late] at h2
      split_ifs at h2
      obtain ⟨r, -, -, h4⟩ := yes_of (S := gather.calm) (t := 3) (x := 0) (i := i) ⟨s, b, m, h2, h3⟩
      by_contra hn
      rw [if_neg (by simpa using hn)] at h4
      exact absurd h4 (by decide)

end LowerBounds.Votes.Network.Witness
