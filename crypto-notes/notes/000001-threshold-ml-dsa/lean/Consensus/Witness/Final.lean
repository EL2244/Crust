import Consensus.Witness.Honest
import Consensus.Proof.Core
/-! # What finality covers

The claim of finality says that a trusted header other than genesis lies at or under a finalized header. Two controls show that this is not
met by every header: with no launch no header is covered, and with no finalize vote in the log only the launched genesis
is covered. The honest run of Consensus.Witness.Honest shows the claim met by a header of its second term. -/
noncomputable section
namespace Consensus.Witness.Final
open Common Finset Classical

/-- With no launch, no header is covered. -/
theorem unlaunched (G : Setting) (log : Log) (h0 : ∀ g, ¬ Did log (.launch g)) (h : Header) :
    ¬ FinalUnder G log h := by
  intro hf
  induction hf with
  | launch d => exact h0 _ d
  | under _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-- With no finalize vote in the log, only the launched genesis is covered. A term that fits has a good member in each
quorum of its members, and that member's key must have cast the finalize vote. -/
theorem unfinalized (G : Setting) (log : Log) (h0 : ∀ i K j p g, ¬ Did log (.vote i K j (.finalize p) g)) (h : Header)
    (hf : FinalUnder G log h) : Did log (.launch h) := by
  cases hf with
  | launch d => exact d
  | @under K early x _ p A _ hfit hs hF _ hq hA hv _ _ =>
    exfalso
    have hgood : ∃ j ∈ A, ∃ i, Holds early K j i ∧ ¬ Did early (.corrupt i) ∧ ¬ Twice early K p.epoch j i := by
      by_contra hno
      have hsub : A ⊆ {j ∈ range K.size | ¬ ∃ i, Holds early K j i ∧ ¬ Did early (.corrupt i) ∧
          ¬ Twice early K p.epoch j i} := by
        intro j hj
        refine mem_filter.2 ⟨mem_range.2 (hA j hj), ?_⟩
        rintro ⟨i, h1, h2, h3⟩
        exact hno ⟨j, hj, i, h1, h2, h3⟩
      have hc := card_le_card hsub
      have hfew := hF p.epoch
      have h1 : 1 ≤ K.size := by unfold Term.Fits at hfit; exact hfit.2.2.1
      unfold quorum faults at *
      omega
    obtain ⟨j, hj, i, h1, h2, -⟩ := hgood
    obtain ⟨g, hg⟩ := hv j hj i (Holds.mono hs h1) h2
    exact h0 _ _ _ _ _ (Did.mono hs hg)

/-- In the honest run, the header of the second term lies at or under a finalized header. -/
theorem honest : FinalUnder Honest.G Honest.log Honest.b4 := by
  have g := Honest.good
  simp only [goodB, Bool.and_eq_true] at g
  exact finality_core Honest.G Honest.log le_rfl (sound_real _ _ ▸ sound g.1.1) (clean_real _ _ ▸ clean g.1.2)
    (apart _ g.2) Honest.b4 Honest.trusted4

end Consensus.Witness.Final
