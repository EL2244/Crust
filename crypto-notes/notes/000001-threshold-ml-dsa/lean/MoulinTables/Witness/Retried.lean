import MoulinTables.Proof.Retried
import MoulinTables.Witness.Play
import MoulinTables.Witness.Two.Play

/-! # The game under a key that is drawn again can be won -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Classical
open MoulinCores.Witness (pr_one)

theorem passing {key : Key} (h : key ∈ passingKey.support) : key.2 ∈ Stock.key.support ∧ KeyTest key.2 := by
  have share : (ideal Stock.key).toOuterMeasure {key | KeyTest key.2} = Stock.key.toOuterMeasure {s | KeyTest s} := by
    rw [← mean_ind, ← mean_ind]; simp only [ideal, mean_bind', mean_pure', mean_const]
  refine ⟨?_, given_passes (test := fun key : Key => KeyTest key.2) (fun z => ?_) h⟩
  · have := support_given_subset h
    simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at this
    obtain ⟨_, -, s, hs, rfl⟩ := this; exact hs
  · have := retried.1
    rw [keyShare, ← share, z] at this; norm_num at this
/-- **The factor of `Retried` is reached.** The forger of `winnable` always wins under a key that is drawn until it passes, in both forms. -/
theorem Witness.retried_won {α : Type} :
    (∀ (p : Profile) (C C' : Finset p.Party) Q (A : Adversary p α), Only Witness.Spares A → Pr (gameRetried C C' Q (Witness.thief A)) = 1) ∧
    ∀ (p : Two.Profile) (C C' : Finset p.Party) Q (A : Two.Adversary p α), Only Two.Witness.Spares A → Pr (Two.gameRetried C C' Q (Two.Witness.thief A)) = 1 := by
  refine ⟨fun p C C' Q A hA => ?_, fun p C C' Q A hA => ?_⟩
  · rw [show gameRetried C C' Q (Witness.thief A) = sample passingKey >>= fun key => Witness.under' C C' Q key (Witness.thief A) from rfl, MoulinCores.Hash.pr_sample,
      mean_congr (g' := fun _ => 1) _ fun key hkey => ?_, mean_const, ENNReal.toReal_one]
    obtain ⟨s, hk⟩ := passing hkey
    rw [pr_one fun H a ha => (Witness.thief_ends C C' Q H (Stock.key_short s).1 (Stock.key_short s).2 A hA a ha).2 hk, ENNReal.ofReal_one]
  · rw [show Two.gameRetried C C' Q (Two.Witness.thief A) = sample passingKey >>= fun key => Two.Witness.under' C C' Q key (Two.Witness.thief A) from rfl, MoulinCores.Hash.pr_sample,
      mean_congr (g' := fun _ => 1) _ fun key hkey => ?_, mean_const, ENNReal.toReal_one]
    obtain ⟨s, hk⟩ := passing hkey
    rw [pr_one fun H a ha => (Two.Witness.thief_ends C C' Q H (Stock.key_short s).1 (Stock.key_short s).2 A hA a ha).2 hk, ENNReal.ofReal_one]

end MoulinTables
