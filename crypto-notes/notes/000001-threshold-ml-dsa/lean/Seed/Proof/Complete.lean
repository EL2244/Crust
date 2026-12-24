import Seed.Statement.Game
import Seed.Proof.UniqueAlg
/-! # Honest fields pass, and one value is named -/
noncomputable section
namespace Seed.Setup
open Classical Finset Uq
variable {F S U V P K Y : Type} [Field F] {p : Setup F S U V P}

theorem complete : p.Complete K Y := by
  intro ω s D X v j hl h0 hc hj
  by_cases hT : j ∈ D.dealers
  · have hd : derived ω s X v j 0 = trueKey ω s v j 0 := by simp [derived]
    have he : (dealt ω s D j 0).1 v = truePad ω s v j 0 := by rw [dealt, if_neg hj, honest_zero]
    refine ⟨{0}, ⟨by simp [places, hT], by simp [hT], fun h hh => ?_⟩, read_true (.inl rfl) fun h hh => ?_⟩ <;>
      obtain rfl := mem_singleton.1 hh
    · simp only [Fits, entry, if_true, hd, he, truePad]
    · simp only [gives, entry, if_true, hd, he, truePad, add_sub_cancel, point]
  · have hs : p.f s + 1 ≤ #(X.listed \ X.forged) := by
      have := le_card_sdiff X.forged X.listed
      omega
    obtain ⟨J, hJ, hn⟩ := exists_subset_card_eq hs
    have hm : ∀ h ∈ J, h ≠ 0 ∧ h ∉ X.forged := fun h hh =>
      ⟨fun e => h0 (e ▸ (mem_sdiff.1 (hJ hh)).1), (mem_sdiff.1 (hJ hh)).2⟩
    have hd : ∀ h ∈ J, derived ω s X v j h = trueKey ω s v j h := fun h hh => by simp [derived, (hm h hh).2]
    refine ⟨J, ⟨?_, by simp [hT, hn], fun h hh => ?_⟩, read_true (.inr hn.ge) fun h hh => ?_⟩
    · simpa only [places, if_neg hT] using hJ.trans sdiff_subset
    · simp only [hd h hh, Fits, entry, if_neg (hm h hh).1, file, if_neg (hm h hh).2, trueFile, check_sub, truePad,
        sub_sub_cancel]
    · simp only [hd h hh, gives, entry, if_neg (hm h hh).1, file, if_neg (hm h hh).2, trueFile, truePad, Prod.fst_sub,
        add_sub_cancel]

theorem signedSeed (P Y : Type) : SignedSeed P Y := by
  intro T signers corrupt named y y' hn hf hx hy
  obtain ⟨j, hj, hc⟩ := exists_mem_notMem_of_card_lt_card (hf.trans_le hn)
  exact (hy j hj).symm.trans (hx j hc)
end Seed.Setup
