import Refine.QuorumLock.Rows.Statement
import Refine.QuorumLock.Proof.Quorum
/-! # The tag of an honest lock is the hash of the true row's value -/
namespace Refine.QuorumLock.Rows
open Aeneas Aeneas.Std Polynomial Finset Rust quorum_lock
open _root_.QuorumLock.Opening
open scoped Classical

theorem locks_stand' : LocksStand := by
  intro F _ U X H K T f Φ α p inst m sent votes Locked x hU hX hl d fits hα honest
  have casts := fun i hi => (honest i hi).casts hU hX hl hα
  have isTrue : ∀ i ∈ Locked, fits i := fun i hi y => by
    obtain ⟨w, e, -, -, hw⟩ := casts i hi
    rw [rowOf, e]; exact hw.row y
  have accepts : ∀ i ∈ Locked, ∀ j, fits j → ¬ Rejects U H p d votes i j := by
    rintro i hi j hj ⟨w, e, -, ne⟩
    obtain ⟨w', e', -, -, hw⟩ := casts i hi
    obtain rfl : w = w' := Option.some_inj.1 (e.symm.trans e')
    exact ne (by rw [hw.tags j j.isLt, hj])
  intro i hi
  have sub : rejecters (Rejects U H p d votes) (voters p votes) i ⊆ voters p votes \ Locked := fun u hu =>
    mem_sdiff.2 ⟨(mem_filter.1 hu).1, fun h => accepts u h i (isTrue i hi) (mem_filter.1 hu).2⟩
  obtain ⟨w, e, -, -, hw⟩ := casts i hi
  exact ⟨isTrue i hi, ⟨w, e, hw.check⟩, accepts i hi, sub, (card_le_card sub).trans⟩

end Refine.QuorumLock.Rows
