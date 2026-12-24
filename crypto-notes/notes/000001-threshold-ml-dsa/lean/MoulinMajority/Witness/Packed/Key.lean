import MoulinMajority.Witness.Packed.Five
import MoulinMajority.Witness.Runs.MoreKey
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset MoulinMajority Shared.Games Moulin.Proof Common

abbrev mk5 : Task five := .keygen 0

theorem mk5_ok : mk5.Ok := by
  refine ⟨subset_rfl, ?_, ?_, trivial⟩
  · show (five.members 0).Nonempty; rw [five_on0]; exact univ_nonempty_iff.2 ⟨⟨0, by decide⟩⟩
  · show five.threshold 0 ≤ #(five.members 0); rw [five_on0]; show 3 ≤ #(univ : Finset (Fin 5)); simp

theorem hon5 : hon mk5 = univ \ five.corrupt := by
  show five.members 0 \ five.corrupt = _; rw [five_on0]

theorem hon5_card : #(hon mk5) = 4 := by rw [hon5]; decide

theorem keyed_runs {g : Oracles} {T : Table five} {δ : Row → ℕ → Pair} {n : ℕ} {key : KeyInfo} {w : World five} {s : State five}
    (hk : More.Keyed g mk5 T δ n key w s) : ∀ a ∈ w.runs, a.transcript.task = mk5 := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hsub : (hon mk5).image (numberedC mk5 0) ⊆ range #(hon mk5) := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    have := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 hj)
    rw [length_sort] at this
    simpa [numberedC] using this
  have heq := eq_of_subset_of_card_le hsub (by rw [card_range, card_image_of_injOn (numberedC_inj mk5 0)])
  have hir : i ∈ range #(hon mk5) := mem_range.2 (by rw [← hk.count]; exact hi)
  rw [← heq] at hir
  obtain ⟨j, hjm, hidx⟩ := mem_image.1 hir
  have := hk.half.runs j hjm
  rw [hidx, List.getElem?_eq_getElem hi, Option.some_inj] at this
  rw [this, runAt_dg]; rfl

end MoulinMajority.Packed.Wit
