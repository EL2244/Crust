import MoulinHelped.Witness.Fast.DuoPathSpec
open Common
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset MoulinHelped MoulinHelped.Witness Shared.Games Moulin.Proof

theorem keyed_runs_of {G : Setup} {g : Oracles} {t : Task G} {T : Table G} {δ : Row → ℕ → Pair} {n : ℕ} {key : KeyInfo}
    {w : World G} {s : State G} (hk : More.Keyed g t T δ n key w s) : ∀ a ∈ w.runs, a.transcript.task = t := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hsub : (hon t).image (numberedC t 0) ⊆ range #(hon t) := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    have := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 hj)
    rw [length_sort] at this
    simpa [numberedC] using this
  have heq := eq_of_subset_of_card_le hsub (by rw [card_range, card_image_of_injOn (numberedC_inj t 0)])
  have hir : i ∈ range #(hon t) := mem_range.2 (by rw [← hk.count]; exact hi)
  rw [← heq] at hir
  obtain ⟨j, hjm, hidx⟩ := mem_image.1 hir
  have := hk.half.runs j hjm
  rw [hidx, List.getElem?_eq_getElem hi, Option.some_inj] at this
  rw [this, runAt_dg]; rfl

theorem start_of_keyed : StartOfKeyed := by
  intro G g ρ mk T δ n key w s xs K hG hmk hB hnb hp hk
  subst hmk
  have hon_eq : hon (Task.batch (G.members ρ) key K : Task G) = hon (Task.keygen ρ : Task G) := rfl
  obtain ⟨c, -, hrec, hall⟩ := hk.line
  refine ⟨⟨fun j hj => ⟨_, hrec j (hon_eq ▸ hj)⟩, ?_, hB, fun a ha => ?_, hk.half.named, tables_runs hp.1⟩,
    ⟨c, fun x hx _ => (hall x hx).2⟩, fun y hy => ?_, (PathN.met g hp).trans rfl, hk.home⟩
  · rw [hk.count, hon_eq]; omega
  · rw [keyed_runs_of hk a ha]; simp [Task.cap]
  · rw [hk.passed] at hy; simp at hy; rw [hy]
end MoulinHelped.Fast.Witness
