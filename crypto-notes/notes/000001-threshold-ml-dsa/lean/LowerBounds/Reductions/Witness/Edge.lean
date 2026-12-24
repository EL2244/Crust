import LowerBounds.Reductions.Proof.Edge
/-! # Witness and control for the mass near the edge

One coefficient with edge `e = 5`, masks in `[0, 4)` and opened values uniform on `[-6, 10)`, so `a = 1/16` and the bound at
`j = 0` is `2 a / 4 = 2/64`. A test on the opened value that lets nothing cross the edge meets it. A test that could read the
mask would keep four times as much, so the mask must stay apart from the view. -/
noncomputable section
namespace LowerBounds.Reductions.Witness
open Common Finset
open scoped ENNReal

/-- The test passes the opened values that no mask carries beyond the edge. -/
def safe : Masked (Fin 16) 1 := ⟨unif _, fun v _ => v - 6, fun v => 4 ≤ v.val ∧ v.val ≤ 11, 0⟩

theorem count (E : Fin 16 × (Fin 1 → ℤ) → Prop) (E' : Fin 16 × (Fin 1 → Fin 4) → Prop) [DecidablePred E']
    (h : ∀ v m, E (v, fun i => (v : ℤ) - 6 - (0 + (m i : Fin 4))) ↔ E' (v, m)) :
    chance (safe.attempt 4) E = #{x | E' x} / 64 := by
  simp only [chance_eq, Masked.attempt, mean_bind, mean_map, safe, h]
  rw [← mean_unif_prod fun x => ind (E' x), mean_unif, card_filter]
  push_cast [ind]
  congr 1
  exact sum_congr rfl fun x _ => by congr

theorem edge_met : (∀ i x, chance safe.view (fun v => safe.passes v ∧ safe.opened v i = x) ≤ 1 / 16) ∧
    chance (safe.attempt 4) (fun (v, z) => safe.passes v ∧ ∃ i, 5 - 0 ≤ (z i).natAbs ∧ (z i).natAbs ≤ 5) = 2 / 64 ∧
    chance (safe.attempt 4) (fun (v, z) => safe.passes v ∧ ∃ i, 5 < (z i).natAbs) = 0 := by
  refine ⟨fun i x => ?_, ?_, ?_⟩
  · have := mean_unif_set {v : Fin 16 | (v : ℤ) - 6 = x} 1 (Set.encard_le_one_iff.2 fun a b ha hb => Fin.ext (by
      have := ha.trans hb.symm; omega))
    rw [Fintype.card_fin] at this
    exact (chance_eq _ _).trans_le ((mean_ind_mono _ fun _ _ => And.right).trans (by exact_mod_cast this))
  · rw [count _ (fun x => (4 ≤ x.1.val ∧ x.1.val ≤ 11) ∧ ∃ i, 5 - 0 ≤ ((x.1 : ℤ) - 6 - (0 + x.2 i)).natAbs ∧
      ((x.1 : ℤ) - 6 - (0 + x.2 i)).natAbs ≤ 5) fun _ _ => Iff.rfl, show #_ = 2 by decide +kernel]; rfl
  · rw [count _ (fun x => (4 ≤ x.1.val ∧ x.1.val ≤ 11) ∧ ∃ i, 5 < ((x.1 : ℤ) - 6 - (0 + x.2 i)).natAbs) fun _ _ => Iff.rfl,
      show #_ = 0 by decide +kernel]; simp

/-- A test on the response itself lets nothing cross the edge either, and keeps `8/64` there. -/
theorem mask_hidden_needed :
    chance (safe.attempt 4) (fun (_, z) => (∀ i, (z i).natAbs ≤ 5) ∧ ∃ i, 5 - 0 ≤ (z i).natAbs ∧ (z i).natAbs ≤ 5) = 8 / 64 := by
  rw [count _ (fun x => (∀ i, ((x.1 : ℤ) - 6 - (0 + x.2 i)).natAbs ≤ 5) ∧ ∃ i, 5 - 0 ≤ ((x.1 : ℤ) - 6 - (0 + x.2 i)).natAbs ∧
    ((x.1 : ℤ) - 6 - (0 + x.2 i)).natAbs ≤ 5) fun _ _ => Iff.rfl, show #_ = 8 by decide +kernel]; rfl

end LowerBounds.Reductions.Witness
