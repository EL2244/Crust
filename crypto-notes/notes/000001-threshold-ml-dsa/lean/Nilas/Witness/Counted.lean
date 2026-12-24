import Nilas.Statement.Rows
/-! # What the count of approvals reads, and which rows are listed

`Witness/Pins` bounds the approvals of a party by its entries on a message under all vouches. The first claim here says that entries under another vouch
do not count. The second lists the rows of the specification, so that no bound at the rows can lose one. The third sizes the terms of that bound. -/
namespace Nilas.Witness
open Common ShortLived

/-- An entry of the log counts as an approval for its own party, vouch and message alone. -/
def EntriesApart : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (g : State P I) p v m e, e ≠ (p, v, m) →
  State.approvals { g with log := e :: g.log } p v m = g.approvals p v m
/-- The most signers, the budget and the cap of each row. -/
def RowsListed : Prop := (rows.map fun w => (w.tMax, w.B, w.cap)) = [(3, 227400, 4640), (5, 227400, 4640), (9, 227400, 4640),
  (17, 115500, 2357), (33, 56400, 1151), (67, 27100, 553), (128, 13600, 277)]
/-- The terms of the bound at the rows are sums of advantages and nothing else. -/
def TermsRead : Prop := ∀ (w : Row) (T L n U m : ℕ) (𝒜 : Adversary (rowParams w T) (stock L)) (x : ℝ), 0 ≤ x →
  ((∀ p, World.rom.euf65 false L (toEuf _ _ n p 𝒜) ≤ x) → World.rom.msis65 (toMsis _ _ n 𝒜) ≤ x → outer w T L n 𝒜 m ≤ (n + 1) * x) ∧
  ((∀ u, World.rom.mlwe65 (toKey w.widths (toCore _ _ n U u 𝒜)) ≤ x ∧ World.rom.stmsis65 (toSis w.widths (toCore _ _ n U u 𝒜)) ≤ x) →
    lattice w T L n U 𝒜 ≤ U * (2 * x))

theorem entriesApart : EntriesApart := fun _ _ _ _ _ _ _ h => by simp [State.approvals, h]
theorem rowsListed : RowsListed := rfl
theorem termsRead : TermsRead := fun w T L n U m 𝒜 x hx => by
  refine ⟨fun h₁ h₂ => ?_, fun h => ?_⟩
  · rw [outer, add_one_mul]
    refine add_le_add ((Finset.sum_le_card_nsmul _ _ x fun p _ => h₁ p).trans_eq (by simp)) ?_
    split_ifs
    exacts [h₂, hx]
  · exact (Finset.sum_le_card_nsmul _ _ (2 * x) fun u _ => (add_le_add (max_le hx (h u).1) (h u).2).trans_eq (two_mul x).symm).trans_eq (by simp)
end Nilas.Witness
