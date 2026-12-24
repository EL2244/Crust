import MoulinCores.Proof.Engine.Counted.Basic

/-! # The bits that a place keeps, and what the circuit of an attempt computes from them -/
noncomputable section
namespace MoulinCores.Run
open Common Finset Classical Circuits

/-- The four top digits, and for each group of middle digits the products over its nonempty sets. -/
abbrev Kept' (cuts : List ℕ) := Fin 4 ⊕ (γ : Fin cuts.length) × {S : Finset (Fin cuts[γ]) // S.Nonempty}
abbrev keptCount (cuts : List ℕ) : ℕ := 4 + (cuts.map (2 ^ · - 1)).sum
theorem card_kept (cuts : List ℕ) : Fintype.card (Kept' cuts) = keptCount cuts := by
  have one (s : ℕ) : Fintype.card {S : Finset (Fin s) // S.Nonempty} = 2 ^ s - 1 := by
    simp only [nonempty_iff_ne_empty, Fintype.card_subtype_compl, Fintype.card_finset, Fintype.card_fin, Fintype.card_subtype_eq]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, one, keptCount]
  rw [← List.sum_ofFn]; congr 2
  exact List.ext_getElem (by simp) fun _ _ _ => by simp
def keptName (cuts : List ℕ) : Kept' cuts ≃ Fin (keptCount cuts) := Fintype.equivFinOfCardEq (card_kept cuts)
/-- The first digit of a group. -/
def offset (cuts : List ℕ) (γ : ℕ) : ℕ := (cuts.take γ).sum
/-- The kept bits for the top `t` and the middle digits of `m`. -/
def keptOf (cuts : List ℕ) (t : Fin 4 → Bit) (m : ℕ) : Kept' cuts → Bit
  | .inl i => t i
  | .inr y => ∏ i ∈ y.2.1, bitAt m (offset cuts y.1 + i)

/-- A counted circuit adds the top, the carry of the middle digits against `J`, and the dithers. -/
def CarryCircuit : Prop := ∀ (cuts : List ℕ) (n : ℕ), let w := 2 ^ cuts.foldr max 0 + 2 * n + 4
  ∃ (c : Circuit ℕ (Fin (keptCount cuts) ⊕ Fin n × Fin 4)) (top : Fin 4 → Lin ℕ ((Fin (keptCount cuts) ⊕ Fin n × Fin 4) ⊕ c.Gate)),
    c.Layered ∧ c.Within (cuts.length - 1 + topGates n) (cuts.length + 3) (n + 1) w ∧ (∀ i, (top i).Small w) ∧
    ∀ (t : Fin 4 → Bit) (m J : ℕ) (u : Fin n → Fin 4 → Bit),
      ((number fun i => (top i).value J (c.wires J (Sum.elim (keptOf cuts t m ∘ (keptName cuts).symm) fun y => u y.1 y.2)) : ℕ) : ZMod 16) =
        (number t + carryOut cuts m J 0 + ∑ h, number (u h) : ℕ)

end MoulinCores.Run
