import GyreHelped.Engine.Proof.Circuit.Basic
import GyreHelped.Engine.Proof.Circuit.Places
/-! # The count of shows

Each round asks one show for each of its names, and the lists of names read no opened value. -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common

attribute [local irreducible] opens

/-- A group asks `shows κ` shows along every path. -/
theorem prepareBy_asks {κ : ℕ} {S : Type} [AddCommGroup S] [Module Fq S] (pub : (Fin κ → Fq) →ₗ[Fq] S)
    (step : Fin 3 → Fq → Fq → Fq → Fq) (A : Mat) (τ : ℕ → S) : (prepareBy pub step A τ).Asks (shows κ) := by
  unfold prepareBy
  dsimp only
  refine Circ.Asks.of_eq (asks_opens fun _ => asks_opens fun _ => asks_opens fun _ => asks_opens fun _ =>
    asks_opens fun _ => asks_opens fun _ => asks_opens fun _ => asks_opens fun _ => asks_opens fun _ => asks_opens fun _ =>
    asks_opens fun _ => asks_opens fun _ => asks_opens fun _ => Circ.asks_pure _) ?_
  rw [shows_eq]
  split_ifs <;>
  simp only [List.length_append, List.length_map, List.length_nil, List.length_finRange, length_bitList, length_tritList,
    length_testList, length_cands, length_pairs]

/-- **Counts.** -/
theorem counts : Counts := by
  intro S _ _ κ B pub A τ
  unfold groups
  exact Circ.Asks.all fun _ => prepareBy_asks pub _ A _
end GyreHelped.Engine.Circuit
