import ExactSeeds.Robust.Witness.EngineRows
/-! An engine at the design's sizes for each valid profile with the design's test slots. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open Shares.Witness (products_two products_short)
open Robust.Witness

theorem premisesMet : PremisesMet := fun Γ most cap span V slots few small => by
  let X : Recipe Γ := { m := 8, deg := dvd_rfl, fit := by have := V.holders; omega, most, deep := 5, cap, span, blocks, levels }
  have good : X.Good := fun mode c hc => by
    rw [slots]
    dsimp only [X]
    cases c
    · rw [products_two]; cases mode <;> decide
    · rw [products_short]; cases mode <;> decide
    · exact absurd rfl hc
  obtain ⟨U, -⟩ := X.fits ∅ V good (by simp)
  exact ⟨X.engine ∅ U, X.sized _ _ small, rfl, rfl, rfl, fun _ => trivial, rfl,
    fun _ => ⟨rfl, rfl, fun mode => (by cases mode <;> decide : levels mode ≤ 5)⟩, by simp [Recipe.engine, Witness.cuts, X], rfl,
    fun C h => let ⟨U', fit⟩ := X.fits C V good h; ⟨U', fit, fun _ => X.capped C U'⟩⟩
end ExactSeeds.Robust.Proof
