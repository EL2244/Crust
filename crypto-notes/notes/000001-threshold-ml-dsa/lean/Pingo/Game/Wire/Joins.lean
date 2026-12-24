import Pingo.Game.Wire.Events
import Common.OracleGames.Proof.WholeTop

/-! # Pingo: the four steps give the hop from the protocol to the outer layer -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold
open scoped ENNReal

/-- A bound for each whole table gives a bound for tables drawn as they are read. -/
theorem lazy_le_of_fixed {Z α β : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z))
    (c : Common.Prog Z V α) (c' : Common.Prog Z V β) (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞)
    (h : ∀ g, mean (fixed g c) F ≤ mean (fixed g c') F') :
    mean (lazy ν c fun _ => none) F ≤ mean (lazy ν c' fun _ => none) F' := by
  let _ : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have _ : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  unfold mean at *
  rw [Common.drawn _ _ _ ν c F, Common.drawn _ _ _ ν c' F']
  exact MeasureTheory.lintegral_mono h

instance {Γ : Family} (z : Other Γ) : Finite z.Ans := by cases z <;> infer_instance
instance {Γ : Family} (z : Ora Γ) : Finite z.Ans := by
  cases z with
  | first y => exact inferInstanceAs (Finite (Dig × (Fin 37 → F)))
  | level l h v => exact inferInstanceAs (Finite (Dig × F))
  | last h x => exact inferInstanceAs (Finite F)
  | view u => exact inferInstanceAs (Finite (Dig × (Fin Γ.row.active → F)))
  | other z => exact inferInstanceAs (Finite (Other.Ans z))

/-- A bound for each table of the protocol's oracles holds in the random oracle model. -/
theorem rom_le_of_fixed {Γ : Family} {c c' : Common.Prog (Ora Γ) Ora.Ans Prop} (h : ∀ g : Table Γ, fixed g c True ≤ fixed g c' True) :
    (rom Γ).Pr c ≤ (rom Γ).Pr c' := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  unfold rom
  rw [Env.law_random, Env.law_random, ← mean_ind_true, ← mean_ind_true]
  exact lazy_le_of_fixed _ _ _ _ _ fun g => by rw [mean_ind_true, mean_ind_true]; exact h g

theorem joins : Joins := by
  intro f m r Γ C h deal A N hp hN
  have h1 := rom_le_of_fixed fun g => f Γ C A g hp.row hp.few
  have h2 := (rom Γ).pr_le_add_of_imp (mirrored C A) (A := fun r => Flawed C r ∨ Passed r) fun _ _ => id
  have h3 := m Γ C h A hp.fits
  have h4 := r Γ C A N hp.row hN
  exact h1.trans (h2.trans (add_le_add h4 h3))
end Pingo.Game
