import Graupel.Keygen.Program.Fixed.Main
import Graupel.Keygen.Program.Witness.Guess
/-! # The start names the fixed matrices, and a small right side on real messages -/
noncomputable section
namespace Graupel.Keygen.Program.Witness
open Classical Finset Common MoulinUnaided.EngineWire
open Moulin.Engine (Setup nth soundnessError factor)
open MoulinUnaided.Engine.Shared (trapdoorTerms hidingTerms)

/-- A task that deals nothing and cites seed 0 reads the fixed matrices W. **Control.** From the start of OnWire in Joined it is refused. -/
def ReadsFixed : Prop := ∀ (G : Setup) (L : Limits) W P k, G.Ok → (Fixed.desk L W).matrices L W ⟨.batch P L.first 0 k⟩ = some W ∧
  Desk.matrices L W (⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩ : Desk G) ⟨.batch P L.first 0 k⟩ = none
/-- On real messages the chance for the protocol guess is at most the terms of Fixed.OnWire, with 1 / |F| for the ideal game. -/
def GuessOnWire : Prop := ∀ T N C R n (Γ : Suite (setup T N C R)) (Φ : Wider Γ) (L : Limits)
  (A : Asker (rest (guess N C) T N C R).face Γ Moulin.F) m q, Sized T N C → Asks A m q →
  let ρ := rules T N C R n; let K := (rest (guess N C) T N C R).after layout; let P := (draw (guess N C) T N C R).after layout
  let ν := naming L (setup T N C R); let B := Fixed.compileParts L (drawingParts Φ A)
  Fixed.wholeChance Φ ρ L K A ≤ trapdoorTerms ν ρ P B + soundnessError n + factor n *
    (hidingTerms ν ρ P B + 1 / Fintype.card Moulin.F) + Fixed.wholeCost Φ ρ L K A m q

theorem reads_fixed : ReadsFixed := fun G L W P k hG => by
  refine ⟨?_, rfl⟩
  simp only [Desk.matrices, Fixed.desk, Nat.zero_mod, if_true, Option.map_some]
  refine congrArg some (funext fun j => ?_)
  split_ifs with hj
  · have p := hG.1 j
    have x : ∃ i ∈ G.on L.first, G.point i = G.point j - 1 + 1 := ⟨j, hj, by omega⟩
    rw [nth, dif_pos (show G.point j - 1 < 128 by omega)]
    exact (dif_pos x).trans (congrArg W ((hG.2 L.first).1.injOn x.choose_spec.1 hj (by rw [x.choose_spec.2]; omega)))
  · rfl
theorem guess_on_wire : GuessOnWire := fun T N C R n Γ Φ L A m q h hA =>
  (Fixed.Main.on_wire _ _ T N C R n Γ Φ L A m q h hA).trans <| by
  have : 0 ≤ factor n := (Real.exp_pos _).le
  gcongr
  exact guess_small N C _
end Graupel.Keygen.Program.Witness
