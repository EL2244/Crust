import MoulinHelped.LateNames.Light.Proof
import MoulinHelped.LateNames.Light.Circuit
import MoulinHelped.LateNames.More.Main
import MoulinHelped.Sealed.Algorithm.Proof
/-! # The light solvers as algorithms, and the circuits in the bounds -/
noncomputable section
namespace MoulinHelped.LightSimulator
open MoulinMajority
open Classical Common Shared.Games Moulin.Proof MoulinMajority.IdealSigner MoulinMajority.Reduction MoulinHelped.Clean MoulinHelped.KeyOnly
theorem algorithmsLate : AlgorithmsLate := fun G κ all ok => by
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  have : Nonempty Pair := ⟨0⟩
  obtain ⟨sm, -⟩ := KeyOnly.shapes G κ
  obtain ⟨⟨-, -, a, b, c⟩, -, -, a', b', c'⟩ := (servesLate G ok).2 κ all
  exact ⟨Hop.Shaped.reduction a (fun _ => rfl) rfl b (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Common.Out) (.inr (.inr ⟨c, le_rfl⟩)),
    Hop.Shaped.reduction a' (fun _ => rfl) rfl b' (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Common.Out) (.inr (.inr ⟨c', le_rfl⟩))⟩
theorem heavyServes : HeavyServes := fun G κ all => by
  obtain ⟨⟨a, b⟩, a', b'⟩ := LateNames.solvers_shape G κ all
  exact ⟨⟨fun A i => .of_eq (congrFun (a A) i).symm, fun _ => rfl, b⟩, fun A i => .of_eq (congrFun (a' A) i).symm, fun _ => rfl, b'⟩
theorem sameAdvantage : SameAdvantage := fun G κ all A _ ok =>
  ⟨Forms.nma_same _ _ fun _ => ((servesLate G ok).2 κ all).1.1 A _, Sealed.recover_tables fun k σ h s _ => ((servesLate G ok).2 κ all).2.1 A k σ h s,
    Forms.nma_same _ _ fun _ => (((servesLate G ok).2 κ all).2.1 A _).bind fun _ => .refl _⟩
theorem forgerIn : LateNames.ForgerInBound := fun G all κ A q d h N ok s c => by
  obtain ⟨⟨_, -, -, -, -, -, -, r⟩, -⟩ := LateNames.solvers_are_algorithms G κ all
  obtain ⟨⟨_, -, -, -, -, -, -, r'⟩, -⟩ := algorithmsLate G κ all ok
  obtain ⟨-, W, i₁, i₂, code, side, e⟩ := (r A q d h N s).1 c
  obtain ⟨-, W', j₁, j₂, code', side', e'⟩ := (r' A q d h N s).1 c
  exact ⟨⟨W, i₁, i₂, code, side, fun b => ⟨e b, Sealed.Shape.nma_tables (let ⟨_, _, _, _, t⟩ := e b; t)⟩⟩,
    W', j₁, j₂, code', side', fun b => ⟨e' b, (sameAdvantage G κ all _ [] ok).1.symm.trans (Sealed.Shape.nma_tables (let ⟨_, _, _, _, t⟩ := e' b; t))⟩⟩
theorem finderIn : LateNames.FinderInBound := fun G all κ A q d h N ok s c => by
  obtain ⟨-, _, -, -, -, -, -, -, r⟩ := LateNames.solvers_are_algorithms G κ all
  obtain ⟨-, _, -, -, -, -, -, -, r'⟩ := algorithmsLate G κ all ok
  obtain ⟨-, W, i₁, i₂, code, side, e⟩ := (r A q d h N s).1 c
  obtain ⟨-, W', j₁, j₂, code', side', e'⟩ := (r' A q d h N s).1 c
  exact ⟨⟨W, i₁, i₂, code, side, fun b => ⟨e b, Sealed.recover_tables (let ⟨_, _, _, _, t⟩ := e b; t)⟩⟩,
    W', j₁, j₂, code', side', fun b => ⟨e' b, (sameAdvantage G κ all _ [] ok).2.1.symm.trans (Sealed.recover_tables (let ⟨_, _, _, _, t⟩ := e' b; t))⟩⟩
end MoulinHelped.LightSimulator
