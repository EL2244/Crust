import MoulinMajority.Main
/-! # The solvers over ideal channels have named circuits

The bounds of `Secrecy` read the forger, the finder and the solvers of MLWE and SelfTargetMSIS at the shadow of a quantum adversary.
Each of them is a reduction in the strong form, which names the circuits. Calls are counted, and work is not. -/
noncomputable section
namespace MoulinMajority.Algorithms.Ideal
open Common MoulinMajority.Reduction MoulinMajority.KeyOnly
open Moulin.Proof.Chain (Written)

/-- Around a quantum adversary of the usual model, each solver is a quantum algorithm with one call for each of the adversary's, and with two in general. -/
def Named : Prop := ∀ (G : Setup) κ, let C := G.caps
  (∀ all, (∃ ans, Hop.Reduction (forging G all κ) Move.isOra (fun _ => true) (fun A => KeyOnly.forger C (KeyOnly.inner G all κ A))
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ans kinds 1 4522 1) ∧
    ∃ ans, Hop.Reduction (finding G all κ) Move.isOra (fun _ => true) (fun A => finder C (KeyOnly.inner G all κ A))
      (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ans kinds 1 4522 1) ∧
  (∃ ans, Hop.Reduction ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toMLWE C)))) Move.isOra (fun _ => false)
    (fun A => (toMLWE C).run (Clean.inner G κ A)) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ans kinds 1 4522 1) ∧
  ∃ ans, Hop.Reduction ((simulator G).comp ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C)))) Move.isOra (fun _ => true)
    (fun A => (toSelfTarget C).run (Clean.inner G κ A)) (fun s => ((), (), (s.2.2.1.1, s.2.2.1.2.1), s.2.2.2.set)) (Written C ·.2.2.2) ans kinds 1 4522 1

theorem named : Named := fun G κ =>
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  let ⟨sm, f, a, b⟩ := solvers_shape G κ; have s := Hop.small_of_kinds _ sm.1 sm.2
  ⟨fun all => ⟨Hop.Shaped.reduction (f all).1.2.1 (f all).1.1 rfl (f all).1.2.2.1 s (Hop.small_const Out) (.inr (.inr ⟨(f all).1.2.2.2, le_rfl⟩)),
      Hop.Shaped.reduction (f all).2.2.1 (f all).2.1 rfl (f all).2.2.2.1 s (Hop.small_const Out) (.inr (.inr ⟨(f all).2.2.2.2, le_rfl⟩))⟩,
    Hop.Shaped.reduction a.2.1 a.1 rfl a.2.2.1 s ⟨0, fun _ h => nomatch h⟩ (.inr (.inr ⟨a.2.2.2, le_rfl⟩)),
    Hop.Shaped.reduction b.2.1 b.1 rfl b.2.2.1 s (Hop.small_const Out) (.inr (.inr ⟨b.2.2.2, le_rfl⟩))⟩
end MoulinMajority.Algorithms.Ideal
