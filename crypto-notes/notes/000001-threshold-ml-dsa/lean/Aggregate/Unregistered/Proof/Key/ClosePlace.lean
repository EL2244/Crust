import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Unregistered.Statement.Key.WideDefs

open Aggregate.Circuit.Compact Finset

namespace Aggregate.Circuit.Unregistered.Close

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ

theorem flat_length {α : Type} (m : ℕ) (R : ℕ → List α) (hR : ∀ b, (R b).length = m) :
    ∀ k, ((List.range k).flatMap R).length = m * k
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flat_length m R hR k, List.flatMap_singleton, hR,
      Nat.mul_succ]

theorem filled_length (n : ℕ) (L : List GenRow) (h : L.length ≤ n) : (filled n L).length = n := by
  simp only [filled, List.length_append, List.length_replicate]; omega

theorem full_rows : fullCirc.genRows =
    (List.range 30).flatMap (fun b => filled 2048 (blockCirc.genRows.map (renG (blockWord b)))) ++
      filled 4096 (sigCirc.genRows.map (renG sigWord)) := by simp only [fullCirc]

theorem full_units : fullCirc.units =
    (List.range 30).flatMap (fun b => blockCirc.units.map (renU (128 * b + ·) (blockWord b))) ++
      sigCirc.units.map (renU (3840 + ·) sigWord) := by simp only [fullCirc]

end Aggregate.Circuit.Unregistered.Close
