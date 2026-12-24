import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Unregistered.Proof.Key.BlockAll
import Aggregate.Unregistered.Statement.KeyTable.Ok

open Aggregate.Circuit

namespace Aggregate.Circuit.Unregistered.KOk

open Classical in
noncomputable def someA (ρ : List Octet) (k : Fin 6) (p : Fin 5) : Ring.V := fun u =>
  if h : ∃ a, ∃ n, RejNTTPoly (seedOf ρ k p) a n then (h.choose.getD u 0 : ℕ) else 0

theorem someA_is : IsExpandA someA := by
  intro ρ k p a n h u
  have e : ∃ a, ∃ n, RejNTTPoly (seedOf ρ k p) a n := ⟨a, n, h⟩
  obtain ⟨n', h'⟩ := e.choose_spec
  rw [someA, dif_pos e, (block_all.1 _ _ _ _ _ h' h).1]

end Aggregate.Circuit.Unregistered.KOk
