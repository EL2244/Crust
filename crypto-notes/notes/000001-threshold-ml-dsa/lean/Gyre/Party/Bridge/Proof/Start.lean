import Gyre.Party.Bridge.Proof.Mirror
/-! # The relation at the start -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed.Typed (In)

theorem starts : Starts := by
  intro p κ H E Ends gt gp ids kem coins u
  refine ⟨⟨rfl, fun j => by simp⟩, ⟨rfl, by simp⟩, ⟨rfl, rfl, rfl⟩, fun n c hc => by simp at hc, rfl, fun i r m => by simp,
    rfl, fun _ => rfl, fun k hk => by simp at hk, fun _ k hk => by simp at hk, ⟨[], List.nodup_nil, by simp, List.Forall₂.nil⟩,
    fun _ => ⟨rfl, fun _ _ => rfl⟩, by simp, ⟨fun _ => rfl, by simp⟩, by simp, by simp, fun _ _ => rfl, by simp, ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ he => absurd he List.not_mem_nil⟩,
    fun _ h => absurd h List.not_mem_nil⟩
end Gyre.Party.Bridge
