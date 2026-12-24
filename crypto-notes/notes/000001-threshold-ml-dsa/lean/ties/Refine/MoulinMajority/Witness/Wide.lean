import Refine.MoulinMajority.Statement.Game
import Refine.MoulinMajority.Witness.Party
import MoulinMajority.Model.CleanBound
import MoulinMajority.Witness.OnBytes.Kit
open MoulinMajority MoulinMajority.Clean
/-! # The premises of the bounds at full size -/
noncomputable section
namespace Refine.Moulin
open Finset
/-- The premises of the bounds hold together with a corrupt party in each of two committees, room for 2^52 moves, and a
scheme that never fails and repeats a ciphertext with chance 2^-256 at most. -/
def WideMet : Prop := ∃ (G : Setup) (k : Kit G), k.Ok ∧ Laid G ∧ Sized k.K ∧ Reach G (2 ^ 52) ∧ Sizes G (2 * 2 ^ 52) ∧
  (G.maxRuns, G.maxBatches, G.maxAttempts, G.maxKeys, G.maxReshares, k.m) = (2 ^ 64, 2 ^ 64, 2 ^ 60, 2 ^ 23, 2 ^ 52, 2 ^ 39) ∧ #(G.members 0 ∩ G.corrupt) = 1 ∧ #(G.members 1 ∩ G.corrupt) = 1 ∧
  k.K.fail = 0 ∧ k.K.clash ≤ 1 / 2 ^ 256
abbrev wide : Setup := { Witness.parties with maxRuns := 2 ^ 64, maxKeys := 2 ^ 23, maxBatches := 2 ^ 64, maxReshares := 2 ^ 52, maxAttempts := 2 ^ 60, corrupt := ({0, 5} : Finset (Fin 8)) }
theorem wideMet : WideMet := by
  have z : wide.members 0 = ({0, 1, 2, 3, 4} : Finset (Fin 8)) := Witness.on_zero
  have o : wide.members 1 = ({5, 6, 7} : Finset (Fin 8)) := Witness.on_one
  have l : Laid wide := ⟨⟨Witness.laid.ok.1, fun ρ => ⟨(Witness.laid.ok.2 ρ).1, by
    match ρ with
    | 0 => rw [z]; decide
    | 1 => rw [o]; decide
    | ρ + 2 => rw [show wide.members (ρ + 2) = ∅ from Witness.on_more ρ]; simp, (Witness.laid.ok.2 ρ).2.2⟩⟩, Witness.laid.dense⟩
  have made (y m) : (ByteMove.Wit.plainKem.enc y m).1.length = 1568 := by
    show (List.ofFn m ++ List.replicate 1536 0).length = 1568
    rw [List.length_append, List.length_ofFn, List.length_replicate]
  exact ⟨wide, ⟨ByteMove.Wit.plainKem, id, 2 ^ 39⟩, ⟨l.ok, fun j => (l.point_le (mem_filter.2 ⟨mem_univ j, rfl⟩)).2, fun _ => rfl, made⟩, l,
    ⟨fun d => show (List.ofFn d ++ List.replicate 1504 0).length = 1568 by rw [List.length_append, List.length_ofFn, List.length_replicate],
      fun a b _ => made a b, fun _ => Iff.rfl⟩, by simp [Reach], by simp [Sizes], rfl, by rw [z]; decide, by rw [o]; decide,
    ByteMove.Wit.plain_fail, ByteMove.Wit.plain_clash⟩
end Refine.Moulin
