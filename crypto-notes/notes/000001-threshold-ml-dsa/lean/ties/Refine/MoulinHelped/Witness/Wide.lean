import Refine.MoulinHelped.Statement.Game
import Refine.MoulinHelped.Witness.Party
import MoulinHelped.Model.CleanBound
import MoulinHelped.Witness.OnBytes.Kit
/-! # The premises of the bounds at full size -/
noncomputable section
namespace Refine.Helped
open _root_.MoulinHelped _root_.MoulinHelped.Clean Finset
/-- The premises of the bounds hold together at 2^56 moves, 2^64 runs, 2^23 keys and eight parties, with helpers and a corrupt party in the first
committee, and a scheme that never fails and repeats a ciphertext with chance 2^-256 at most. -/
def FullSizeMet : Prop := ∃ (G : Setup) (k : Kit G), k.Ok ∧ Laid G ∧ Sized k.K ∧ Reach G (2 ^ 56) ∧ Sizes G (2 * 2 ^ 56) ∧ k.m = 2 ^ 39 ∧
  G.maxKeys = 2 ^ 23 ∧ G.maxRuns = 2 ^ 64 ∧ G.n = 8 ∧ #(G.members 0 ∩ G.corrupt) = 1 ∧ G.threshold 0 < #(G.members 0) ∧ k.K.fail = 0 ∧ k.K.clash ≤ 1 / 2 ^ 256
abbrev wide : Setup := { Witness.parties with
  maxRuns := 2 ^ 64, maxKeys := 2 ^ 23, maxBatches := 2 ^ 64, maxReshares := 2 ^ 56, maxAttempts := 2 ^ 64, corrupt := ({0, 5} : Finset (Fin 8)) }
theorem fullSizeMet : FullSizeMet := by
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
  refine ⟨wide, ⟨ByteMove.Wit.plainKem, id, 2 ^ 39⟩, ⟨l.ok, fun j => (l.point_le (mem_filter.2 ⟨mem_univ j, rfl⟩)).2, fun _ => rfl, made⟩, l,
    ⟨fun d => show (List.ofFn d ++ List.replicate 1504 0).length = 1568 by rw [List.length_append, List.length_ofFn, List.length_replicate],
      fun a b _ => made a b, fun _ => Iff.rfl⟩, ?_, ?_, rfl, rfl, rfl, rfl, by rw [z]; decide, by rw [z]; decide, ByteMove.Wit.plain_fail, ByteMove.Wit.plain_clash⟩
  · exact ⟨by show 2 ^ 56 ≤ 2 ^ 64; norm_num, by show 2 ^ 56 ≤ 2 ^ 64; norm_num, le_rfl, by show 256 * 2 ^ 56 ≤ 2 ^ 64; norm_num⟩
  · exact ⟨le_rfl, le_rfl, le_rfl, by norm_num⟩
end Refine.Helped
