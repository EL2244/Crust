import MoulinMajority.Witness.PackedOnBytes.ReachWMachTLow
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem mach_read_zero (s n : ℕ) : Stream.read (fun _ => 0) s n = zeros n := by
  simp [Stream.read, zeros, Moulin.Engine.nth, List.map_const']

theorem mach_named_append (m : Below) (v : Bytes) (n : ℕ) (hn : machNamed m n) :
    ((m.2.1.names ++ [v]).getD n []).length = 64 := by
  unfold machNamed at hn
  by_cases h : n < m.2.1.names.length
  · rw [List.getD_append _ _ _ _ h]; exact hn
  · rw [List.getD_eq_default _ _ (by omega)] at hn; simp at hn

end MoulinMajority.ByteMove.PkWit.R5
