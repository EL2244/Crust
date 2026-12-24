import MoulinHelped.LateNames.More.Shapes
import MoulinHelped.LateNames.More.Checks
import MoulinHelped.LateNames.More.Moves
import MoulinHelped.LateNames.More.Consistent
import MoulinHelped.LateNames.More.Won
import MoulinHelped.LateNames.More.Forms
/-! # The further theorems for the game with late names -/
namespace MoulinHelped.LateNames
open MoulinMajority
open Common Finset Real MoulinHelped.Forms
theorem unforgeable_from_stock_signer : UnforgeableFromStockSigner := Forms.fromStock
theorem unforgeable_from_lattices : UnforgeableFromLattices := Forms.fromLattices
theorem unforgeable_from_lattices_quantum : UnforgeableFromLatticesQuantum := Forms.fromLatticesQuantum
theorem key_consistent : KeyConsistent := Consistent.keyConsistent
theorem stored_shares : StoredShares := Consistent.stored
theorem secret_from_key_only : SecretFromKeyOnly := fun G A n M P pre h t => by
  refine (secret.1 G A n M P h t true).2.trans (add_le_add ?_ le_rfl)
  unfold KeyOnly.boundLate loss
  refine add_le_add le_rfl (add_le_add le_rfl (sum_le_sum fun κ _ => add_le_add (mul_le_mul_of_nonneg_left (rpow_le_rpow ?_ ?_ (by norm_num)) (by norm_num)) le_rfl))
  · exact add_nonneg (add_nonneg (KeyOnly.nma_nonneg _) (KeyOnly.recover_nonneg _)) (by unfold fixedPoint; positivity)
  · exact add_le_add (add_le_add (nma_eq _).le (recover_le _ pre)) le_rfl
theorem solvers_shape : SolversShape := KeyOnly.shapesL
open Shared.Games Moulin.Proof Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Reduction in
theorem solvers_are_algorithms : SolversAreAlgorithms := fun G κ all => by
  obtain ⟨sm, -⟩ := KeyOnly.shapes G κ
  obtain ⟨⟨a, b, c, d⟩, a', b', c', d'⟩ := solvers_shape G κ all
  have : Nonempty (Bytes × Sig) := ⟨([], ⟨[], 0, fun _ => false⟩)⟩
  have : Nonempty Pair := ⟨0⟩
  exact ⟨Hop.Shaped.reduction (L := KeyOnly.forgingAll G all κ) b a rfl c (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Out) (.inr (.inr ⟨d, le_rfl⟩)),
    Hop.Shaped.reduction (L := KeyOnly.findingAll G all κ) b' a' rfl c' (Hop.small_of_kinds _ sm.1 sm.2) (Hop.small_const Out) (.inr (.inr ⟨d', le_rfl⟩))⟩
theorem host_is_answer : HostIsAnswer := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
theorem same_game : SameGame := fun G α last => ⟨same_chance last, same_honest G α last⟩
theorem name_changes_message : NameChangesMessage := Moves.changes
theorem shift_moves_log : ShiftMovesLog := Moves.logs
theorem name_moves_resharing : NameMovesResharing := Moves.reshares
theorem old_names_idle : OldNamesIdle := Moves.idle
theorem reads_new_name : ReadsNewName := Moves.reads
theorem won : Won := Witness.Late.won
end MoulinHelped.LateNames
