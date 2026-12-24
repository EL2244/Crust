import MoulinMajority.LateNames.More.Shapes
import MoulinMajority.LateNames.More.Checks
import MoulinMajority.LateNames.More.Moves
/-! # The further theorems for the game with late names -/
namespace MoulinMajority.LateNames
open Common Finset Real MoulinMajority.Forms
theorem first_nonneg (G κ A) (n M : ℕ) : 0 ≤ World.rom.nma65 true (forgerLate G κ A) + fixedPoint n M :=
  add_nonneg (nma_eq _ ▸ KeyOnly.nma_nonneg _) (by unfold fixedPoint; positivity)
theorem unforgeable_from_stock_signer : UnforgeableFromStockSigner := fun G A n M h L pre S l₁ l₂ => (unforgeable G A n M h).trans (add_le_add
  (loss_mono (first_nonneg G · A n M) fun _ => add_le_add (((LowBits.Main.keyOnly .rom true Stock.key L _).trans_le
    ((LowBits.Main.forStockKeys L l₁ l₂).1 pre S (2 ^ 38) _).1).trans (add_le_add le_rfl LowBits.Main.total)) le_rfl) le_rfl)
theorem unforgeable_from_lattices : UnforgeableFromLattices := fun G A n M h => (unforgeable G A n M h).trans (add_le_add
  (loss_mono (first_nonneg G · A n M) fun _ => add_le_add
    ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl) le_rfl)
theorem unforgeable_from_lattices_quantum : UnforgeableFromLatticesQuantum := fun G A n d h M ok s c a m =>
  (unforgeable_quantum G A n d h M ok s c a m).trans (add_le_add
    (loss_mono (fun _ => add_nonneg (nma_eq _ ▸ KeyOnly.nma_nonneg _) (sq_nonneg _)) fun _ => add_le_add
      ((Ladder.Main.keyOnlyForgery .rom true Stock.key 55 _).1 Ladder.Main.worlds.1.1) le_rfl) le_rfl)
theorem secret_from_key_only : SecretFromKeyOnly := fun G A n M pre h => by
  refine (secret.1 G A n M h true).2.trans (add_le_add ?_ le_rfl)
  unfold KeyOnly.boundLate loss
  refine add_le_add le_rfl (sum_le_sum fun κ _ => add_le_add (mul_le_mul_of_nonneg_left (rpow_le_rpow ?_ ?_ (by norm_num)) (by norm_num)) le_rfl)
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
end MoulinMajority.LateNames
