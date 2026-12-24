import Graupel.Resets.Keys.Proof.Staged
import Graupel.Resets.Proof.HopSeals
/-! # Graupel under copies, after influenced keys: openers are drawn late -/
noncomputable section
namespace Graupel.Resets.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Judge
open Graupel.Falls.Wide (sealRate seal_terms)
open Graupel.Resets.Wide (seals setting sealing_follows)
variable {E : Evaluator} (S : Source) (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool) {B : Asker S E} {q m : ℕ}

theorem seal_costs (h : ∀ i, Law.Calls (isOra S) (B i) q) (h' : Sends (isOra S) B m) (a t : ℕ) :
    Whole.Costs (sealRate a t) ((committed S F n N C rel).run B ()) (11 * a + (a * q + (128 * t + 38 * a) * m)) :=
  vault_costs S F n N C rel _ _ (sealing_follows a t (setting F n N C .some) .some).up (sealing_follows a t) (fun _ => le_rfl)
    (priced_le h h' le_rfl (by dsimp only; omega))
set_option exponentiation.threshold 600 in
theorem seals_le : Seals := fun S _ F n N C rel B _ _ _ q m h h' => by
  have r : Commit.eSeed (seals caps engine) = 2 ^ 64 / 2 ^ 384 := by simp [Commit.eSeed, caps]; norm_num
  have r' : Commit.eSeal (seals caps engine) = 2 ^ 64 / 2 ^ 512 := by simp [Commit.eSeal, caps]; norm_num
  have c : (Fintype.card (Commit.Handle (seals caps engine)) : ℝ) = 2 ^ 67 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_fin]; norm_num [caps]
  obtain ⟨a, b, e, l⟩ := seal_terms q m
  have ora : Law.Calls Commit.Call.isOra ((committed S F n N C rel).run B ()) (q + 38 * m + 11) :=
    Law.calls_mono ((seal_costs S F n N C rel h h' 1 0).calls fun x => by cases x <;> simp [sealRate, Commit.Call.isOra]) (by omega)
  have tests : Law.Calls Commit.Call.tests ((committed S F n N C rel).run B ()) (128 * m) :=
    Law.calls_mono ((seal_costs S F n N C rel h h' 0 1).calls fun x => by cases x <;> simp [sealRate, Commit.Call.tests]) (by omega)
  have gains := (Pass.meets _ _ _ _ _).1 ((committed S F n N C rel).run B) _ fun _ => ora
  have near := Commit.bound _ _ _ _ _ _ tests gains ((Commit.parted _ _ _ _ _).1 _ _ gains) (r ▸ a) le_rfl b
  rw [r, r', Commit.twoSeeds, Commit.twoSeals, c, add_zero] at near
  exact (near_zero near (add_nonneg (chance_nonneg ..) e)).trans (add_le_add le_rfl l)
end Graupel.Resets.After
