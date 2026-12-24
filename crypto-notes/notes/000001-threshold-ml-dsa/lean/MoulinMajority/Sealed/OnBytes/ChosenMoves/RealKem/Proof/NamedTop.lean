import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.NamedRing
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.NamedKeys
import MoulinMajority.Sealed.OnBytes.Proof.Top
/-! # Keys of honest pairs become names: hide, name, and hide back -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Secrets
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open MoulinMajority.Sealed.OnBytes.ChosenMoves.Halves (ask_same fill_same both_two avg_xor)

theorem keysNamed : KeysNamed := fun G K C v m e f z mono p hv hb => by
  obtain ⟨-, -, x₀, e₀⟩ := mono.hide _ _ (1 / 2 ^ 256) _ (le_refl (3 * e + f)) (by positivity) le_rfl
  have s₀ : (0 : ℝ) ≤ m * (2 * e) * G.n * spread K := mul_nonneg (by positivity) (spread_nonneg K)
  rw [ring_early z false p.sends, ring_early z true p.sends]
  have a := near_up (forth K p.evals p.halves false hv) le_rfl (show _ ≤ _ + (_ + _) from (add_le_add (late_named z p) le_rfl).trans_eq (add_assoc ..))
  refine near_up (near_next a (back K p.evals p.halves true hb) (add_nonneg s₀ e₀) x₀ (add_nonneg (chance_nonneg ..) e₀)) (by linarith) (by linarith)
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Secrets
