import Rime.Mldsa87.Proof.Wanted.All
import Rime.Mldsa87.Witness.Premises
/-! # Rime at ML-DSA-87 with wanted attempts: the premises of the bound with numbers are met with a win -/
open Rime.Mldsa87.MaskedForm.Witness
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Wanted
open Classical Shared.Games Shared.GamesRime Common
/-- A world meets the caps of the bound in numbers and the premise on the identity signer, and an adversary that wants
every attempt has a weak win with a probability above 0. The claim asks for no honest step before the win. -/
def CappedMet : Prop := InToyWorlds fun ρ W Φ x => Identity.Premised W ∧ ∀ least, ∃ (A : Player Φ (Output ρ W)) (N : ℕ),
  (∃ B, A = raised B) ∧ (∀ i, Law.Calls Sum.isLeft (A i) 1) ∧ Sends Sum.isLeft A N ∧ 0 < chance x Φ (counts ρ) least true A
theorem cappedMet : CappedMet := fun ρ m C h few hh => by
  obtain ⟨W, a, b, c, d, f, u, w, p⟩ := Identity.met.1 ρ m C h few hh
  have key {Φ : Face (signer ρ W)} {x least} {B : Model.Player Φ (Output ρ W)} {N} (n : Sends Sum.isLeft B N)
      (one : ∀ i, Law.Calls Sum.isLeft (B i) 1) (pos : 0 < Model.chance x Φ (counts ρ) least true B) :
      ∃ (A : Player Φ (Output ρ W)) (N : ℕ), (∃ B, A = raised B) ∧ (∀ i, Law.Calls Sum.isLeft (A i) 1) ∧ Sends Sum.isLeft A N ∧
        0 < chance x Φ (counts ρ) least true A := by
    refine ⟨raised B, N, ⟨_, rfl⟩, fun i => calls_raised (c := id) (one i), fun i => calls_raised (c := not) (n i),
      pos.trans_eq ((raises ρ W Φ x _ _ _).symm.trans (congrArg _ (funext fun i => ?_)))⟩
    rw [raised, raised, Hop.via_map]
  refine ⟨W, a, b, c, d, f, u, w, fun x => ⟨(p.1 x).1, fun least => ?_⟩, fun w hw whole x => ⟨(p.1 x).1, fun least => ?_⟩⟩
  · obtain ⟨F, N, -, n, one, -, pos, -⟩ := (p.1 x).2 least true; exact key n one pos
  · obtain ⟨F, N, -, n, one, -, pos, -⟩ := (p.2 w hw whole x).2 least true; exact key n one pos
end Rime.Mldsa87.MaskedForm.Model.Wanted
