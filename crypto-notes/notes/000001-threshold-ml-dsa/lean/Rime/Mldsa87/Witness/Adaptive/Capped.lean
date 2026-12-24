import Rime.Mldsa87.Witness.Adaptive.Met
import Rime.Mldsa87.Witness.Premises
/-! # Rime at ML-DSA-87 under adaptive corruption: the premises of the bound with numbers are met with a win -/
open Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Model.Adaptive
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Adaptive
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound
/-- The premises are met with a win on both hashes, with the caps of the adaptive bound in numbers and the premise on the identity signer. The
adversary corrupts C at the start alone. The claim asks for no honest step before the win. -/
def CappedMet : Prop := ∀ ρ ∈ liveRows, ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), #C < ρ.t → h ∉ C →
  ∃ (W : World ρ.n) (k : Counts) (w : Encoding.Wire (setting ρ W)), W.C = C ∧ W.h = h ∧ Identity.Premised W ∧ k.Under W ∧ Wired w ∧
    ∀ least weak, (∃ (C' : ∀ cs, PieceSet (setting ρ (recast W cs))) (ld : Guess ρ → Fin ρ.n),
      ∀ cs ∈ pairs W ρ.t least weak, Fit (C' cs) (ld cs)) ∧
    ∀ x whole, ∃ (A : Adaptive.Player (both (code w) whole) (Output ρ W)) (N : ℕ), (∃ B, A = seize B) ∧
      (∀ i, Law.Calls Sum.isLeft (A i) 1) ∧ Sends Sum.isLeft A N ∧ 0 < Adaptive.chance (both (code w) whole) x ρ.t k least weak A
theorem cappedMet : CappedMet := fun ρ hρ C h few hh => by
  obtain ⟨W, hC, hW, -, -, ⟨C', ld, f⟩, u, ⟨w, hw⟩, one, faces⟩ := Identity.met.1 ρ hρ C h few hh
  refine ⟨W, _, w, hC, hW, (one ⟨false, true⟩).1, u, hw, fun least weak =>
    ⟨fitting ρ (live_cases ρ hρ).2.1 W f.sound f.small least weak, fun x whole => ?_⟩⟩
  obtain ⟨F, N, -, n, c, -, pos, -⟩ := (faces w hw whole x).2 least weak
  exact ⟨seize F.shadow, _, ⟨_, rfl⟩, Meeting.seize_calls c, Meeting.seize_sends n,
    pos.trans_le (stronger ρ W _ x ρ.t _ least weak _ ((steadies ρ W).2 w hw whole) (hC ▸ few))⟩
end Rime.Mldsa87.MaskedForm.Witness.Adaptive
