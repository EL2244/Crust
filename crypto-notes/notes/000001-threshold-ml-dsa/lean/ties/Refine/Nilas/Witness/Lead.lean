import Refine.Nilas.Witness.Stock
import Refine.Nilas.Proof.Stock.Top
/-!
# The premises of the bound on the code hold together at each threshold, and its small terms are small

At each threshold from 2 to 128 there is a setting on its row, with FIPS 204 as the identity scheme, and calls that obey the laws of the game.
With 1,024 identity keys, `2^64` moves and `2^13` signatures in the output, the game's own calls stay under `2^80`, so the caps of
`SecureAtRows` leave the adversary all but a `2^-48` part of `2^128` calls.
-/
noncomputable section
namespace Refine.Nilas.Code
open Common

/-- The premises, and the terms that rest on no assumption: classically, and at `2^128` quantum calls in `2^64` layers with `2^40` Offers. -/
def Met : Prop :=
  (∀ T, 2 ≤ T → T ≤ 128 → ∀ (s : mldsa.params.Set) (G : Stream) (Λ : Layout), ∃ Y : Setting, Y.T = T ∧ Y.ids = s ∧ Y.Ok ∧
    Y.K.Standard G Λ (Mldsa.par s) ∧ Nilas.Bounded Y.I 36008 ∧ (∃ (S : Stock Y G Λ) (C : Calls Y), C.toOutside = S.toOutside) ∧
    Nilas.own Y.P (2 ^ 10) (2 ^ 64) (2 ^ 13) 36008 ≤ 2 ^ 80 ∧
    Nilas.calls Y.P (2 ^ 10) (2 ^ 128 - 2 ^ 80) (2 ^ 64) (2 ^ 13) 36008 ≤ 2 ^ 128) ∧
  (1 / 2 ^ 203 + 2 ^ 10 / 2 ^ 256 : ℝ) ≤ 1 / 2 ^ 202 ∧
  ((2 ^ 128) ^ 3 / 2 ^ 506 + 2 ^ 40 * (2 ^ 64 + 1) * 2 ^ 128 / 2 ^ 359 + 2 ^ 10 / 2 ^ 256 : ℝ) ≤ 1.04 / 2 ^ 122

set_option exponentiation.threshold 600 in
theorem met : Met := by
  refine ⟨fun T h2 h128 s G Λ => ?_, by norm_num, by norm_num⟩
  obtain ⟨row, e⟩ : ∃ row, ShortLived.rows.find? (T ≤ ·.tMax) = some row := by
    refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, List.getLast_mem (l := ShortLived.rows) (by simp [ShortLived.rows]), ?_⟩)
    simpa [ShortLived.rows] using h128
  obtain ⟨K, hK, hB, ⟨S⟩⟩ := stockLive.2 Λ T row s G
  obtain ⟨C, hC, -⟩ := stockCalls _ G Λ S hK
  refine ⟨⟨T, row, K, s⟩, rfl, rfl, e, hK, hB, ⟨S, C, hC⟩, ?_, ?_⟩
  · show (2 ^ 64 + 2 ^ 10 + 2) * (20 + 6 * T + 36008) + (2 ^ 13 + T) * (12 + 36008) ≤ 2 ^ 80
    omega
  · show 2 ^ 128 - 2 ^ 80 + (2 ^ 64 + 2 ^ 10 + 2) * (20 + 6 * T + 36008) + (2 ^ 13 + T) * (12 + 36008) ≤ 2 ^ 128
    omega
end Refine.Nilas.Code
