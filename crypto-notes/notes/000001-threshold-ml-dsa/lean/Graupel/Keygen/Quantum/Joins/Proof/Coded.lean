import Graupel.Keygen.Quantum.Joins.Statement.Claim
import Graupel.Keygen.Quantum.Proof.Claim.Coded
/-! # The private oracles of the reduction have finite answers -/
set_option maxRecDepth 8000
namespace Graupel.Keygen.Quantum.Joins
open KeySeed (small_nothing)
open Claim (small_raw small_secret small_cell small_stream)
theorem coded : Coded := fun T N C R J loads O α RO F ρ Q L n K₀ κ σ _ _ _ party G _ g => by
  have z := small_nothing
  have a : KeySeed.Small (Layers.left (J := J) loads F ρ Q party G).V := ((((z.two z).two z).two z).two z).two z
  have b : KeySeed.Small (Layers.compiled (J := J) loads F ρ Q L party G).V := ((a.two z).two (.const _)).two (small_raw _)
  exact ((((b.two z).two z).two (small_secret _)).two small_cell).two small_stream
end Graupel.Keygen.Quantum.Joins
