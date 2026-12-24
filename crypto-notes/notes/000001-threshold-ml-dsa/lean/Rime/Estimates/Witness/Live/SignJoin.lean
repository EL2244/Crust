import Rime.Estimates.Witness.Live.KeyRest
import Rime.Estimates.Witness.Live.KeyWin
import Rime.Estimates.Witness.Live.SignAll
noncomputable section
namespace Rime.Estimates.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Rime.Live (fine group0)
open Rime.Estimates.Masked (setting)
attribute [local irreducible] keyCheck gaussianSample accept fine Masked.ready Masked.rest
variable {ρ : Row} (h : Good ρ) (hc : Coins ρ) (hK : 0 < ρ.K) (ht : ρ.t ≤ 9) {C : Finset (Fin ρ.n)} {i₀ : Fin ρ.n}
theorem use_coins (K lab) : (rowF ρ fun _ => 0).use K (.coins lab) = 0 := by
  funext i b; simp [Prf.use, rowF, Rime.Live.toyF, Block.cut]
include h in
theorem serves (few : #C < ρ.t) (K) : Serves (rowW ρ C i₀ fun _ => 0) K :=
  ⟨⟨le_rfl, le_rfl, le_rfl⟩, few, fun lab => (by rw [use_nonce]; exact samp_zeroStr h.2.1), use_coins K⟩
include h in
theorem ready_row (i) (k : Fin ρ.n → Key) : Masked.ready (W := rowW ρ C i₀ fun _ => 0) i (fun _ => 0)
    (fun j => (rowF ρ fun _ => 0).use (k j) (.dither 0)) = true := by
  simp only [use_dither]; exact h.ready i
include h hc hK ht
theorem rowed : Rowed ρ := ⟨⟨_, draw_pieceStr h.1⟩, Rime.Live.check_zero _ _ _ _ h.2.2.1.2.2.2, hc, hK, ht, h.2.2.1.2.1⟩
end Rime.Estimates.Live.Sign
