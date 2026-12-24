import Nunatak.Engine.Keygen.Proof.Games
/-! # `Simulates` and `Realizes` from the steps -/
noncomputable section
namespace Nunatak.Engine.Keygen
open Classical Finset Function Common Nunatak.Protocol

theorem simulates_of (hs : SoundClaim) (hc : CouplingClaim) : Simulates := by
  intro G κ Yb _ _ F expandA c A n d q hE hn hd hq
  have h2 := hs G κ Yb F expandA c A n d q hE hn hd hq
  have h3 := hc G κ Yb F expandA c A n d q hE hn hd hq
  have hsl : slack G n d q = calls n d q * 31 / ((Fintype.card G.E - 2 ^ 16 : ℕ) : ℝ) + 4 * calls n d q ^ 2 / 2 ^ 512 +
      (2 ^ 8 * n * calls n d q / 2 ^ 256 + 4 * calls n d q ^ 2 / 2 ^ 512) := by
    simp only [slack, calls]; ring
  rw [hsl]
  linarith

theorem realizes_of (hy : HybridsClaim) (hm : Simulates) : Realizes := by
  intro G κ Yb _ _ F expandA c A n d q hE hn hd hq
  have h1 := hy G κ Yb F expandA c A n hn
  have h2 := hm G κ Yb F expandA c A n d q hE hn hd hq
  have tri := abs_sub_le (realPr F c expandA A) (simPr F c expandA A) (idealPr F c expandA A)
  linarith

end Nunatak.Engine.Keygen
