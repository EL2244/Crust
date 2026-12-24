import Nunatak.Band.Proof.Dealer.Gap
import Nunatak.Band.Proof.Dealer.Cells
import Nunatak.Band.Proof.Dealer.Mean
/-! # The dealer's view

For every hash, short key, named values with `J = C` and message, the real and the simulated view of the dealer lie
within half the Fourier bound with the envelopes `psiDY` and `psiDW`. Its mean over a uniform matrix is at most
`2^-305`, so the mean of the dealer's gap is at most `2^-306`, within the claim's `2^-300`. -/
noncomputable section
set_option maxRecDepth 100000
namespace Nunatak.Band
open Classical Finset Function Common Common.Regularity Nunatak.Band.Dealer
open scoped BigOperators

namespace Dealer
variable {H : Bytes → Out} {mu : Bytes} {A : Mat} {s : Pair} {n : Named}

/-- **The envelope of a window of the commitment.** -/
theorem envelope_commitD (hs : size s.2 ≤ 4) (u : Dither) (a : Vec 6 (ZMod 16)) (k : Fin (6 * 256)) :
    Envelope psiDW (@Finset.filter Fq (fun w => cellW A n u k w = a k) (fun _ => Classical.propDecidable _) univ)
      (gr H mu A s n u a k) := by
  obtain ⟨wst, t0, cnt, hc1, hc2, hfil, ht0, ht1, hsum⟩ := cell_window A n u k (a k)
  rw [hfil]
  obtain ⟨m, hm, hm1⟩ := small_key (H (Gyre.Online.ctOf H mu a)) hs k
  have hm' : scale (chal H mu a) (modq s.2) k = (m : Fq) := hm
  obtain ⟨m0, m1⟩ := abs_le.1 hm1
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  exact envelope_r (a k) (scale (chal H mu a) (low (image A s)) k) (ditherInt u k) ((sentA H mu A n a).2 k)
    ((sentB H mu A n a).2 k) (psi'At H mu A s n u a k) wst (t0 - 16 * m) hc1 hc2 (by omega) (by omega)
    fun j hj => by
      simp only [psi'At, hm']
      rw [hsum j hj]
      push_cast
      ring

/-- **The dealer's gap is at most half the Fourier bound.** -/
theorem dealerGap_le (A : Mat) : dealerGap A ≤ bound psiDY psiDW A / 2 := by
  unfold dealerGap
  refine Real.iSup_le (fun p => ?_) (div_nonneg (bound_nonneg A) zero_le_two)
  exact gap_le p.2.2.1.2 p.2.1.2.1 p.2.1.2.2 fun u a k => envelope_commitD p.2.1.2.2 u a k

end Dealer

set_option exponentiation.threshold 400 in
/-- **The dealer's view**: over a uniform matrix the mean distance is at most `2^-300`. -/
theorem smallDealer : SmallDealer := by
  unfold SmallDealer
  calc 𝔼 A, dealerGap A ≤ 𝔼 A, bound psiDY psiDW A / 2 := expect_le_expect fun A _ => Dealer.dealerGap_le A
    _ = (𝔼 A, bound psiDY psiDW A) / 2 := by rw [expect_div]
    _ ≤ (1 / 2 ^ 305) / 2 := by gcongr; exact meanDealer
    _ ≤ 1 / 2 ^ 300 := by norm_num

end Nunatak.Band
