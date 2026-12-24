import Common.Regularity.Statement
/-! # The envelopes of the dealer's view

The dealer knows two of the three pieces. So, for each value of the hidden dither, each coefficient of the nonce is known up
to a window of about `q/8` consecutive values, and each coefficient of the commitment, given its high bits, up to a window of
about `q/16`. What the dealer sees cuts each window into a few intervals. On the nonce, the values whose coarse arc is
inside form one interval, which holds all but at most 66,001 values of the window, and four thresholds cut the window in
all. On the commitment ten thresholds cut the window. These two functions bound the character sums of the pieces, against
the size of the window, at a frequency of size `n`. -/
noncomputable section
namespace Nunatak.Band.Dealer
open Common

/-- The envelope for a coefficient of the nonce. -/
def phiDY (n : ℕ) : ℝ :=
  if n = 0 then 1 else if n = 1 then 0.9792 else if n = 2 then 0.92 else if n ≤ 161 then 2.547 / n + 0.0631
  else if n ≤ 16384 then 12.74 / n else 20.01 / n
/-- The envelope for a coefficient of the commitment. -/
def phiDW (n : ℕ) : ℝ := if n ≤ 56 then 1 else if n ≤ 16384 then 56.04 / n else 88.01 / n
def psiDY (x : Fq) : ℝ := phiDY x.valMinAbs.natAbs
def psiDW (x : Fq) : ℝ := phiDW x.valMinAbs.natAbs

end Nunatak.Band.Dealer
