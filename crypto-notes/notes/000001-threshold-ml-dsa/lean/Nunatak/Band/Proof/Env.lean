import Common.Regularity.Proof.Windows
/-! # The envelopes and constants of the bounds on the views (definitions)

The bounds on a signer's view are Fourier sums over the frequencies of the commitment, cut by the number of slots in which
a frequency lives. Few slots take sums of moduli with the envelopes `modZ` and `modR`, many slots take sums of squares with
the envelopes `sqZ` and `sqR` and the constant `capC` of the weights on types. The stopped views, whose band passes the cap,
take the envelopes `modZs`, `modRs`, `sqZs` and `sqRs`, the constant `capS`, and the tail `tailS`.

Each coefficient of the nonce is known up to a window of `W` values, where `W = 2^15` in a full cell and `31,744` or `31,745`
in the last cell, which is shorter. On the band it is known up to 8 values, or exactly. Each coefficient of the commitment
is known up to `2^13` values (`7,680` or `7,681` in the last cell), and on the band up to 4 values, or exactly. -/
noncomputable section
namespace Nunatak.Band.Env
open Common Common.Regularity Common.Regularity.Windows

/-- A coefficient of `ψ` joins the band with chance at most `(2^19 + 16β + 2κ + 1)/q`, for `κ = 64`. -/
def chiZ : ℝ := 527553 / q
/-- A coefficient of `ψ'` joins the band with chance at most `(2^19 + 32β + 2κ' + 65)/q`, for `κ' = 128`. -/
def chiR : ℝ := 530881 / q
/-- The last cell of width `2^18` has `253,953` points, and that of width `2^17` has `122,881`. -/
def lastZ : ℝ := 253953 / q
def lastR : ℝ := 122881 / q
/-- A fine cell of 64 points crosses the end of the window with chance at most `63/q`. -/
def crossFine : ℝ := 63 / q
/-- The coarse cell of the hidden part crosses the end of the window with chance at most `(2^18 - 1)/q`, or `(2^17 - 1)/q`. -/
def crossZ : ℝ := 262143 / q
def crossR : ℝ := 131071 / q

/-- The larger modulus of the two window lengths in the last cell. -/
def dirLZ (x : Fq) : ℝ := max (dir 31744 x) (dir 31745 x)
def dirLR (x : Fq) : ℝ := max (dir 7680 x) (dir 7681 x)
/-- The mean modulus over the window lengths. -/
def lenZ (x : Fq) : ℝ := (1 - lastZ) * dir 32768 x + lastZ * dirLZ x
def lenR (x : Fq) : ℝ := (1 - lastR) * dir 8192 x + lastR * dirLR x
/-- The mean squared modulus over the window lengths. -/
def lenZ2 (x : Fq) : ℝ := (1 - lastZ) * dir 32768 x ^ 2 + lastZ * dirLZ x ^ 2
def lenR2 (x : Fq) : ℝ := (1 - lastR) * dir 8192 x ^ 2 + lastR * dirLR x ^ 2
/-- A bound on the modulus of the mean character of `W` points in two intervals: `min(1, 2/(W sin(π|x|/q)))`. -/
def twoWin (W : ℕ) (x : Fq) : ℝ :=
  if x = 0 then 1 else min 1 (2 / (W * Real.sin (Real.pi * x.valMinAbs.natAbs / q)))

/-! ## Opened views -/

/-- The envelopes for frequencies in few slots. -/
def modZ (x : Fq) : ℝ := (1 - chiZ) * lenZ x + chiZ
def modR (x : Fq) : ℝ := (1 - chiR) * lenR x + chiR
/-- Weights on the three types of a coefficient (outside the band, in the band, opened whole), on each side, and the
tilt `τ` of the cap. -/
structure Weights where
  (th th3 th' th3' tau : ℝ)
/-- The envelopes for frequencies in many slots: the weighted mean squared modulus over lengths and types. -/
def sqZ (w : Weights) (x : Fq) : ℝ :=
  (1 - w.th) * lenZ2 x + w.th * (1 - w.th3) * (dir 8 x ^ 2 + 1 / q) + w.th * w.th3
def sqR (w : Weights) (x : Fq) : ℝ :=
  (1 - w.th') * lenR2 x + w.th' * (1 - w.th3') * (dir 4 x ^ 2 + 1 / q) + w.th' * w.th3'
/-- One coefficient's share of the mean of one over the weight of the pattern, tilted by `τ^|π|`. -/
def perZ (w : Weights) : ℝ :=
  (1 - chiZ) / (1 - w.th) + w.tau * (chiZ - crossFine) / (w.th * (1 - w.th3)) + w.tau * crossFine / (w.th * w.th3)
def perR (w : Weights) : ℝ :=
  (1 - chiR) / (1 - w.th') + w.tau * (chiR - crossFine) / (w.th' * (1 - w.th3')) + w.tau * crossFine / (w.th' * w.th3')
/-- The constant of the bound by squares for a band of at most 190 members. -/
def capC (w : Weights) : ℝ := w.tau⁻¹ ^ 190 * perZ w ^ 1280 * perR w ^ 1536
/-- What the weights must satisfy. -/
def Weights.Ok (w : Weights) : Prop :=
  0 < w.th ∧ w.th < 1 ∧ 0 < w.th3 ∧ w.th3 ≤ 1 / 2 ∧ 0 < w.th' ∧ w.th' < 1 ∧ 0 < w.th3' ∧ w.th3' ≤ 1 / 2 ∧
    0 < w.tau ∧ w.tau ≤ 1 ∧ w.th * (1 - w.th3) ≤ w.tau * (1 - w.th) ∧ w.th' * (1 - w.th3') ≤ w.tau * (1 - w.th')

/-! ## Stopped views

The band passes the cap. The view is refined so that it reads no challenge: the coarse cell of the hidden part of `ψ` is
one interval of the nonce, or two where it crosses the end of the window. On the commitment, a coarse cell that crosses
the end of the window is opened whole, and at most 160 are. -/

def modZs (x : Fq) : ℝ := min 1 (lenZ x + crossZ * twoWin 31744 x)
def modRs (x : Fq) : ℝ := (1 - crossR) * lenR x + crossR
def sqZs (x : Fq) : ℝ := min 1 (lenZ2 x + crossZ * twoWin 31744 x ^ 2)
def sqRs (th : ℝ) (x : Fq) : ℝ := (1 - th) * lenR2 x + th
/-- The constant of the bound by squares for at most 160 coefficients of the commitment opened whole. -/
def capS (th tau : ℝ) : ℝ := tau⁻¹ ^ 160 * ((1 - crossR) / (1 - th) + tau * crossR / th) ^ 1536
/-- The chance that more than 160 coefficients of the commitment are opened whole, by the bound of Chernoff. -/
def tailS (la : ℝ) : ℝ := la⁻¹ ^ 161 * (1 + (la - 1) * crossR) ^ 1536

end Nunatak.Band.Env
