import Sylvanite.Spec.Math.Privacy.Ideal
import Sylvanite.Spec.Math.Protocol.Honest
/-! # The constants of a suite and the finite checks on them that privacy of one attempt and the norm test use -/

namespace Sylvanite.Privacy

open scoped ENNReal BigOperators
open Params

/-- The constants of a suite that the privacy of one attempt uses. Widths are given by W, with s² about
2143.09 W; for β, W is Wβ / 4^κ. -/
structure Consts where
  /-- ‖t‖², and a bound τn / τd on |t(ω)|². -/
  (t2 τn τd : ℕ)
  /-- The key condition: `K1s F0 F1 F2 √a1 σv`. -/
  (F0 F1 F2 a1 σv : ℕ)
  (Wβ κ Wr Ww Wy Wy' J J' : ℕ)
  /-- Intermediate bounds. -/
  (σk v u Φ1 s2 FM u1 u2 k1 k2 : ℕ)
  /-- Smoothing and tail exponents, and the total error in units of 2^(-108). -/
  (kε b1 b2 err : ℕ)
  /-- For the norm test: bounds on s / √2 and on |t(ω)|. -/
  (bβ br bw τr : ℚ)

namespace Consts
variable (c : Consts)

def τ : ℚ := c.τn / c.τd
/-- η², chosen so that exp(-π η²) ≤ 2^(-kε). -/
def η2 : ℚ := c.kε * (6931471808 / 31415920000)
def s02 : ℚ := 214308 / 100

/-- The numeric conditions, for ring degree N, slot degree d, m columns, G ciphertexts, e extra
key blocks, weight L and tag bound Fh2. -/
def ok (N d m G e L Fh2 : ℕ) : Bool :=
  decide (d % 2 = 0) && decide (4 ≤ c.kε) &&
  decide (0 < c.Wβ ∧ 0 < c.Wr ∧ 0 < c.Ww ∧ 0 < c.Wy ∧ 0 < c.Wy' ∧ 0 < c.u1 ∧ 0 < c.u2) &&
  decide (c.τ * (d / 2) * c.F2 ≤ c.σk ^ 2) &&
  decide (c.σv ≤ c.v ∨ c.τ ^ 2 * c.F1 ≤ c.v ^ 2) && decide (m * c.τ * c.F2 ≤ c.u ^ 2) &&
  decide (c.a1 ≤ c.Φ1 ∨ c.τ * c.F0 ≤ c.Φ1) &&
  decide (c.a1 + (1 + L ^ 2) * c.τ + e * (1 + d / 2 * Fh2) ≤ c.s2) &&
  decide (G * N * (c.Φ1 + (e + 1) * m * (1 + L ^ 2) * c.t2 + e * m * (1 + Fh2)) ≤ c.FM) &&
  tailCheck c.J c.k1 c.FM c.s2 (c.u1 ^ 2) c.b1 &&
  tailCheck c.J' c.k2 (G * N * (c.v + c.u) ^ 2) ((c.σv + c.σk) ^ 2) (c.u2 ^ 2) c.b2 &&
  decide (4 ^ c.κ / (s02 * c.Wβ) + (c.a1 / (s02 * c.Wr) + (c.σv + c.σk) ^ 2 / (s02 * c.Ww)) +
    c.u1 ^ 2 / (s02 * c.Wy) + c.u2 ^ 2 / (s02 * c.Wy') ≤ 1 / c.η2) &&
  decide (4 * (G * ((e + 1) * m * N)) * (2 * (1 / 2) ^ c.kε * (1 + 1 / 1024)) +
    (1 / 2 ^ c.b1 + 1 / 2 ^ c.b2) ≤ (c.err / 2 ^ 108 : ℚ))

/-- The numeric conditions of the norm test, for rounding errors eu, ev and bounds B, W. -/
def shortOk (N d n m G e L Fh2 eu ev B W : ℕ) : Bool :=
  decide (208 ≤ G * (m * N) ∧ 208 ≤ G * (n * N)) &&
  decide (4 * 4 ^ c.κ ≤ 2143 * c.Wβ) && decide (0 ≤ c.bβ ∧ 0 ≤ c.br ∧ 0 ≤ c.bw ∧ 0 ≤ c.τr) &&
  decide (214310 / 100 * c.Wβ ≤ 4 ^ c.κ * (2 * c.bβ ^ 2)) &&
  decide (214310 / 100 * c.Wr ≤ 2 * c.br ^ 2) && decide (214310 / 100 * c.Ww ≤ 2 * c.bw ^ 2) &&
  decide (c.τ ≤ c.τr ^ 2) &&
  decide (G * n * N * (c.br ^ 2 + (c.br + eu) ^ 2) + ((1 + L ^ 2) * c.τr ^ 2 +
    e * (1 + d / 2 * Fh2)) * (G * ((e + 1) * m) * N * (c.bβ + 1 / 2) ^ 2) ≤ B ^ 2) &&
  decide (G * m * N * (c.bw + c.τr * ev) ^ 2 ≤ W ^ 2)

/-- The constants fit the parameters P. -/
structure Fits (P : Params) : Prop where
  ok : c.ok P.N P.d P.m P.G P.e P.L P.Fh2 = true
  shortOk : c.shortOk P.N P.d P.n P.m P.G P.e P.L P.Fh2 (P.compErr P.du) (P.compErr P.dv)
    P.B P.W = true
  t2 : Neg.nsq P.t = c.t2
  τ : ∀ ω hω, ‖Neg.emb ω hω P.tz‖ ^ 2 ≤ (c.τn : ℝ) / c.τd

/-- The key condition of the suite. -/
def Good {P : Params} (w : P.PkWit) : Prop := K1s c.F0 c.F1 c.F2 √c.a1 c.σv w

end Consts

end Sylvanite.Privacy
