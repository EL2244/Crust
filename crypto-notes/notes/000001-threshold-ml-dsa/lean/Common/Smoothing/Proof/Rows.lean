import Common.Smoothing.Proof.Defs
/-! # The certificate for the mean of the error term -/
namespace Common.Smoothing
open Real Finset Matrix

/-- One row of the certificate, for `d = 256 - #J`. The tag names the bound: 0 counts, 1 uses the shortest vector, 2
builds on row `d - 1`. The claimed bound is `1 + m 2^ep/2^1300`. For tag 1, `r2 ≤ λ₁²`, the scale is `tn/2^16` and
`n` is an integer below the exponent. -/
structure Row where
  tag : ℕ
  m : ℕ
  ep : ℕ
  r2 : ℕ
  tn : ℕ
  n : ℕ

instance : Inhabited Row := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

def Row.val (r : Row) : ℚ := 1 + (r.m : ℚ) * 2 ^ r.ep / 2 ^ 1300
def Wq : ℚ := 1 + 1 / 2 ^ 900
def bnd (L : List Row) (d : ℕ) : ℚ := (L.getD d default).val
def expLB (n : ℕ) (f : ℚ) : ℚ :=
  (27182818283 / 10000000000) ^ n * (1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24)
def Row.T (r : Row) : ℚ := (r.tn : ℚ) / 65536
def Row.f (r : Row) (U : ℚ) : ℚ := (r.r2 : ℚ) * (1 - 1 / r.T) / (2 * U) - r.n
def Row.K (r : Row) (U : ℚ) : ℚ := r.T ^ 128 / expLB r.n (r.f U)

def rowOK (U P : ℚ) (L : List Row) (d : ℕ) : Bool :=
  let r := L.getD d default
  if r.tag = 0 then decide (P ^ d * Wq ≤ r.val)
  else if r.tag = 1 then
    decide (r.r2 ^ 256 ≤ q ^ (2 * (256 - d))) && decide (1 ≤ r.T) && decide (0 ≤ r.f U) &&
      decide (r.K U < 1) && decide (1 ≤ r.val * (1 - r.K U))
  else decide (0 < d) && decide ((q : ℚ) * bnd L (d - 1) ≤ r.val)

def blockOK (U P0 : ℚ) (L : List Row) : Bool :=
  decide (10 ≤ U) && decide (U ≤ 2000000) && decide (0 ≤ P0) &&
    decide (2 * (3141593 / 1000000) * U ≤ P0 ^ 2) &&
    (List.range 257).all (rowOK U (P0 * (1 + 1 / 1000000000)) L)

def term (L1 L2 : List Row) (d : ℕ) : ℚ := (bnd L2 d ^ 6 - 1) * (bnd L1 d / (q : ℚ) ^ d) ^ 5
def total (L1 L2 : List Row) : ℚ :=
  (Wq ^ 11 - 1) + ((List.range 257).map fun j =>
    ((Nat.descFactorial 256 j / j.factorial : ℕ) : ℚ) * term L1 L2 (256 - j)).sum

end Common.Smoothing
