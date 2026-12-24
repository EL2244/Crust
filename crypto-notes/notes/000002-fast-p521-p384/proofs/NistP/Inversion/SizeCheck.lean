import NistP.Inversion.Hull
import NistP.Inversion.SizeDefs

/-!
# A checker for tables of sizes

The sets of a certificate are wide in `f` only where the counter is positive and wide in `g` only where it is
negative.  So the short number shrinks at the certificate's rate from the first step on.
`SizeSound.lean` proves the checker sound.
-/
namespace NistP.Inversion
namespace Cert
variable (C : Cert)

/-- In the phase `p`, `d |z| < u` on every set with `0 ≤ y` and `d |x| < u` on every set with `y < 0`. -/
def narrow (p : Phase) (u d : Nat) : Bool :=
  decide (p.gp * d < u * C.T) && decide (p.fm * d < u * C.T) &&
  (List.range (2 * C.D + 1)).all fun i =>
    (p.polys.getD i []).implies (if C.D ≤ i then ⟨0, d, u - 1⟩ else ⟨d, 0, u - 1⟩)

/-- The point `(0, d / e)` lies in `K(0, 0)`. -/
def checkColumn (d e : Nat) : Bool :=
  decide (0 < d) && decide (0 < e) && (C.polyAt (C.phase 0) 0).all fun s => decide (s.b.natAbs * d ≤ s.c * e)

/-- Row `i` of a table. -/
def sizesRow (S : Sizes) (d e i : Nat) : Bool :=
  let n := S.N * (i + 1)
  (decide (S.bits ≤ S.long.getD i 0) ||
    (C.final n (2 ^ S.bits) (2 ^ S.long.getD i 0) 1 && C.final n (2 ^ S.bits) 1 (2 ^ S.long.getD i 0))) &&
  C.narrow (C.phase n) (2 ^ S.short.getD i 0 * C.A ^ n) (C.B ^ n * 2 ^ S.bits) &&
  C.narrow (C.phase n) (2 ^ S.co.getD i 0 * C.A ^ n * d) (C.B ^ n * 2 ^ n * e)

/-- All rows, and the end. -/
def sizes (S : Sizes) (d e : Nat) : Bool :=
  decide (0 < S.bits) && decide (0 < C.A) && C.checkColumn d e && (List.range S.passes).all (C.sizesRow S d e) &&
  C.final (S.N * S.passes) (2 ^ S.bits) 3 1

/-- The finite check behind a bound on the short number for all sizes: `L^Y ≥ 2^X`, `(u / d)^X ≤ L^W`, and every
phase is narrower than `u / d`. -/
def narrowLinear (X Y W u d : Nat) : Bool :=
  decide (C.B ≤ C.A) && decide (0 < X) && decide (2 ^ X * C.B ^ Y ≤ C.A ^ Y) &&
  decide (u ^ X * C.B ^ W ≤ d ^ X * C.A ^ W) &&
  (List.range C.phases.length).all fun k => C.narrow (C.phase k) u d

end Cert
end NistP.Inversion
