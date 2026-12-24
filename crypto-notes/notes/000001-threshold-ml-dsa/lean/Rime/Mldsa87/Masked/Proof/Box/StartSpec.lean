import Rime.Mldsa87.Masked.Proof.Box.IdealSpec
/-! # The masked form at ML-DSA-87: values drawn at the start, and the pick of an attempt

The games between the box of attempts and the ideal box draw at their start the hidden piece and the whole table of
the hash at inputs of 64 bytes. The hidden piece is drawn once, with no test of whether it is kept, and the factor 1 /
passRate pays for that. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.MaskedForm.Constants (Table)
/-- The rate p_pass: 1 if no piece is drawn again, and otherwise the probability that one draw gives a piece that passes
the key check. -/
def passRate (G : Setting) : ℝ :=
  if G.t < G.n ∨ ∀ x, G.redraw x then 1 else (Constants.chance (tryLaw G) fun x => ∃ E ∈ x, G.redraw (scaled E)).toReal
/-- The law of the number of the draw, among 64, at which a piece is kept, given that one is kept. It is an exact
conditional law. -/
def count (G : Setting) : PMF (Fin 64) := (given (pieceLaw G (List.finRange 64)) (·.isSome)).map fun x => (x.map (·.1)).getD 0
/-- The values drawn at the start: ρ, A, the table g of the hash at inputs of 64 bytes, the number r of the kept draw, and
the hidden piece s. -/
structure Start where (rho : Key) (A : Mat) (g : Table) (r : Fin 64) (s : Pair)
/-- ρ, A and g are uniform and r follows count. The piece follows the exact law if exact holds, and otherwise the law of
one draw that does not fail. -/
def startLaw (G : Setting) (exact : Bool) : PMF Start := do
  let (rho, A, g) ← unif (Key × Mat × Table); let r ← count G
  pure ⟨rho, A, g, r, ← if exact then G.dist.exact else G.dist.given⟩
/-- It writes the eight values of each of K attempts at their challenge inputs, in order. -/
def Cover.puts {K : ℕ} (s : Cover) (y : Fin K → Fin 8 → Bytes) (o : Fin K → Fin 8 → Out) : Cover :=
  (List.finRange K).foldl (fun s k => s.put (y k) (some <| o k ·) fun _ => True) s
/-- The offset and the eight strings w₁ of Steer, on the opened sum of off plus the cells of the image w. -/
def cellsAt (A : Mat) (t hidden : ℕ) (off : Wrap 1) (w : Vec 8 Fq) : Cells := cells A hidden (openSum t (off + (cellOf w).wrap))
/-- The pick of Steer, given the eight values o at the challenge inputs, with challenges read from the table g. -/
def pickOn (g : Table) (hidden : ℕ) (key : Vec 8 Fq) (mu : Dig) (C : Cells) (o : Fin 8 → Out) : Option Pick :=
  let c (j : Fin 8) := sampleInBall (g (B.take 64 (o j))); (choose hidden key C c).map (pickAt mu C o c)
/-- early has the samplers' laws for nonces and the hidden piece. exact has the exact laws. fresh also draws new values at
the challenge inputs of an attempt and writes them over the hash. -/
inductive Stage | early | exact | fresh deriving DecidableEq
end Rime.Mldsa87.MaskedForm.Core
