import Rime.Estimates.Proof.Box.Ideal
noncomputable section
namespace Rime.Estimates.Rest.Core
open Classical Finset Function Shared.Games Common
open Rime.Constants (Table)
structure Start where (rho : Key) (A : Mat) (g : Table) (y : List Pair) (s : Pair)
def startLaw (ρ : Row) (exact : Bool) : PMF Start := do
  let (rho, A, g) ← unif (Key × Mat × Table)
  let x ← if exact then Piece.hinted ρ.dist ρ.family else sampled ρ.dist ρ.family
  pure ⟨rho, A, g, x.1, x.2⟩
def Cover.puts {K : ℕ} (s : Cover) (y : Fin K → Fin 8 → Bytes) (o : Fin K → Fin 8 → Out) : Cover :=
  (List.finRange K).foldl (fun s k => s.put (y k) (some <| o k ·) fun _ => True) s
def cellsAt (A : Mat) (t hidden : ℕ) (off : Wrap t) (w : Vec 6 Fq) : Cells := cells A hidden (dec t (off + (encodeHigh w).wrap))
def pickOn (g : Table) (hidden : ℕ) (key : Vec 6 Fq) (mu : Dig) (C : Cells) (o : Fin 8 → Out) : Option Pick :=
  let c (j : Fin 8) := sampleInBall (g (B.take 48 (o j))); (choose hidden key C c).map (pickAt mu C o c)
inductive Stage | early | exact | fresh deriving DecidableEq
end Rime.Estimates.Rest.Core
