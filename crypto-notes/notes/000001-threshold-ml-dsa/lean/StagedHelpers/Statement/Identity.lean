import Nunatak.Statement.Widened
/-! # Staged openings on three helpers: the stored value

These are Lemmas 1 and 2 of proofs/stored-value.md, in the notation of Nunatak's attempt (`Nunatak/Statement/Attempt`). Each of the three pieces of an attempt
has a piece of the *stored value* `V`, which holds the masks and both low digits. -/
noncomputable section
namespace StagedHelpers
open Classical Finset Function Common Nunatak
open Nunatak.Protocol (xi xi')

/-- A challenge. -/
abbrev Chal := Fin 256 → ℤ
/-- High bits, or a mask on them. -/
abbrev High := Vec 6 (ZMod 16)
/-- `V_K = 16 m' + u' - 2 A (8 m + u)`, where `u` is the low digit of the nonce. -/
def stored (A : Mat) (x : NoncePiece) (p : AttemptPiece) : Vec 6 Fq :=
  modq (fun k => 16 * mask'Of p k + (dither'Of p k).val) - 2 • A.app (modq fun i => 8 * maskOf p i + (dither x i).val)
/-- The public term `p(g) = A (2g + 1) + 8G`. -/
def offset (A : Mat) (g : Vec 5 (ZMod 8)) : Vec 6 Fq := A.app (modq fun i => 2 * (g i).val + 1) + fun _ => ((8 * G : ℕ) : Fq)
/-- `ξ' = ∑ X'_K` modulo `q`. -/
def lowSum (x' : Piece → Vec 6 (ZMod (16 * q))) : Vec 6 Fq := fun k => ∑ K, ((x' K k).val : Fq)
/-- `ξ' - 2 A ξ - p(g)`. By `Identity` it is the stored value `V`. -/
def storedSum (A : Mat) (X : Piece → NoncePiece) (x' : Piece → Vec 6 (ZMod (16 * q))) : Vec 6 Fq :=
  lowSum x' - 2 • A.app (∑ K, xi (X K)) - offset A (gOf X)

/-- **Lemma 1.** Each `ξ'_K` is `2 A ξ_K + V_K`, with `p(g)` at piece `C`. So for each challenge, whether or not the response wraps,
`ψ' = 2 A ψ - 16 c t + p(g) + V`. -/
def Identity : Prop := ∀ A : Mat,
  (∀ g K x p, xi' A g K x p = 2 • A.app (xi x) + stored A x p + if K = 2 then offset A g else 0) ∧
  ∀ (X : Piece → NoncePiece) (P : Piece → AttemptPiece), let x' := x's A X (fun K => maskImage A (P K)) fun K => dither'Of (P K)
    storedSum A X x' = ∑ K, stored A (X K) (P K) ∧
    ∀ (s : Pair) (c : Chal), psi'Of x' c s = 2 • A.app (psiOf X c s) - 16 • scale c (image A s) + offset A (gOf X) + storedSum A X x'
/-- **Lemma 2.** With a uniform vector in place of the hidden piece's `A m - m'` and a uniform `u'`, the pair `(w₁, V)` is uniform, whatever the three pieces of
the nonce and the other pieces of the attempt are. -/
def StoredHides : Prop := ∀ (A : Mat) (J : Piece) (X : Piece → NoncePiece) (b : Piece → Vec 6 Fq) (u : Piece → Vec 6 (Fin 16)),
  ((unif (Vec 6 Fq × Vec 6 (Fin 16))).map fun y => let x' := x's A X (update b J y.1) (update u J y.2); (w1Of x', storedSum A X x')) =
    unif (High × Vec 6 Fq)
/-- The five rows other than `r` fix a vector. -/
def FiveRows (A : Mat) (r : Fin 6) : Prop := ∀ v : Vec 5 Fq, (∀ k : Fin (6 * 256), k.divNat ≠ r → A.app v k = 0) → v = 0
/-- **The stored value beside five polynomials of the low part gives the response** (the second consequence in section 2 of that file), if these five rows of
the matrix fix a vector. How often they
do is not claimed. -/
def Solves : Prop := ∀ (A : Mat) (r : Fin 6) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (s : Pair) (c : Chal) (ψ : Vec 5 Fq), FiveRows A r →
  let x' := x's A X (fun K => maskImage A (P K)) fun K => dither'Of (P K)
  (∀ k : Fin (6 * 256), k.divNat ≠ r →
    psi'Of x' c s k = (2 • A.app ψ - 16 • scale c (image A s) + offset A (gOf X) + ∑ K, stored A (X K) (P K)) k) → ψ = psiOf X c s

end StagedHelpers
