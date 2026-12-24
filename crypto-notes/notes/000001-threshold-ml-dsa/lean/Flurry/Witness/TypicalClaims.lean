import Flurry.Witness.FullClaims
/-! # A session at typical draws can occur in the full game

The sessions of `RowsSign` set no hint. Here a simple generator gives a dense matrix, and the words from which the sampler's
own rule makes three pieces and two nonces. The session passes with hints in use, so `Reaches` applies to it. The answer of
`H` that gives the challenge is chosen, and so are the two answers of `G` that give the turns. -/
noncomputable section
open Common
namespace Flurry.Wit.Full
open Classical Finset Function Setup Strong

/-- A generator of 128-bit words: two cubes modulo `2^128 - 159`. -/
def mix (n : ℕ) : ℕ := (((n + 1) * 210306068529402873165736369884012333109) ^ 3 % (2 ^ 128 - 159) + n) ^ 3 % (2 ^ 128 - 159)
/-- A coefficient by the sampler's rule, on the words from `8 n` on. -/
def coeff (ws : List ℕ) (n : ℕ) : ℤ := ws.zipIdx.foldl (fun v w => v + w.1 * ShortLived.Draw.signed (mix (8 * n + w.2))) 0
/-- A piece or a nonce with these weights, from the coefficient `s` on. -/
def drawn (ws ws' : List ℕ) (s : ℕ) : Pair := (fun i => coeff ws (s + i), fun i => coeff ws' (s + 1280 + i))
/-- Two of three on the rows at the larger budget. All three parties make the key, the first and the third sign, and the third
moves to a new process before the session. -/
def roles : Roles (Rows.setting true 3 2 3 ∅) := ⟨univ, ({0, 2} : Finset (Fin 3)), ({2} : Finset (Fin 3)), [0, 0]⟩
def draws : Draws (Rows.setting true 3 2 3 ∅) where
  a := (0, fun i j k => mix (10 ^ 6 + 256 * (5 * i + j) + k))
  x p := drawn [1, 7] [1, 3] (4096 * p)
  y p := drawn (Rows.entry 3).y1 (Rows.entry 3).y2 (4096 * (p + 3))
  turn := ![5, 300, 411]
  spin := ![77, 509, 0]
/-- **A typical session can occur.** There is an answer `o` with a challenge of 49 signs such that, under all functions `H` and `G` that
give `o` at the session's `c~` and the words of the draws, the session passes with 45 hints and a response of size 100,000 or more.
With any keys of ML-DSA-65 and distinct keys of the toy KEM to each party, the honest run of the full game can output this key and signature. Such functions
exist. -/
def Typical : Prop := roles.Ok ∧ Possible roles draws ∧ ∃ o, sampleInBall o ∈ Ball ∧
  let Chosen (g : Tables _) := g.H (tilde roles g.H draws) = o ∧ Words roles draws g
  (∃ g, Chosen g) ∧ ∀ g, Chosen g → Passes roles g.H draws ∧ Common.weight (signature roles g.H draws).h = 45 ∧
    100000 ≤ size (centred (response roles g.H draws)) ∧
    ∀ full L, 0 < L → ∀ (S : Strings _ openKem) blank (Λ : Keys _ (World.rom.mldsa full Stock.key L 55) openKem), Λ.Drawn →
      let p := game S (coordinator roles blank) (Outputs roles g.H draws Λ)
      May g p True ∧ 0 < chanceOf p
end Flurry.Wit.Full
