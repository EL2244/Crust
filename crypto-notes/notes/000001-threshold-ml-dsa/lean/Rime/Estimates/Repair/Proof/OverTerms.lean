import Rime.Estimates.Repair.Proof.KeyGeneration.Spec
import Rime.Estimates.Repair.Proof.MoveKemSpec
/-! # Suites 7 and 11: the terms of repair

The layer toStill serves the calls of repair and stands above each layer of key generation. Its terms lie outside the
sum over runs. -/
noncomputable section
namespace Rime.Estimates.Repair.Keygen
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Moves
export Rime.Estimates.Repair.Still.Keygen (Op Op.isOra Op.Reply Box' Cell Below Low Caller toKem toPrf bottom toll Data Data.Fits Last)
variable {G : Setting} [M : Caps]
/-- The layer from the inner game to the box of secrets for run r of the party h, under toStill. -/
def upper (C' : PieceSet G) (ld : Party G) (T : Signer G) (r : ℕ) := (toStill T).comp (Still.Keygen.upper C' ld T r)
/-- The forger of identity keys, under toStill. The layer toSigner narrows it to one key. -/
def Shell.toEuf (T : Signer G) := (toStill T).comp (Still.Keygen.Shell.toEuf T)
/-- The solvers below toStill, and the layer to the keys of new seeds. -/
structure Solvers where
  (low : Still.Keygen.Solvers) (toLasting : ∀ {G} (T : Signer G), Win → ToLasting T)
/-- The named solvers, on the route tested. -/
def solvers : Solvers := ⟨Still.Keygen.solvers, toLasting⟩
variable (S : Solvers)
def Solvers.toEuf (T : Signer G) := (toStill T).comp (S.low.toEuf T)
/-- The layer from the box of secrets to the game on the ML-KEM keys of runs, taken from the solvers below toStill. -/
abbrev Solvers.toKem := @S.low.toKem
/-- The layer from the box of secrets to the game on F under the hidden keys, taken from the solvers below toStill. -/
abbrev Solvers.toPrf := @S.low.toPrf
/-- The layer from the box of secrets to the game after key generation, taken from the solvers below toStill. -/
abbrev Solvers.bottom := @S.low.bottom
/-- The layer from the inner game to the game after key generation, for run r. -/
def Solvers.toDealt (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) := (toStill T).comp (S.low.toDealt T C' ld r)
/-- The three steps that hide values above toStill, as (b, m, s): b values of s bits are hidden, and m values must differ. -/
def hops (G : Setting) : List (ℕ × ℕ × ℕ) :=
  [(G.n + M.devices, G.n + M.devices, 256), (M.messages, M.messages, 256), (M.messages, M.messages, 512)]
/-- The bound on the game, given the chance x r after key generation in run r: the terms of key generation for the program
that toStill makes of the adversary, one term of IND-CCA and one of slip for each key of repair and each message under
it, and the terms for collisions, zero streams and hidden seeds of repair. -/
def Solvers.terms (T : Signer G) (c : Win) (C' : PieceSet G) (ld : Party G) (w : ℕ) (A : Attacker T) (v : Gains) (N : ℕ)
    (x : ℕ → ℝ) : ℝ := let n := calls G w N; let B := (S.toLasting T c).run A
  (√(S.low.terms T c C' ld w ((toStill T).run A) (v.under id ((8 * G.n + 16) * (N + 2))) (2 * (N + 2)) x
      + v.collide 1 n (1 / 2 ^ 512)
      + ∑ i ∈ range M.keys, ∑ j ∈ range M.perKey,
          (cca G.W.kem ((toLast G.W.kem _ _ M.keys M.perKey i j).run B) + slip G.W.kem ((toSlip G.W.kem _ _ M.keys M.perKey i j).run B))
      + (M.messages + M.restores : ℕ) / 2 ^ 256 + (N + 1 : ℕ) ^ 2 / 2 ^ 512
      + ((hops G).map fun x => v.hideE 1 n (x.1 / 2 ^ x.2.2) + x.2.1 ^ 2 / (2 * 2 ^ x.2.2)).sum)
    + ((hops G).map fun x => v.hideX 1 n (x.1 / 2 ^ x.2.2)).sum) ^ 2
/-- The chance in the inner game is at most the terms at the chances of the programs that toDealt makes of the adversary. -/
def Bound : Prop := ∀ G (T : Signer G) c C' ld w A (v : Gains) N, Fit T C' ld w → Pos v →
  v.Bounds Call.isOra A → Sends Call.isOra A N →
  (game T c).chance A ≤ S.terms T c C' ld w A v N fun r => (dealtGame T c C').chance ((S.toDealt T C' ld r).run A)
/-- The terms grow with the inner bounds x r. -/
def Grows : Prop := ∀ G (T : Signer G) c C' ld w A (v : Gains) N (x x' : ℕ → ℝ), Pos v →
  (∀ r < G.W.qG, x r ≤ x' r) → S.terms T c C' ld w A v N x ≤ S.terms T c C' ld w A v N x'
/-- The steps together give Bound. -/
def Joins : Prop := ∀ S : Solvers, Tools → Seeds → Clashes → Moves.Kems S.toLasting → Wraps → Zeros → Macs → Lids → Moves.Counts →
  Still.Keygen.Bound S.low → Bound S
end Rime.Estimates.Repair.Keygen
