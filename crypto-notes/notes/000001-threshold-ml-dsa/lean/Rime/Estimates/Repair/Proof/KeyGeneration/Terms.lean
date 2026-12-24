import Rime.Estimates.Repair.Proof.KeyGeneration.Plan
/-! # Suites 7 and 11: the terms of key generation -/
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G}
/-- The six steps that hide values in one run, as (b, m, s): b values of s bits are hidden, and m values must differ. The
fifth hides the seeds of the cover. -/
def hops (G : Setting) (C' : PieceSet G) : List (ℕ × ℕ × ℕ) := [(G.W.qRun, G.W.qRun, 512), (G.W.qRun, G.W.qRun, 512), (G.n, G.n ^ 2 + G.n + 1, 256),
  (G.n ^ 2, G.n ^ 2, 512), (#(cover C') * G.W.qRun, #(cover C') * G.W.qRun, 256), (1, 1, 384)]
/-- The forger of identity keys, the distinguishers for ML-KEM-1024 and F, the last layer, and the price of the steps that
plant ρ. -/
structure Solvers where
  (toEuf : ∀ {G} (T : Signer G), ToEuf T) (toKem : ∀ {G} (T : Signer G), Win → PieceSet G → Party G → ToKem T)
  (toPrf : ∀ {G} (T : Signer G), Win → PieceSet G → Party G → ToPrf T) (bottom : ∀ {G} (T : Signer G), PieceSet G → Party G → Bottom T)
  (toll : Setting → Gains → ℕ → ℕ → ℝ)
/-- The price of planting ρ on the route tested. -/
def toll (G : Setting) (v : Gains) (M n : ℕ) : ℝ :=
  (#G.W.C + 1) * v.factor (width G) n (2 ^ 512) + (G.W.qRun * M + 1 : ℕ) / 2 ^ 256
/-- From level 10 of the box to the game after key generation, at the price toll. -/
def Closes (S : Solvers) : Prop := Inner fun {G} T c C' ld B b v M n =>
  b 10 ≤ (dealtGame T c C').chance ((S.bottom T C' ld).run B) + S.toll G v M n
/-- The layer from the inner game to the game after key generation, for run r. -/
def Solvers.toDealt (S : Solvers) (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) := (upper C' ld T r).comp (S.bottom T C' ld)
/-- The summand for run r, given a bound x on the game after key generation. It adds N² qRun terms of IND-CCA, one term
prf for each hidden key, and the prices of the steps on oracles. M bounds the messages to the box and n the box's own
calls. -/
def Solvers.run (S : Solvers) (T : Signer G) (c : Win) (C' : PieceSet G) (ld : Party G) (A : Attacker T) (v : Gains) (M n r : ℕ) (x : ℝ) : ℝ :=
  let B := (upper C' ld T r).run A
  (√(x
      + ∑ j ∈ range (G.n ^ 2), ∑ i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((S.toKem T c C' ld).run B))
      + ∑ i, prf G.W.prf ((toKey G.W.prf i).run ((S.toPrf T c C' ld).run B) ()) + S.toll G v M n
      + G.W.qRun ^ 2 / 2 ^ 257
      + ((hops G C').map fun x => v.hideE 1 n (x.1 / 2 ^ x.2.2) + x.2.1 ^ 2 / (2 * 2 ^ x.2.2)).sum)
    + ((hops G C').map fun x => v.hideX 1 n (x.1 / 2 ^ x.2.2)).sum) ^ 2
/-- The bound on seeded for N messages, given a bound x r on the game after key generation for each run r below qG. It
holds the price of collisions, one term euf for each honest party, the sum over the runs, and a term for a repeated
nonce. -/
def Solvers.terms (S : Solvers) (T : Signer G) (c : Win) (C' : PieceSet G) (ld : Party G) (w : ℕ) (A : Attacker T) (v : Gains) (N : ℕ)
    (x : ℕ → ℝ) : ℝ := let M := calls G w N
  v.collide 1 M (1 / 2 ^ 512) + ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((S.toEuf T).run A))
      + ∑ r ∈ range G.W.qG, S.run T c C' ld A (v.under id M) M (calls G w M) r (x r)
      + (√((G.W.qRun * M : ℕ) / 2 ^ 256 + G.W.qRun ^ 2 / 2 ^ 257 + (v.under id M).hideE 1 (calls G w M) (G.W.qRun / 2 ^ 512)
        + G.W.qRun ^ 2 / (2 * 2 ^ 512)) + (v.under id M).hideX 1 (calls G w M) (G.W.qRun / 2 ^ 512)) ^ 2
/-- The chance in seeded is at most the terms at the chances of the programs that toDealt makes of the adversary. -/
def Bound (S : Solvers) : Prop := ∀ G (T : Signer G) c C' ld w A (v : Gains) N, Fit T C' ld w → Pos v →
  v.Bounds Call.isOra A → Sends Call.isOra A N →
  (seeded T c).chance A ≤ S.terms T c C' ld w A v N fun r => (dealtGame T c C').chance ((S.toDealt T C' ld r).run A)
/-- The terms grow with the inner bounds x r. -/
def Grows (S : Solvers) : Prop := ∀ G (T : Signer G) c C' ld w A (v : Gains) N (x x' : ℕ → ℝ), Pos v →
  (∀ r < G.W.qG, x r ≤ x' r) → S.terms T c C' ld w A v N x ≤ S.terms T c C' ld w A v N x'
/-- The steps together give Bound. -/
def Joins : Prop := ∀ S : Solvers, Tools → Shell S.toEuf → Draws → Roles → Kems S.toKem → Names → Pads → Lates →
  Randoms S.toPrf → Closes S → Idles → Counts → Bound S
end Rime.Estimates.Repair.Still.Keygen
