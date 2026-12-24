import Rime.Estimates.Proof.Statement.Small
import Rime.Estimates.Repair.Proof.Statement
/-! # Suites 7 and 11: the number against quantum adversaries, in the inner game

Sized bounds the chance of a quantum adversary by 64 δ, on typed oracles alone. It needs these premises.

- The party h, fixed before the game, starts one run of key generation. The game refuses a second start, although the
coordinator can abort a run and an honest run can fail (V9).
- There are at most 2^24 runs in all, 2^92 offers, and 2^68 commitments and 2^64 sessions under a key (Capped), within
the caps on repairs of Moved.
- The adversary makes q ≤ 2^120 quantum calls in d layers with d q ≤ 2^150, so 2^75 if they run in sequence, at most
2^90 classical calls and at most 2^93 moves (Within).
- The solvers of grid MLWE (of MLWE at the stock rows), SelfTargetMSIS and MSIS gain at most δ, for a δ of at least
2^-73. Each other solver, those of ML-KEM-1024 and the identity keys among them, gains at most δ / 2^29, which is 2^-102 at
the least δ, and so does the program of slip.

Repair.Statement.Runs has the number for any count of runs at h. At δ = 2^-73 this is 2^-67, of which the 2^33 terms
of repair take 2^-69. It is no margin. The caps count no work on lattices, and the solvers make more calls than the
adversary (Statement.Rows), so δ is to be chosen for their work. -/
noncomputable section
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [M : Caps]
open Classical Finset Shared.Games Common Rime.Estimates.Repair.Keygen
export Rime.Estimates.Bound (chosen Capped Within)
/-- The caps on repairs: at most 2^24 new seeds, key pairs, messages of helpers and calls of take, and 2^8 messages to one
key. -/
def Moved : Prop := M.devices ≤ 2 ^ 24 ∧ M.keys ≤ 2 ^ 24 ∧ M.messages ≤ 2 ^ 24 ∧ M.perKey ≤ 2 ^ 8 ∧ M.restores ≤ 2 ^ 24
variable (p : Route)
/-- The advantages against the identity keys, ML-KEM-1024 (in key generation and in repairs) and F, and the term slip, are
at most ε. For the strong win the advantage in MSIS is at most δ. -/
def HardKey {G : Setting} (T : Signer G) (c : Win) (C' : PieceSet G) (ld : Party G) (A : Attacker T) (ε δ : ℝ) : Prop :=
  (∀ i, euf G.W.identity ((toSigner G.W.identity i).run ((p.S.toEuf T).run A)) ≤ ε) ∧
  (∀ i j, let B := (p.S.toLasting T c).run A
    cca G.W.kem ((toLast G.W.kem _ _ M.keys M.perKey i j).run B) ≤ ε ∧ slip G.W.kem ((toSlip G.W.kem _ _ M.keys M.perKey i j).run B) ≤ ε) ∧
  ∀ r < G.W.qG, let B := (upper C' ld T r).run A
    (∀ j i, cca G.W.kem ((toPair G.W.kem (G.n ^ 2) j i).run ((p.S.toKem T c C' ld).run B)) ≤ ε) ∧
    (∀ i, prf G.W.prf ((toKey G.W.prf i).run ((p.S.toPrf T c C' ld).run B) ()) ≤ ε) ∧
    (c = .strong → Strong.msis ((Sess.toMsis T C').run ((p.S.toDealt T C' ld r).run A)) ≤ δ)
export Rime.Estimates.Bound (HardBox)
/-- HardKey, and HardBox for the solvers of each run. -/
def HardFlags {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (c : Win) (A : Attacker (Masked.signer ρ W))
    (ε δ : ℝ) : Prop := HardKey p _ c C' ld A ε δ ∧ ∀ r < W.qG, HardBox (Rest.Core.Many.frame ρ W 512) (c = .weak)
  ((Rest.Core.Many.toIdeal C').run ((Rest.Share.toSums C').run ((Shown.toShown C').run ((p.S.toDealt _ C' ld r).run A)))) δ
/-- The adversary keeps its counts, and they lie within the caps. -/
def Keeps {G : Setting} {T : Signer G} (A : Foe T) (q d h N : ℕ) : Prop :=
  Within q d h N ∧ A.Caps Call.isOra 1 q d h ∧ Sends Call.isOra A.shadow N
/-- Under the premises of the header, each win has a chance of at most 64 δ. -/
def Sized : Prop := ∀ δ : ℝ, 1 / 2 ^ 73 ≤ δ →
  ∀ ρ ∈ rows, ∀ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) ld (A : Foe _) q d h N,
  Fit C' ld → Capped W → Moved → Keeps A q d h N → ∀ c, HardFlags p C' ld c A.shadow (δ / 2 ^ 29) δ →
    (game _ c).chance A.shadow ≤ 64 * δ ∧ (c = .released → (Recorded.game _ Recorded.Released).chance A.shadow ≤ 64 * δ)
export Rime.Estimates.Bound (Full)
/-- At each row, with T - 1 corrupt parties and the caps of Capped full, some adversary has no advantage in any problem.
The proof takes toy primitives and an adversary that makes no call and no move. -/
def Idle : Prop := ∀ ρ ∈ rows, ∃ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (A : Foe (Masked.signer ρ W)),
  #W.C = ρ.t - 1 ∧ Fit C' ld ∧ Full W ∧ Keeps A (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) ∧ ∀ c, HardFlags p C' ld c A.shadow 0 0
end Rime.Estimates.Repair.Bound
