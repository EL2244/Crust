import Graupel.Moves.Quantum.Statement.Weak
import Graupel.Moves.Quantum.Witness.SealedSpec
/-! # Across resharing, by weak tests: the premise on the advantages can be met with small bounds

The raider of Witness/Spec moves the key once and then takes shares. It calls the PRF on no capsule. The solvers that test also
accept if two secrets are equal, so the claim asks that secrets are spread, beside the spread of capsules. The one move has no
fall inside, and no machine falls before the change. The hash kinds is no secure hash. The raider makes one call in
superposition, at depth 1, and this call holds no secret of a capsule. So no claim here shows what a walk gains at a large
depth, and no claim bounds these terms after two or more moves. -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Weak.Control
open Classical Common Real Graupel.Reshare.Moves.Control
open Graupel.Reshare.Moves.Steady.Control (classical probing Even Rated)

/-- After the move, 2 ^ 43 γ bounds the advantages of all families, for both quantum forms of the raider, each walk and all counts
of oracle calls, at caps of 256 requests on the two committees. This holds for each KEM with both rates. -/
def Sealed : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (σ : Seeded kem) (F : Prims E L kem.CT) S c d P₀ r P msg j γ q h s J,
  0 ≤ γ → kem.Spread γ → Even kem γ → let A := raider F S c d (calm P₀ r) P msg; let n := Moves.Control.twice r
  Priced F σ n (classical F A) q h s J (2 ^ 43 * γ) (2 ^ 43 * γ) ∧ Priced F σ n (probing F j A) q h s J (2 ^ 43 * γ) (2 ^ 43 * γ)
/-- If no request is allowed, there is no slot, and 0 bounds all families for each adversary. -/
def Idle : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (σ : Seeded kem) (F : Prims E L kem.CT) S (B : QuantumAdversary F S) q h s J,
  Priced F σ 0 B q h s J 0 0
/-- B makes one call in superposition, four classical oracle calls and M other moves. It meets the premises on the counts and on the
advantages at the bound a, for a walk of J steps of length ln 4. Its limit at one ε is then at most 2 ^ (-130.8). -/
def Low {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {S : Source} (D : Adaptive.After.Drift S) (table : Bool → Adaptive.After.Caller S → ℝ)
    (σ : Seeded kem) (B : QuantumAdversary F S) (M : ℕ) (n : L.Place → ℕ) (u J : ℕ) (a δ γ : ℝ) : Prop :=
  Capped F B 1 1 4 M n u ∧ 8 * 1 * 1 + strings n 4 < 2 ^ 256 ∧ Priced F σ n B 1 4 (log 4) J a a ∧ ∀ rel,
    limit F D table B rel (2 ^ (-130.91 : ℝ)) (beside n u (log 4) J a a 1 1 4) (under n u a a δ γ 1 1 4 M) 1 1 4 M ≤ 2 ^ (-130.8 : ℝ)
/-- This holds after the move for each walk of at most 16 steps, under the hash kinds, with no picked handle, at the rates of the
witness on sizes with secrets spread at 2 ^ (-256), and on a line of up to 2 ^ 22 + 1 committees. -/
def Below : Prop := Sources fun S D table => ∀ (E : Evaluator) (L : Line) (kem : Kem) (σ : Seeded kem) (F : Prims E L kem.CT) c (d : Change) P₀ r P msg j,
  F.hash = kinds → d.handle = none → 0 < r → L.last ≤ 2 ^ 22 → kem.Spread (1 / 2 ^ 256) → Even kem (1 / 2 ^ 256) → ∀ J ≤ 16,
  Low D table σ (probing F j (raider F S c d (calm P₀ r) P msg)) (1794 + P.card) (Moves.Control.twice r) 512 J (1 / 2 ^ 213)
    (2 ^ (-174.8 : ℝ)) (1 / 2 ^ 256)
/-- With no move it holds at the bound 0, for each hash, each change and all rates. -/
def Small : Prop := Sources fun S D table => ∀ (E : Evaluator) (L : Line) (kem : Kem) (σ : Seeded kem) (F : Prims E L kem.CT) c d P msg j δ γ,
  L.last ≤ 2 ^ 22 → ∀ J ≤ 16, Low D table σ (probing F j (raider F S c d [] P msg)) (2 + P.card) 0 0 J 0 δ γ
/-- Rated says that a toy KEM meets the premises of Below on the KEM and the hash together. -/
def Moved : Prop := Sealed ∧ Idle ∧ Below ∧ Small ∧ Rated
end Graupel.Reshare.Moves.Steady.Weak.Control
