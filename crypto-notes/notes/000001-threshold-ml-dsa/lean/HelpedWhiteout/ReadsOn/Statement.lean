import HelpedWhiteout.Statement.Quantum
import Fips204.ReadsOn.Statement
/-! # Helped Whiteout where SampleInBall reads on

The bound holds for each game that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace HelpedWhiteout.ReadsOn
open Common Classical _root_.ReadsOn
variable {G : Setting} {w : ℕ}

/-- The place of H among the game's oracles. -/
def hash : HashAt (Point.law (G := G)) :=
  ⟨(· matches .h _), fun | .h _, o => o | _, _ => 0, fun | .h _, _ => PMF.map_id _ | .order _, e | .com .., e | .keyed .., e => nomatch e⟩
/-- The desk on the vault as one game on the oracles, so that a second game may differ in both parts. -/
def game : Game (Input G) (Move.Reply (G := G)) (Output w) := .on Point.law
  (do let y ← sample (unif _ >>= dealer); (fun o => (y.1, (y.1, take 64 o), Book.State.start, y.2)) <$> call (Point.h (PK.of y.1.a y.1.t).encode))
  (fun x (s : (Input G × Bytes) × Mem G × Secrets G) => (fun r => (r.1.1, s.1, r.1.2, r.2)) <$> (step s.1.2 s.2.1 x).serve real s.2.2)
  fun f s => (fun r => decide (Wins f r.1 r.2 s.2.1)) <$> verified (fun y => call (Point.h y)) (.of s.1.1.a s.1.1.t) f
/-- This game has the model's chance. The step holds for classical and quantum adversaries with qS requests and at most w signatures. -/
def Step : Prop := ∀ (G : Setting) (w qS : ℕ) (𝒜 : Adversary G w) (v : Gains), Sends Move.isAsk 𝒜 qS → v.Bounds Move.isAsk 𝒜 →
  game.chance 𝒜 = odds 𝒜 Wins ∧
  WithinGames game hash Move.isAsk 𝒜 (odds 𝒜 Wins + max 0 (v.search 1 (6 * (qS + 1) + 7 * w) (1 / 2 ^ 425)))
/-- The bound of `HelpedWhiteout.Unforgeable`. -/
def Lead : Prop := ∀ (G : Setting) eS η a1 a2, G.Meets eS η a1 a2 → ∀ (w q qS : ℕ) (𝒜 : Adversary G w),
  Sends Move.isAsk 𝒜 qS → (∀ i, Law.Calls Move.isAsk (𝒜 i) q) → let n := requests G qS; let Q : ℝ := hashes G q qS w
  WithinGames game hash Move.isAsk 𝒜 (twinTerm 𝒜 + ((Q + G.N * qS) / 2 ^ 256 + 4 * Q ^ 2 / 2 ^ 512 + 2 * Q * n / 2 ^ 384) +
    (1 + eS) ^ (n + 1) * (1 / 2 ^ 500 + Q * n / 2 ^ 486 + Sessions.lattice η a1 a2 n (front 𝒜)) +
    (q + (6 * (qS + 1) + 7 * w) : ℕ) / 2 ^ 425)
/-- The bound of `HelpedWhiteout.UnforgeableQuantum`. -/
def Quantum : Prop := ∀ (G : Setting) eS η a1 a2, G.Meets eS η a1 a2 → ∀ (w q d h qS : ℕ) (𝒜 : Attacker G w),
  𝒜.Caps Move.isAsk 1 q d h → Sends Move.isAsk 𝒜.shadow qS → let n := requests G qS; let v := Gains.quantum q d h
  WithinGames game hash Move.isAsk 𝒜.shadow (twinTerm 𝒜.shadow +
    terms G qS w v (Sessions.terms G eS n w (v.under (max · 1) (qS + 1)) (Sessions.lattice η a1 a2 n (front 𝒜.shadow))) +
    v.search 1 (6 * (qS + 1) + 7 * w) (1 / 2 ^ 425))
/-- The answers that count as short are those of H. -/
def Marks : Prop := ∀ (G : Setting) y o, o ∈ (hash (G := G)).short (.h y) ↔ o ∈ Fips204.LongBall.short
end HelpedWhiteout.ReadsOn
