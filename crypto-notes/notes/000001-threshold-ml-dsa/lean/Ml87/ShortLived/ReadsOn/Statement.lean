import Ml87.ShortLived.Statement.Rows
import Ml87.Fips204.ReadsOn.Statement
-- A copy of `ShortLived.ReadsOn.Statement` at the constants of ML-DSA-87.
/-! # One honest signer where SampleInBall reads on

The bounds hold for every run that agrees with the model's up to a short answer of H (`Ml87/Fips204/ReadsOn`). -/
noncomputable section
namespace ShortLived.ReadsOn
open Common Classical _root_.ReadsOn

/-- The step, for an adversary with q calls of H and m signatures. A session makes 4 calls, and the last test 7 for each signature and 2 more. -/
def Step : Prop := ∀ (S : Signer) (𝒜 : Adversary S) (q m : ℕ), (∀ a, (𝒜 a).Calls Move.isHash q) → (∀ a, Leaves (fun r => r.2.length ≤ m) (𝒜 a)) →
  Within alone (game S 𝒜) (chance S 𝒜 + (q + 4 * S.cap + 7 * m + 2 : ℕ) / 2 ^ 331)
/-- The bound of `ShortLived.AtRows`. -/
def Lead : Prop := ∀ w ∈ rows, ∀ cap ≤ w.cap, ∀ (𝒜 : Adversary (w.signer cap)) (q m : ℕ), q ≤ 2 ^ 256 → m ≤ 2 ^ 256 →
  (∀ a, (𝒜 a).Calls Move.isHash q) → (∀ a, Leaves (fun r => r.2.length ≤ m) (𝒜 a)) →
  Within alone (game (w.signer cap) 𝒜)
    (1.004 * (max 0 (World.rom.mlwe87 (toKey w.widths 𝒜)) + World.rom.stmsis87 (toSis w.widths 𝒜)) + 1 / 2 ^ 720 +
      (q + 4 * cap + 7 * m + 2 : ℕ) / 2 ^ 331)
/-- `ShortLived.game` in three parts, with the matrix in the state. -/
def parts (S : Signer) : Game (Rho × Mat) (Move.Reply (X := S.X) (Off := S.Off)) (Bytes × List Sig) :=
  .on (σ := (Rho × Mat) × State S) (fun _ => unif Out)
    (do let a ← sample (unif (Rho × Mat)); let s ← sample S.share; pure (a, a, ⟨s, none, 0, fun _ => none⟩))
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> step S s.1 x s.2) fun o s => (decide ·) <$> winsWith S call s.1 o s.2.t s.2.sessions
/-- The step for each adversary with gains v, and the bound of `ShortLived.AtRowsQuantum`. The gain holds 4 d q / 2^331 (`LongBall.Gain`). -/
def Quantum : Prop :=
  (∀ (S : Signer) (𝒜 : Adversary S) (v : Gains) (m : ℕ), v.Bounds Move.isHash 𝒜 → (∀ a, Leaves (fun r => r.2.length ≤ m) (𝒜 a)) →
    (parts S).chance 𝒜 = chance S 𝒜 ∧
    WithinGames (parts S) alone Move.isHash 𝒜 (chance S 𝒜 + max 0 (v.search 1 (4 * S.cap + 7 * m + 2) (1 / 2 ^ 331)))) ∧
  ∀ w ∈ rows, ∀ cap ≤ w.cap,
    ∀ (𝒜 : Quantum.Attacker (Rho × Mat) (Move (Pad w.b) (Mat × Pad w.b)) Move.Reply (Bytes × List Sig)) (q d h m : ℕ),
    q ≤ 2 ^ 256 → h ≤ 2 ^ 256 → m ≤ 2 ^ 256 → 𝒜.Caps Move.isHash 1 q d h → (∀ a, Leaves (fun r => r.2.length ≤ m) (𝒜.shadow a)) →
    WithinGames (parts (w.signer cap)) alone Move.isHash 𝒜.shadow
      (1.004 * (max 0 (World.rom.mlwe87 (toKey (S := w.signer cap) w.widths 𝒜.shadow)) +
        World.rom.stmsis87 (toSis (S := w.signer cap) w.widths 𝒜.shadow)) + 1 / 2 ^ 360 +
        max 0 ((Gains.quantum q d h).search 1 (4 * cap + 7 * m + 2) (1 / 2 ^ 331)))
end ShortLived.ReadsOn
