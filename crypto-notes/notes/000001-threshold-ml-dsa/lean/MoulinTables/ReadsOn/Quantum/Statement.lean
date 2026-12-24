import MoulinTables.Statement.Quantum
import MoulinCores.ReadsOn.Quantum.Statement
/-! # Frazil where SampleInBall reads on, for quantum adversaries

The bound holds for every game on ideal steps that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace MoulinTables.ReadsOn.Quantum
open Common _root_.ReadsOn

/-- `Setup.game` in three parts. -/
def parts (s : Setup) := MoulinCores.ReadsOn.Quantum.underKey s.start (fun key => s.whole key) s.New
/-- This game has the model's chance. The step holds for classical and quantum adversaries with m moves, and a step of the game makes at most 544 calls of H. -/
def Step : Prop := ∀ (s : Setup) (A : s.Adversary) (v : Gains) (m : ℕ),
  v.Bounds Sum.isLeft (fun _ : Unit => A) → Sends Sum.isLeft (fun _ : Unit => A) m → (parts s).chance (fun _ => A) = Pr (s.game A) ∧
  WithinGames (parts s) alone Sum.isLeft (fun _ => A) (Pr (s.game A) + max 0 (v.search 1 (544 * (m + 2)) (1 / 2 ^ 425)))
/-- The bound of `MoulinTables.QuantumNumbers`. -/
def Numbers : Prop := ∀ (s : Setup) (F : s.Attacker) (q d h m W : ℕ) (a : ℝ), s.Ok → F.Caps Sum.isLeft 1 q d h →
  Sends Sum.isLeft F.shadow m → q ≤ W → d ≤ W → h ≤ W → 2 ^ 18 * (m + 1) ≤ W →
  WithinGames (parts s) alone Sum.isLeft F.shadow (s.numbers W m a (World.rom.nma65 true (s.forger (F.shadow ()))) +
    (Gains.quantum q d h).search 1 (544 * (m + 2)) (1 / 2 ^ 425))
end MoulinTables.ReadsOn.Quantum
