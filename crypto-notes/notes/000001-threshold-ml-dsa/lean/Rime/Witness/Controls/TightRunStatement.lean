import Rime.Witness.Controls.RunStatement
import Rime.Witness.Controls.TightStatement
/-! # Rime: T corrupt parties forge at 3 of 5, with primitives that may fail

Forge asks for Works and Passes, which only toy primitives are shown to meet. Forges drops both premises for the same adversary, as
Rime/Witness/Controls/RunStatement.lean does for all parties but one. -/
open Common Rime.Model
noncomputable section
namespace Rime.Witness.Controls.Tight
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Recorded
variable {ρ : Row} {W : World ρ.n} (x : Tests) (u : Fin ρ.n) (D : PieceSet (setting ρ W)) (d : Output ρ W) (k : Counts) (least : Prop) (weak : Bool)
/-- The game with the adversary taken. It gives the verdict of winOrEqual, and whether taken stopped at the pieces. -/
def whole : X (signer ρ W) (Bool × Bool) :=
  Hop.play setup (host x (typed _)) (fun (f : Except Bool (Output ρ W) × ℕ) s =>
    (fun b => (b || decide (s.vk u = s.vk W.h), decide (f.1 = .error true ∧ s.vk u ≠ s.vk W.h))) <$>
      final k least weak (f.1.toOption.getD d, f.2) s) (tallied (Φ := typed _) fun vk => (taken u D vk).run)
/-- The chance that taken stops at the pieces, or that a primitive fails at the values of the run. -/
def halts : ℝ := (lazy Ora.law ((fun o => decide (o.1.2 = true ∨ ¬ WorksAt o.2)) <$> noted (whole x u D d k least weak)) (fun _ => none) true).toReal
/-- At each row with N = T + 2, on typed oracles, if some piece set holds both honest parties, the first T parties reach both wins, or the two
honest identity keys are equal, with a chance of at least 1 - halts. Under Once halts is below 1, and under Works and Passes it is 0. -/
def Forges : Prop := ∀ ρ ∈ allowed, ρ.n = ρ.t + 2 → ∀ (W : World ρ.n) (u : Fin ρ.n), Exact W → u.val = ρ.t → W.h.val = ρ.t + 1 →
  W.C = Iio u → ∀ D : PieceSet (setting ρ W), u ∈ D.1 → W.h ∈ D.1 → ∀ d (k : Counts) least weak e, 2 ≤ k.qRun → 1 ≤ k.qG →
  (2 ^ 12 ≤ k.qH → 1 - halts ⟨false, e⟩ u D d k least weak ≤ winOrEqual ⟨false, e⟩ u k least weak (winner u D d)) ∧
  (Once W → halts ⟨false, e⟩ u D d k least weak < 1) ∧ (Works W → Passes W → halts ⟨false, e⟩ u D d k least weak = 0)
end Rime.Witness.Controls.Tight
