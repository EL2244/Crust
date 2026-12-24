import Rime.Mldsa87.Witness.GameControlsStatement
import Rime.Mldsa87.Witness.RecordStatement
/-! # Rime at ML-DSA-87: all parties but one forge, with primitives that may fail

Seized promises a sure win under Works and Passes, which only toy primitives are shown to meet: a signer with a cap and ML-KEM
fail on some inputs, and Passes admits one draw for all pieces. Forges drops both premises for the same adversary. It
wins unless a piece of this run fails its draw or its check, or a primitive fails at a value of this run. No claim
bounds the chance of these two events, but Possible keeps it under 1 for primitives that work at one input each. -/
open Rime.Mldsa87.MaskedForm.Model
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Controls
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Recorded
open Rime.Recorded (noted)
variable {ρ : Row} {W : World ρ.n}

/-- Returned signatures verify, generated keys of the KEM are valid, and unused identity keys exist. -/
structure Exact (W : World ρ.n) : Prop where
  (sound : Sound W) (valid : ∀ d, W.kem.valid (W.kem.gen d).1) (spare : ∀ vk : Keys ρ W, ∃ y, Spare vk y)
variable (x : Tests) (D : PieceSet (setting ρ W)) (d : Output ρ W) (k : Counts) (least : Prop) (weak : Bool)
/-- The game with the adversary seized. It gives the verdict, and whether seized stopped at the pieces. -/
def whole : X (signer ρ W) (Bool × Bool) :=
  Hop.play setup (host x (typed _)) (fun (f : Except Bool (Output ρ W) × ℕ) s =>
    (·, decide (f.1 = .error true)) <$> final k least weak (f.1.toOption.getD d, f.2) s) (tallied (Φ := typed _) fun vk => (seized D vk).run)
/-- The chance that seized stops at the pieces, or that a primitive fails at the values of the run. -/
def halts : ℝ := (lazy Ora.law ((fun o => decide (o.1.2 = true ∨ ¬ WorksAt o.2)) <$> noted (whole x D d k least weak)) (fun _ => none) true).toReal
/-- At each row with N = T + 1, on typed oracles, T corrupt parties reach both wins with a chance of at least 1 - halts. -/
def Forges : Prop := ∀ ρ ∈ allowed, ρ.n = ρ.t + 1 → ∀ W : World ρ.n, Exact W → (∀ j, j ≤ W.h) → W.C = univ.erase W.h →
  ∀ D : PieceSet (setting ρ W), W.h ∈ D.1 → ∀ d (k : Counts) least weak e, 1 ≤ k.qRun → 1 ≤ k.qG → 2 ^ 12 ≤ k.qH →
  1 - halts ⟨false, e⟩ D d k least weak ≤ printed ⟨false, e⟩ _ k least weak (winner D d)
/-- The primitives work at the digest 0, the coins 0 and the seed 0, and for some keys and labels, one for each piece, F
gives pieces whose shares pass the key check. -/
structure Once (W : World ρ.n) : Prop where
  zero : WorksAt (T := signer ρ W) []
  pieces : ∃ (key : PieceSet (setting ρ W) → Key) (lab : PieceSet (setting ρ W) → Dig) (E : PieceSet (setting ρ W) → Pair),
    (∀ C, ρ.dist.draw (W.prf.use (key C) (.piece (lab C))) = some (E C)) ∧
    ∀ i (S : SignerSet (setting ρ W)), i ∈ S.1 → (setting ρ W).check i S.1 (shareOf E i S)
/-- Under Once halts is below 1, and under Works and Passes it is 0. -/
def Possible : Prop := ∀ ρ ∈ allowed, ρ.n = ρ.t + 1 → ∀ W : World ρ.n, Exact W → (∀ j, j ≤ W.h) → W.C = univ.erase W.h →
  ∀ D : PieceSet (setting ρ W), W.h ∈ D.1 → ∀ d (k : Counts) least weak e, 1 ≤ k.qRun → 1 ≤ k.qG →
  (Once W → halts ⟨false, e⟩ D d k least weak < 1) ∧ (Works W → Passes W → halts ⟨false, e⟩ D d k least weak = 0)
/-- At a row 2 of 3 the premises of Forges and Once hold in a world whose signer gives up on some coins. -/
def Frail : Prop := ∃ ρ ∈ rows, ρ.t = 2 ∧ ρ.n = 3 ∧ ∃ W : World ρ.n, Exact W ∧ Once W ∧ ¬ Works W ∧ (∀ j, j ≤ W.h) ∧ W.C = univ.erase W.h ∧
  (∃ D : PieceSet (setting ρ W), W.h ∈ D.1) ∧ Nonempty (Output ρ W)
end Rime.Mldsa87.MaskedForm.Witness.Controls
