import Graupel.Proof.TwoFloodHopSpec
open Common.Hop
namespace Graupel.Proof.Two.Round
export Graupel (tableSampler)
end Graupel.Proof.Two.Round
noncomputable section
namespace Graupel.Proof.Two.Round
open Classical Finset Common Real
open Graupel.Proof.Flood (Div eps three ratio fold)
open Graupel (coined)
open Graupel.Proof.Two.Flood (lnR)
open Common.Hop (val)
open scoped ENNReal

def HopTextAt (T H : ℕ) (L : ℝ) : Prop := ∀ (N : ℕ) [NeZero N] (Q σ α : Type) (R : Q → Type)
  (g : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ SumRequest tableSampler) (SmudgeReply tableSampler R) α) (fin : α → σ × (SmudgeStep → ℕ) → ℝ≥0∞) (s : σ)
  (a : ℝ), 2 ^ 10 ≤ N → (∀ b t, fin b t ≤ 1) → 1 < a → a ≤ 4096 →
  Hop.val (smudgeBox (SmudgeStep.cap T) T H g SumRequest.real) fin p (s, 0) ≤
    (.ofReal (exp L) * Hop.val (smudgeBox (SmudgeStep.cap T) T H g (SumRequest.ideal N)) fin p (s, 0)) ^ (1 - 1 / a)
def HopText : Prop := (∀ T H : ℕ, T ≤ 128 → HopTextAt T H (lnR T H)) ∧ HopTextAt 17 (2 ^ 22) (2 ^ (-7.9 : ℝ)) ∧
  HopTextAt 25 (2 ^ 22) (2 ^ (-7.3 : ℝ)) ∧ HopTextAt 128 (2 ^ 22) (2 ^ (-4.4 : ℝ))
end Graupel.Proof.Two.Round
