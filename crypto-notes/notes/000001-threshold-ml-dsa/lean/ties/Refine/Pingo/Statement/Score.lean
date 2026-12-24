import Refine.Pingo.Statement.Rows
import Pingo.Scores.Statement.Fixed
/-! # The score of an attempt -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept)
open _root_.Pingo.Relation (spin)

/-- The three words of a try: 9, 9 and 10 bytes, cut to 70, 70 and 80 bits. -/
def tried (b : Bytes) : ℤ × ℤ × ℤ :=
  ((number (b.take 9) % 2 ^ 70 : ℕ), (number ((b.drop 9).take 9) % 2 ^ 70 : ℕ), (number (b.drop 18) % 2 ^ 80 : ℕ))
/-- The words lie in neither of the two corners that are drawn again. -/
def Kept (u : ℤ × ℤ × ℤ) : Prop := let top := (u.1 / 2 ^ 44, u.2.1 / 2 ^ 44, u.2.2 / 2 ^ 44)
  top ≠ (2 ^ 26 - 1, 2 ^ 26 - 1, 0) ∧ top ≠ (0, 0, 2 ^ 36 - 1)
/-- The first try from place i of a stream that is kept, and the place after it. -/
def dither (f : Flow) (i : ℕ) : Option ((ℤ × ℤ × ℤ) × ℕ) := firstKept 28 (fun b => if Kept (tried b) then some (tried b) else none) f i

/-- The model draws its score from uniform words, given this test. Only reading joins tried on uniform bytes to these words. -/
def AsDrawn : Prop := ∀ X, Scores.dithered X = (Common.given (do pure (← Scores.bits 70, ← Scores.bits 70, ← Scores.bits 80)) Kept).map
  fun u => Squares.scored X u.1 u.2.1 u.2.2

/-- plain is line 1 of the model's program for the score, and round_at is line 3, with the model's real constants, in
these ranges. -/
def Lines : Prop :=
  (∀ d r, OnRow d r → ∀ (kc : Std.Array I64 256#usize) (g : Slice I128) κ c γ, IntsAre kc.val (spin c (Relation.whole κ)) → IntsAre g.val γ →
    ∑ k, spin c (Relation.whole κ) k ^ 2 ≤ (r.Bt : ℤ) ^ 2 → (∀ t, |γ t| < 2 ^ 96) →
    score.plain d.b kc g ⦃ x => x.val = Scores.unitsOf r κ c γ ∧ |x.val| < 2 ^ 111 ⦄) ∧
  ∀ (x : I128) (u₁ u₂ u : U128), |x.val| < 2 ^ 120 → u₁.val < 2 ^ 70 → u₂.val < 2 ^ 70 → u.val < 2 ^ 80 →
    score.round_at x u₁ u₂ u ⦃ n => n.val = Squares.scored x.val u₁.val u₂.val u.val ⦄

/-- rounded gives nothing and reads nothing if the pad has no room. Else it gives the model's score on the first try that is kept,
and it fails to end only if no try is kept. -/
def Rounds : Prop := ∀ d r, OnRow d r → ∀ s f i, Gives s f i → ∀ (k c : Std.Array I64 256#usize) (l : glaze.latent.Latent) κ y γ,
  IntsAre k.val (Relation.whole κ) → (∀ t, |κ t| < 2 ^ 31) → IntsAre c.val y → (∀ t, |y t| ≤ 1) → IntsAre l.g.val γ → (∀ t, |γ t| < 2 ^ 96) →
  if ∑ t, spin y (Relation.whole κ) t ^ 2 ≤ (r.Bt : ℤ) ^ 2 then
    Runs (score.rounded s d k c l) (dither f i) fun x u =>
      x.1.map (·.val) = some (Squares.scored (Scores.unitsOf r κ y γ) u.1.1 u.1.2.1 u.1.2.2) ∧ Gives x.2 f u.2
  else score.rounded s d k c l = .ok (none, s)

def Scoring : Prop := AsDrawn ∧ Lines ∧ Rounds

end Refine.Pingo
