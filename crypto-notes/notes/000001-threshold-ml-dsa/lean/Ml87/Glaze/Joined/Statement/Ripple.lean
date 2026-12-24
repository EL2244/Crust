import Ml87.Glaze.Joined.Statement.Terms
-- A copy of `Glaze.Joined.Statement.Ripple` at the constants of ML-DSA-87.
/-! # The joined form: the widened score and the ripple

Lemmas W1 and W2 of proofs/glaze-shaped.md on the rows for ML-DSA-87, as lemma A11 (a), (b) and (e) of proofs/glaze-joined.md reads them. Draws are exact. The
file glaze-shaped.md reads two figures of W2 on a grid, and the
proof here has closed bounds in their place. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Real JointTest

/-- The comb of 64 points, in nats. -/
def shortTable (J : Fin 64) : ℝ := shortComb.getD J 0 * unit
/-- **The figures of the comb of 64.** The table lies in `[0, ln 2)`, its level rounds to 1.00003, and its ripple at `D = 0.026` is at most `2^-40.5`. -/
def ShortComb : Prop := shortComb.length = 64 ∧ (∀ J, 0 ≤ shortTable J ∧ shortTable J < log 2) ∧ |level shortTable - 1.00003| ≤ 5 / 10 ^ 6 ∧
  ripple shortTable 0.026 ≤ (2 : ℝ) ^ (-40.5 : ℝ)
/-- **Lemma W1 (b).** Under a matrix with even cosets, the score of a signer whose rest passes the check has one distribution for all keys, twists and admissible challenges. -/
def KeyFree : Prop := ∀ L ∈ lines, ∀ (R : Rotation) A x κ (w : Twist R) c, Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 A → L.Passes x κ → Fit c →
  (attempt L A x κ w c).map (·.2) = (freeScore L shells).map (·.1)
/-- **Lemma 5 (c) of proofs/glaze.md on each line**, with the chance `2⁻¹⁹⁵` for the event `ℬ`. -/
def Rippled : Prop := ∀ L ∈ lines, L.Releases (2⁻¹ ^ 195)

end Glaze.Game.Joined
