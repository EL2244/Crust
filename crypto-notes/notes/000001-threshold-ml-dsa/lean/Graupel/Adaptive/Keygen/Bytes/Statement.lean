import Graupel.Adaptive.Keygen.Statement.Whole
import Graupel.Keygen.Links.Bytes.Statement
/-! # The running digest on bytes, under adaptive corruption

The step of Keygen/Links/Bytes for Entire.Holds. The term for collisions is at most the chance of a named solver against the hash on
bytes, plus the chance that the run meets a history that is not formed.

No claim bounds this last chance. It is 0 if the adversary's replies and the histories that its calls name have the specified forms,
read as in Keygen/Links/Bytes (by reading). The histories of this game hold no empty reply to round 22. Bytes/Witness takes this step with
the reply to round 23, so only the pad of round 23 reads a digest one step short of the specified one. A call of the oracle on keys still names its history, and calls at a bare digest stay outside the game. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Bytes
open Classical Function Common Graupel.Falls
open Graupel.Keygen.Links.Bytes (Writing onBytes)
open Rounds (Joint)
open RoundsKeyed (Reads searches)
open SessionsKeyed
variable (T : ℕ) {N : ℕ} (J : Joint N) (m : ℕ) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (n Q : ℕ)
  (A : SessionsKeyed.Adversary T J m F)
/-- The run of toHash, and the histories that it meets. -/
def met : Prog Empty Nothing (J.late.Hist → Prop) := do
  let K ← sample (unif (RoundsKeyed.Keys m))
  let (_, t) ← ((played T J m loads F c n Q (looking T J m F K A)).via fun z => call (Sum.inr z)).serve
    (keeps (laws (laws (Wire.Cell.law _) fun _ => unif Key) fun _ => unif Keygen.Links.Coins)) fun _ => none
  pure fun d => ∃ z, t (.inl z) ≠ none ∧ Reads d z
/-- **The joined bound, where the hash reads bytes.** -/
def Holds : Prop := Entire.Always fun T N J loads E F c n Q _ _ _ κ A qH q qF qK M m' =>
  ∀ (B : Type) (W : Writing _ _ B) (H : B ⊕ Digest × B → Digest) ε, W.Takes J.late.hash H → 2 ≤ T → T ≤ N → 0 ≤ ε →
  IdealKeygen.Blind E → IdealKeygen.Correct E ε → let X := Entire.unmade T J F n κ A
  Entire.forge T J loads F c n Q κ A ≤ Entire.kemTerms T J loads F n Q κ A qK +
    (searches (2 * n) qF + onBytes (Λ := J.late) (.random fun e : Empty => e.elim) W H (met T J (2 * n) loads F c n Q X)) +
    total T (RoundsKeyed.joint J (2 * n)) loads F c n Q Net.plain ε (unkeyed T J _ F X) qH q M m'
end Graupel.Adaptive.Keygen.Bytes
