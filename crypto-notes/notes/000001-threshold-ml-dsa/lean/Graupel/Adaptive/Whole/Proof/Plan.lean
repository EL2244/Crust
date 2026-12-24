import Graupel.Adaptive.Whole.Proof.WidePlan
import Graupel.Adaptive.Whole.Statement.Claim
/-! # Graupel under adaptive corruption: the upper hops, the counts, and the join -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Common.Threshold Graupel.Adaptive Graupel.Proof
open Common (Game Sends)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-- The chance of a forgery at the count that rel chooses. -/
def forging (rel : Bool) (A : Adaptive.Adversary F T N) : ℝ := if rel then forgeUnreleased F T N A else Adaptive.forge F T N .opened A
/-- One statement for all committees and bounded adversaries. -/
def Always (p : ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ), Adaptive.Adversary F T N → ℕ → ℕ → Prop) : Prop :=
  ∀ E F T N A q M, 1 ≤ T → T ≤ N → N ≤ 128 → Adaptive.Bounded F T N A q M → p E F T N A q M
/-- Collisions of the hash, repeated strings, two messages with one μ, and the simulation by the layer front. -/
def Mirrors : Prop := Always fun _ F T N A q M => ∀ rel, let k : ℝ := q + 2 ^ 15 * (M + 2)
  forging F T N rel A ≤ Adaptive.advCollision F T N A + 1 / 2 ^ 257 + k * (k - 1) / 2 / 2 ^ 512 +
    (Wide.early F T N rel).chance ((front F T N).run A)
/-- The last message comes no later than a release. -/
def Later : Prop := ∀ (E : Evaluator) (F : Primitives E) T N A, Adaptive.forge F T N .answered A ≤ forgeUnreleased F T N A
/-- The oracle calls and the other calls below front. -/
def Fronted : Prop := Always fun _ F T N A q M =>
  (∀ i, Law.Calls Wide.Call.isOra ((front F T N).run A i) (q + 2 ^ 14 * M + 3)) ∧ Sends Wide.Call.isOra ((front F T N).run A) (2 ^ 21 * M)
/-- The weight of the calls below imitate, for a caller with q oracle calls and m other calls. -/
def Imitated : Prop := ∀ (E : Evaluator) (F : Primitives E) n N (B : Wide.Caller E) q m d s g, (∀ i, Law.Calls Wide.Call.isOra (B i) q) →
  Sends Wide.Call.isOra B m → ∀ i, Proof.Whole.Costs (Sums.Call.rate d s g) ((Wide.imitate F n N).run B i) (max d s * q + (40 * d + 260 * s + 3 * g) * m + 3 * d)
/-- No layer lets a signature with more than 55 hints through. -/
def Hinted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N A i, Leaves Key.Hinted (Adaptive.central F T N A i)
/-- All hops of the plan. -/
structure Hops : Prop where
  (mirrors : Mirrors) (fronted : Fronted) (imitated : Imitated) (hinted : Hinted) (keys : Wide.Keys) (gates : Wide.Gates)
  (seals : Wide.Seals) (waits : Wide.Waits) (tosses : Wide.Tosses) (pads : Wide.Pads') (joins : Wide.Joins)
  (smudged : Sums.Smudged) (paid : Sums.Paid) (chain : Signer.Chain)
def Joined : Prop := Hops → Adaptive.Unforgeable ∧ Adaptive.UnforgeableAtRelease
end Graupel.Falls
