import Graupel.Moves.Proof.StorePlan
import Graupel.Moves.Proof.WidePlan
/-! # Across resharing under adaptive corruption: the simulation, the counts and the join -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Graupel.Falls Graupel.Proof
open Common (Sends)
open Graupel.Adaptive.After (Drift Right Chain rate)

/-- The layer front over the real steps on single attempts simulates the players over the hidden stores. -/
def Mirrors : Prop := Always fun S _ L _ F A _ _ _ => ∀ rel,
  (good F).chance ((checked F S rel).run A) ≤ Gates.real.chance ((Wide.gated L S F.base rel).run ((front F S).run A))
/-- The count in the clear costs ε more. -/
def Cleared : Prop := ∀ S (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) A ε, 0 ≤ ε → Right S E ε →
  forgeBy F S Tamper.Release.Clear A ≤ forgeBy F S Tamper.Release.Opens A + ε
/-- The calls below front that answer oracle calls, and the others. -/
def Fronted : Prop := Always fun S _ _ _ F A q M _ => (∀ i, Law.Calls (Wide.isOra S) ((front F S).run A i) (q + 2 ^ 16 * M + 3)) ∧
  Sends (Wide.isOra S) ((front F S).run A) (2 ^ 22 * M)
/-- The weight of the calls below imitate, for a caller with q oracle calls and m other calls. -/
def Imitated : Prop := ∀ S (E : Evaluator) (L : Line) (F : Primitives E) (B : Wide.Asker L S E) q m d s g,
  (∀ i, Law.Calls (Wide.isOra S) (B i) q) → Sends (Wide.isOra S) B m →
  ∀ i, Proof.Whole.Costs (rate (Sums.Call.rate d s g) g) ((Wide.imitate L S F).run B i) (max d s * q + (40 * d + 260 * s + 3 * g) * m + 3 * d)
/-- No layer lets a signature with more than 55 hints through. -/
def Hinted : Prop := ∀ S (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (A : Adversary F S) i, Leaves Key.Hinted (central F A i)
/-- All hops above the ideal signer. -/
structure Hops : Prop where
  (outer : Outer) (played : Played) («until» : Until) (rarely : Rarely) (sound : Sound) (mirrors : Mirrors) (later : Later) (cleared : Cleared)
  (fronted : Fronted) (imitated : Imitated) (paid : Sums.Paid) (hinted : Hinted) (gated : Wide.Gated) (seals : Wide.Seals)
  (waits : Wide.Waits) (tosses : Wide.Tosses) (pads : Wide.Padding) (joins : Wide.Joins) (smudged : Sums.Smudged)
/-- They give the bounds for each source, if the chain below holds and the two terms on the table are not negative. -/
def Joined : Prop := Hops → ∀ S (D : Drift S) table, (∀ rel B, 0 ≤ table rel B) → Chain D table → Bounds D table (Right S)
end Graupel.Reshare.Moves
