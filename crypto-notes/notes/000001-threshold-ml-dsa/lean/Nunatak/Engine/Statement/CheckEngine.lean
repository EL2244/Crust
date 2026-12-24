import Nunatak.Engine.Statement.Batch
import Common.Tools.Same
/-! # The dealer's proof under Fiat-Shamir, as the engine runs it

The dealer proves its dealt bits to the second signer under Fiat-Shamir (`Batch.proveFS`): it draws `ST₁` (its stream with
the first signer), and for each level computes its values, asks for their digest and asks the coin hash for the next point.
What the second signer sees of it is the five levels, the digests, the points and the weights, and, later, the first signer's
final pair of that proof. This file states that all of it can be made without the dealer's secrets: draw uniform values,
read the five levels and `û` from them as `simTwo` does, make the same calls on these levels, and set `ĝ₁` from the test.
The two programs agree under every host (`Prog.Same`), so whatever answers the oracles give and however they depend on the
calls. This is the first case of Lemma 7 with the points made from the levels themselves.

**What is not covered.** The proof toward a corrupt first signer (its mirror, with a term for the salt that the first signer
lacks, is not stated; the engine's proof needs none, since toward a corrupt first signer it uses `HidesFromOne` once the
digests are fresh draws, in `Proof.Toward`), the hiding of the dealt halves themselves (the adder's claims), and more than
one run: `ST₁` is fresh for the one proof here. -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol

section Dealer
variable {F : Field₂} {M : EtaMac}

/-- The calls of the dealer's proof when its five levels are given: the digests, the points and the weights, in the order and
form of `proveFS`. -/
def chainFS (m : Fin 5 → LevelVals F) (salt : B32) (s : Sid) (g0 : B64) :
    Ask F M ((Fin 6 → B64) × (Fin 5 → F.E) × (ℕ → F.E)) := do
  let first ← ask' (.coin s [g0] [])
  let w := first.1; let h := w ⟨0, by norm_num⟩
  let wt : ℕ → F.E := fun j => if hj : j < relCap then w ⟨j, hj⟩ else 0
  let p0 : Fin 5 → F.E := fun _ => 0
  let g1 ← ask' (.digest salt s (.level 0 (m 0)))
  let r1 := (← ask' (.coin s [g0, g1] [h])).2.1; let p1 := update p0 0 r1
  let g2 ← ask' (.digest salt s (.level 1 (m 1)))
  let r2 := (← ask' (.coin s [g0, g1, g2] [h, r1])).2.1; let p2 := update p1 1 r2
  let g3 ← ask' (.digest salt s (.level 2 (m 2)))
  let r3 := (← ask' (.coin s [g0, g1, g2, g3] [h, r1, r2])).2.1; let p3 := update p2 2 r3
  let g4 ← ask' (.digest salt s (.level 3 (m 3)))
  let r4 := (← ask' (.coin s [g0, g1, g2, g3, g4] [h, r1, r2, r3])).2.1; let p4 := update p3 3 r4
  let g5 ← ask' (.digest salt s (.level 4 (m 4)))
  let r5 := (← ask' (.coin s [g0, g1, g2, g3, g4, g5] [h, r1, r2, r3, r4])).2.1
  pure (![g0, g1, g2, g3, g4, g5], update p4 4 r5, wt)

/-- The real program: draw `ST₁`, run `proveFS`, and return its outputs with the first signer's pair on the same draws. -/
def fsReal (pr : List ℕ) (u v l₁ l₂ : ℕ → Adder.Bit) (pv : F.E) (salt : B32) (s : Sid) (g0 : B64) :
    Ask F M (((Fin 5 → LevelVals F) × (Fin 6 → B64) × (Fin 5 → F.E) × (ℕ → F.E)) × FinalPair F) := do
  let st₁ ← sample (unif (Stream F))
  let out ← proveFS pr u v l₁ l₂ st₁ pv salt s g0
  pure (out, Check.Field.pair₁ F pr u l₁ out.2.2.2 st₁ out.2.2.1)

/-- The simulator, which reads the second signer's tables alone: draw 512 uniform values, read the five levels and `û` from
them in the places of Table C3 of specs/nunatak.md, make the calls of `chainFS` on these levels, and set `ĝ₁ = û v̂ - ĝ₂` from the second
signer's pair on them. -/
def fsSim (pr : List ℕ) (v l₂ : ℕ → Adder.Bit) (pv : F.E) (salt : B32) (s : Sid) (g0 : B64) :
    Ask F M (((Fin 5 → LevelVals F) × (Fin 6 → B64) × (Fin 5 → F.E) × (ℕ → F.E)) × FinalPair F) := do
  let R ← sample (unif (Stream F))
  let m : Fin 5 → LevelVals F := fun i p =>
    if (p : ℕ) < Check.count pr.sum i then
      Check.streamOf R (Check.offset pr.sum i + (if (i : ℕ) = 4 then 1 else 0) + p) else 0
  let uh := Check.streamOf R (Check.offset pr.sum 4)
  let c ← chainFS m salt s g0
  let b := Check.Field.pair₂ F pr v l₂ c.2.2 m pv c.2.1
  pure ((m, c.1, c.2.1, c.2.2), (uh, uh * b.1 - b.2))

/-- **The dealer's proof hides, under Fiat-Shamir** (Lemma 7, first case). Let the relations hold, and let the plan of `pr` fit the
nodes, read at most 512 draws of `ST₁` and send at most 128 values a level. Then under every host the real program and
the simulator give the same distribution of the five levels, the digests, the points, the weights and the first signer's
pair. -/
def DealerHides : Prop :=
  ∀ (F : Field₂) (M : EtaMac) (pr : List ℕ), Check.Fits pr.sum → Check.draws pr.sum ≤ 512 →
    (∀ k < 5, Check.count pr.sum k ≤ 128) → ∀ (u v l₁ l₂ : ℕ → Adder.Bit), Check.Holds pr u v l₁ l₂ →
    ∀ (pv : F.E) (salt : B32) (s : Sid) (g0 : B64),
      (fsReal (F := F) (M := M) pr u v l₁ l₂ pv salt s g0).Same (fsSim pr v l₂ pv salt s g0)

end Dealer
end Nunatak.Engine
