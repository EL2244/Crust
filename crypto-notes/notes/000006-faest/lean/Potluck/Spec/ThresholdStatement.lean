import Potluck.Spec.ThresholdReduction
import Faest.Spec.Instances
/-! # The threshold protocol is as secure as FAEST′ with presignatures

These propositions are proved in `Potluck/Threshold/Main.lean`. They hold for every fixed function `H` in the place of
the hashes of FAEST′, so nothing that the box evaluates is idealised. (The signers' PRF is a random oracle inside the
game.) They need no hypothesis on the CRT tables. -/
namespace Faest

/-- Collision resistance of `H₂⁰`. -/
def Ctx.collisionGame (C : Ctx) (B : Prog C.O (Bits × Bits)) : Prog C.O Bool := do
  let (x, y) ← B
  let hx ← C.hash .H20 x (2 * C.P.lam)
  let hy ← C.hash .H20 y (2 * C.P.lam)
  pure (x != y && hx == hy)

/-- Three chances to pass the key check with a wrong key in each presigning attempt, one to forge a MAC in each call
of Round 2, and one to guess a seed or a pair's key in each PRF query. -/
def Group.epsThreshold (G : Group) (q : Group.Budget) : Rat :=
  (3 * q.presign + q.round2 : Nat) / 2 ^ G.C.P.lam + (q.prf : Rat) / 2 ^ (2 * G.C.P.lam)

/-- The reduction hashes the message of each call of Round 1 or Round 2. -/
def Group.qReduction (q : Group.Budget) (tag : Tag) : Nat :=
  q.hash tag + if tag = .H20 then q.round1 + q.round2 else 0

/-- Quantify over parameter sets, tables, `f < t`, `n < 2^λ`, signers with or without records, and bounded forgers. -/
def ForAllGroups (P : (G : Group) → G.Forger → Group.Budget → Prop) : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool) (n t f : Nat) (records : Bool), f < t → n < 2 ^ s.params.lam →
    let G : Group := ⟨faest s T skWithX, n, t, f, records⟩
    ∀ A q, G.Bounded A q → P G A q

/-- Existential and strong unforgeability, under adaptive corruption. -/
def ThresholdToPre : Prop := ForAllGroups fun G A q =>
  ∀ (H : Query → G.C.Ans) (strong : Bool),
    probWith H (G.game strong A) ≤ probWith H (G.C.preGame strong (G.reduction A))
      + probWith H (G.C.collisionGame (G.collisionFinder A)) + G.epsThreshold q

def ThresholdResources : Prop := ForAllGroups fun G A q =>
  G.C.PreBounded (G.reduction A) (Group.qReduction q) q.sign q.presign ∧
  (G.collisionFinder A).AtMost (fun x : Query => x.tag = .H20) (Group.qReduction q .H20 + q.sign + 1)

end Faest
