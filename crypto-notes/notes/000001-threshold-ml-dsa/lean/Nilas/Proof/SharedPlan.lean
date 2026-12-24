import Nilas.Statement.Scheme
import Nilas.Proof.Plan
/-! # Nilas in the common game: the steps of the proof -/
noncomputable section
namespace Nilas.Shared
open Common ShortLived Classical Function Nilas.Plan
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

/-- Another list, of some run, whose hash the run holds as `h`, if there is one. -/
def rival (L : Committee I.PK) (g : State P I) (h : Dig) : Committee I.PK :=
  @epsilon _ ⟨L⟩ fun L' => L' ≠ L ∧ ∃ ℓ r, g.runs ℓ = some r ∧ r.L = L' ∧ r.h = h
/-- The output's list and another list of a run have one hash. -/
def twin (x : (Rho × Mat) × Output I × State P I) : Code I.PK P.b Prop := do
  let h ← G (.list x.2.1.L)
  let h' ← G (.list (rival P I x.2.1.L x.2.2 h))
  pure (rival P I x.2.1.L x.2.2 h ≠ x.2.1.L ∧ h' = h)
def twins (n : ℕ) (𝒜 : Adversary P I) : ℝ := (lazy Point.law (run P I n 𝒜 >>= twin P I) (fun _ => none) True).toReal

/-- The reduction wins with the whole verifier, or two lists have one hash. -/
def Simulates : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.PK] (n : ℕ)
  (M : Threshold.Model (scheme P I n)) (A : Forger P I n (Claim I n)),
  adv M (short M) A ≤ Verified.chance P I n (toGame M A) + twins P I n (toGame M A)
/-- The rule on collisions bounds two lists with one hash. -/
def Apart : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n qS U w qI : ℕ) (𝒜 : Adversary P I) (v : Gains),
  Given P I qS U w qI 𝒜 → v.Bounds Move.isOracle 𝒜 → twins P I n 𝒜 ≤ v.collide 1 (own P n qS w qI) (1 / 2 ^ 512)
/-- The counts of the reduction. -/
def Counts : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.PK] (n qS U w : ℕ)
  (M : Threshold.Model (scheme P I n)) (A : Forger P I n (Claim I n)), Moved A qS U w →
  Moves P I (toGame M A) qS U w ∧
  (∀ q, (∀ i, (A i).Calls Threshold.Move.isOracle q) → ∀ i, (toGame M A i).Calls Move.isOracle (q + (P.T + 2) * qS)) ∧
  ∀ v : Rules, v.Bounds Threshold.Move.isOracle A → (v.under id ((P.T + 2) * qS)).Bounds Move.isOracle (toGame M A)
end Nilas.Shared
