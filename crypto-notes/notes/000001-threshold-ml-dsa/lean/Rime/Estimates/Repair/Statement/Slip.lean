import Rime.Estimates.Repair.Proof.Statement.Small
/-! # Keys from seeds and repair: the term slip

The solver of slip gets the seed of the key, so slip is a statistical term and no hardness assumption. It is at most
the rate at which an honest ciphertext fails to decapsulate, plus the length of the solver's list times the largest
chance of one ciphertext. No claim bounds these two numbers for ML-KEM-1024. -/
noncomputable section
namespace Rime.Estimates.Repair.Slip
open Classical Shared.Games Common
/-- The chance, over the seed of the key and the coins, that an honest ciphertext does not decapsulate to its key. -/
def fails (K : Kem) : ℝ := odds do
  let x ← sample (unif Dig); let c := K.enc (K.gen x).1 (← sample (unif Key))
  pure (decide (K.dec (K.gen x).2 c.1 ≠ c.2))
/-- Under each key, each ciphertext has a chance of at most γ over the coins. -/
def Spread (K : Kem) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ ∀ x ct, (unif Key).toOuterMeasure {m | (K.enc (K.gen x).1 m).1 = ct} ≤ .ofReal γ
/-- The bound for each solver whose lists have at most n entries. -/
def Split : Prop := ∀ (K : Kem) (S : Dig → Closed (List K.CT)) (n : ℕ) γ, Spread K γ →
  (∀ x, ∀ l ∈ (fixed (fun _ => ()) (S x)).support, l.length ≤ n) → slip K S ≤ fails K + n * γ
variable [M : Caps]
/-- The bound for the solvers that the claims name. Their lists have at most N entries for each restore and one for each
helper's message under the key. Within the caps on repair, a failure rate of 2^-103 and a spread of 2^-131 give
2^-102, which meets the premise of the number against quantum adversaries at each δ. -/
def Named : Prop := Bound.EachFlags fun ρ W _ _ _ => ∀ c i j (A : Attacker (Masked.signer ρ W)) γ, Spread W.kem γ →
  let x := slip W.kem ((toSlip W.kem _ _ M.keys M.perKey i j).run ((Moves.toLasting (Masked.signer ρ W) c).run A))
  x ≤ fails W.kem + (ρ.n * M.restores + M.perKey : ℕ) * γ ∧ (Bound.Moved → fails W.kem ≤ 1 / 2 ^ 103 → γ ≤ 1 / 2 ^ 131 → x ≤ 1 / 2 ^ 102)
omit M in
/-- A toy scheme never fails and has the spread 2^-256. Each term is needed: slip is 1 for a scheme with one ciphertext
that never fails, and for a scheme with that spread that always fails. -/
def Met : Prop := (∃ K, fails K = 0 ∧ Spread K (1 / 2 ^ 256)) ∧
  (∃ K, fails K = 0 ∧ ∃ ct, slip K (fun _ => pure [ct]) = 1) ∧
  ∃ K, Spread K (1 / 2 ^ 256) ∧ slip K (fun _ => pure []) = 1
/-- The split, its form at the named solvers, and the witnesses. -/
def Claims : Prop := Split ∧ Named ∧ Met
end Rime.Estimates.Repair.Slip
