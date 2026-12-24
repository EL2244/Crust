import Adaptive.Tables.Proof.NamedTop
import Graupel.Moves.Quantum.Proof.WalkPlan
import Graupel.Moves.Quantum.Statement.Weak
/-! # Across resharing, by weak tests: the plan of the step on capsules -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Weak
open Classical Finset Common Common.Threshold Adaptive.Tables Real
open Adaptive.Tables.Box (symbols wadvantage nadvantage reach)
open Walk (prover around)

/-- The advantages do not read the output of the player. -/
def Unread : Prop := ∀ S (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (B : QuantumAdversary F S) n σ rel back pt e b w,
  wadvantage pt (around L kem) (prover F n σ S rel back B) e b w = wadvantage pt (around L kem) (probe F σ n back B) e b w ∧
  ∀ N, nadvantage pt (around L kem) (prover F n σ S rel back B) e b N w = nadvantage pt (around L kem) (probe F σ n back B) e b N w
/-- One walk on each way joins the two games on symbols. -/
def Across : Prop := Each fun S _ L kem F B _ d _ _ n _ => ∀ (σ : Seeded kem) rel (s : ℝ) J X W, 0 < s → 0 ≤ W →
  let A (back : Bool) := prover F n σ S rel back B
  (∀ back, Box.Passes s J fun y => wfound symbols (around L kem) (A back) (tanh y) ≤ X + 4 * exp (2 * y) * W) →
  Near (Box.chance symbols (around L kem) (A false) id) (Box.chance symbols (around L kem) (A true) id) (2 * reach s J d X W)
    (∑ back, wcalls symbols (around L kem) (A back) 1)
/-- The step on capsules, there and back. -/
def Walks : Prop := Each fun S _ _ kem F B q d h _ n _ => ∀ (σ : Seeded kem) rel δ γ s J a a', kem.Fails δ → kem.Spread γ →
  8 * d * q + strings n h < 2 ^ 256 → 0 < s → Priced F σ n B q h s J a a' →
  let N : ℝ := 256 * ∑ r, n r; let A := (checked F S rel).run B.shadow; let r := rate n a' q d h
  let x := reach s J d (a + equal n) (q * r); let e := a + equal n + (√(strings n h * r) + 2 * √(d * q * r)) ^ 2
  0 ≤ x ∧ 0 ≤ e ∧ Near ((level F 2 (Won F true)).chance A) ((level F 3 (Won F false)).chance A) (2 * x) (2 * e + 2 * (slots n * δ + N ^ 2 * γ))
/-- The upper part. -/
def Upper : Prop := Each fun S _ L kem F B q d h M n u => ∀ (σ : Seeded kem) rel δ γ s J a a', kem.Fails δ → kem.Spread γ →
  8 * d * q + strings n h < 2 ^ 256 → M ≤ 2 ^ 200 → 0 < s → Priced F σ n B q h s J a a' →
  0 ≤ beside n u s J a a' q d h ∧ 0 ≤ under n u a a' δ γ q d h M ∧
  ∃ y, 0 ≤ y ∧ forging F S rel B.shadow ≤ advCollision F B.shadow + 1 / 2 ^ 256 +
      (Proof.Mixed.mixed q d h).collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 512) + y ∧
    Near y (Gates.real.chance ((Wide.gated L S F.base rel).run ((front F S).run B.shadow))) (beside n u s J a a' q d h) (under n u a a' δ γ q d h M)
end Graupel.Reshare.Moves.Steady.Weak
