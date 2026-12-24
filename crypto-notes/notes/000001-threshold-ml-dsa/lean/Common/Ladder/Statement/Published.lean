import Common.Ladder.Statement.Stock
import Common.Ladder.Statement.OneOracle
import Common.Seeded
/-! # The chain closed: from a forger to the three published problems -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- **Further oracles change nothing.** A solver may keep them as private tables. -/
def SideOracles : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)), let W := World.romWith ν
  (∀ p : W.Prog Prop, W.Pr p = World.rom.Pr (aside ν p)) ∧
  (∀ χ D, W.mlwe χ D = World.rom.mlwe χ fun a t => aside ν (D a t)) ∧
  (∀ b₁ b₂ B, W.msis b₁ b₂ B = World.rom.msis b₁ b₂ fun a => aside ν (B a)) ∧
  (∀ b₁ b₂ B, W.stmsis b₁ b₂ B = World.rom.stmsis b₁ b₂ fun a t => aside ν (B a t)) ∧
  ∀ (α : Type) (p : W.Prog α) n, p.Calls Sum.isLeft n → (aside ν p).Calls (fun _ => true) n
/-- The forger that is given `t` and shows `B` the high part alone. -/
def highOnly (B : Chosen (V := V)) : Chosen (V := V) := fun k => B (k.1, shown false k.2)
/-- **A forger that sees `t₁` alone** is a case of one that sees `t`. -/
def HiddenLow : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (χ : PMF Pair) (L ω : ℕ) (B : Chosen (V := V)),
  let W := World.romWith ν
  (W.mldsa false χ L ω).euf W.env B = (W.mldsa true χ L ω).euf W.env (highOnly B) ∧
  (W.mldsa false χ L ω).suf W.env B = (W.mldsa true χ L ω).suf W.env (highOnly B)
/-- The price of the form with one oracle, for a solver with `n` calls of the hash. -/
def oracleLoss (n : ℕ) : ℝ := (n + 2) ^ 2 / 2 ^ 384 + (n + 3) / 2 ^ 400
/-- **ML-DSA-65 on ideal draws from the published problems:** MLWE and MSIS on a uniform matrix, and SelfTargetMSIS with
one oracle onto the challenges. The collision term on the 48 bytes of `c~` rules the loss. It is `2^-128` at `2^128` calls, and
reaches 1 at `2^192`, the level that ML-DSA-65 claims. -/
def StockFromPublished : Prop := (∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (L qh qs : ℕ) (B : Chosen (V := V)),
  B.Counts qh qs → let W := World.romWith ν; let F := toKeyOnly ν L B
  let core := World.rom.mlwe65 (fun a t => aside ν (toMlwe W true 55 F a t)) +
    stmsisPublished (toOne fun a t => aside ν (toStmsis W true F a t)) + stockLoss L qh qs + oracleLoss (qh + (L + 2) * qs + 3)
  W.euf65 true L B ≤ core ∧
  W.suf65 true L B ≤ core + World.rom.msisPublished fun a => aside ν (toMsisStrong ν Stock.key L B a)) ∧
  oracleLoss (2 ^ 128 + 1002 * 2 ^ 64 + 3) ≤ 1 / 2 ^ 127
end Common.Ladder
