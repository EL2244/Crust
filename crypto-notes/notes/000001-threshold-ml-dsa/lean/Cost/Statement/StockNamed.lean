import Cost.Statement.Stock
/-! # The counted programs are the written reductions

`StockFromLattices` says that short and fast programs exist and carry the bound. This form says which: around each forger they have the
advantages of the reductions that `Common.Ladder` writes out, no more and no less. -/
noncomputable section
namespace Cost.Ladder
open Classical Common Common.Ladder
/-- **Three programs play the written reductions** for ML-DSA-65 on ideal draws, within the length and steps of `StockFromLattices`. -/
def StockNamed : Prop := ∀ L < 2 ^ 32, ∃ M₁ M₂ M₃ : Reduction, M₁.size ≤ 2 ^ 17 ∧ M₂.size ≤ 2 ^ 17 ∧ M₃.size ≤ 2 ^ 17 ∧
  ∀ (O : Oracles) (ν : (z : O.Z) → PMF (O.V z)) (qs w : ℕ) (B : Chosen (V := O.V)), Sends Sum.isLeft B qs → O.Short B w →
    let W := World.romWith ν; let T := O.steps L qs w; let F := toKeyOnly ν L B
    O.RunsProgrammed Instance Prop M₁ B qs T ∧ O.RunsProgrammed Instance World.Target M₂ B qs T ∧
    O.RunsProgrammed (Rho × Mat) (Vec 5 Fq × Vec 6 Fq) M₃ B qs T ∧
    W.mlwe65 (fun a t => O.runProgrammed _ Prop M₁ B (a, t)) = W.mlwe65 (toMlwe W true 55 F) ∧
    W.stmsis65 (fun a t => O.runProgrammed _ _ M₂ B (a, t)) = W.stmsis65 (toStmsis W true F) ∧
    W.msis65 (O.runProgrammed _ _ M₃ B) = W.msis65 (toMsisStrong ν Stock.key L B)
/-- The same for key-only forgery, in each world on these oracles and at each distribution of keys. -/
def KeyOnlyNamed : Prop := ∀ (full : Bool) (ω : ℕ), ω ≤ 1536 → ∃ M₁ M₂ : Reduction, M₁.size ≤ 2 ^ 15 ∧ M₂.size ≤ 2 ^ 15 ∧
  ∀ (O : Oracles) env matrix (B : KeyOnly (O.world env matrix)) w, O.Brief B w →
    let W := O.world env matrix; let T := 2 ^ 29 + 2 ^ 7 * w + 4 * O.toll (w + 2 ^ 14)
    O.Runs Instance Prop M₁ B T ∧ O.Runs Instance World.Target M₂ B T ∧
    (∀ χ, W.mlwe χ (fun a t => O.run Prop M₁ B (a, t)) = W.mlwe χ (toMlwe W full ω B)) ∧
    W.stmsis65 (fun a t => O.run _ M₂ B (a, t)) = W.stmsis65 (toStmsis W full B)
end Cost.Ladder
