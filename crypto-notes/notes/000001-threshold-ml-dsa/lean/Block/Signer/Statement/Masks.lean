import Moulin.IdealSigner.Statement.Masks
import Block.Signer.Statement.Box
/-! # The wide masks from the parties' sampler

The written functionality draws the wide masks of a share conversion from the chain of 13 weights, and `Statement/Box` draws exact Gaussians. -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical
open IdealSigner (Oracle Output Fresh sampled)
variable (D : KeySet) (R : Rule) (C : Caps)

/-- The signer's answers with masks from the sampler. -/
def answerSampled (s : Pair) : (x : Call) → State → Prog Oracle Oracle.Answer (x.Reply × State)
  | .mask n sid, σ => if σ.Starts C n then do
      pure (some (s.1 - (← sample (sampled _))), { σ with runs := σ.runs ++ [(n, ⟨sid, none, false⟩)] })
    else pure (none, σ)
  | .sums n, σ => match σ.runs.lookup n with
    | some ⟨sid, some sd, false⟩ => do
      let g ← call (Oracle.weights sid sd)
      pure (some (weigh g s.1 + (← sample (sampled _))), σ.setRun n ⟨sid, some sd, true⟩)
    | _ => pure (none, σ)
  | x, σ => answer D R C s x σ
def gameSampled (new : Fresh) : Game Unit Call.Reply Output :=
  Game.on Oracle.law ((fun s => ((), s, State.empty)) <$> sample Stock.key)
    (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> answerSampled D R C σ.1 x σ.2) fun o σ => wins (call <| Oracle.hash ·) new o σ.2
def lateSampled (new : Fresh) : Game Unit Call.Reply Output :=
  Game.on Oracle.law ((fun s => ((), s, State.empty, Book.empty)) <$> sample Stock.key)
    (fun x σ => (fun y => (y.1, σ.1, y.2, σ.2.2.note y.2.log.head? x y.1)) <$> answerSampled D R C σ.1 x σ.2.1)
    fun o σ => wins (call <| Oracle.hash ·) new o { σ.2.1 with log := σ.2.2.released }
/-- **The sampler** costs a factor `exp(2^-88)` for each share conversion, in both games and against every adversary. -/
def Masks : Prop := ∀ D R C new A, let k := Real.exp ((1 + Caps.resharings C) / 2 ^ 88)
  (gameSampled D R C new).chance A ≤ k * (game D R C new).chance A ∧ (lateSampled D R C new).chance A ≤ k * (lateGame D R C new).chance A
end BlockSigner
