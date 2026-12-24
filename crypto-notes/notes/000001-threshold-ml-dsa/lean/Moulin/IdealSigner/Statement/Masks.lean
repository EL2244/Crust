import Moulin.IdealSigner.Statement.Box
/-! # The wide masks from the parties' sampler

The honest party draws the 1,301 wide masks of a share conversion from a table sampler, whose distribution can exceed the
discrete Gaussian by a small factor at each point. -/
noncomputable section
namespace Moulin.IdealSigner
open Common Classical

/-- Masks from the chain of 13 weights. -/
def sampled (n : ℕ) : PMF (Fin n → ℤ) := each n fun _ => Sampler.wide (13, 0)
/-- The signer's answers with these masks. -/
def answerSampled (C : Caps) (s : Pair) : (x : Call) → State → Prog Oracle Oracle.Answer (x.Reply × State)
  | .mask n sid, σ => if σ.Starts C n then do
      pure (some (s.1 - (← sample (sampled _))), { σ with runs := σ.runs ++ [(n, ⟨sid, none, false⟩)] })
    else pure (none, σ)
  | .sums n, σ => match σ.runs.lookup n with
    | some ⟨sid, some sd, false⟩ => do
      let g ← call (Oracle.weights sid sd)
      pure (some (weigh g s.1 + (← sample (sampled _))), σ.setRun n ⟨sid, some sd, true⟩)
    | _ => pure (none, σ)
  | x, σ => answer C s x σ
def gameSampled (C : Caps) (new : Fresh) : Game Unit Call.Reply Output :=
  Game.on Oracle.law ((fun s => ((), s, State.empty)) <$> sample Stock.key)
    (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> answerSampled C σ.1 x σ.2) fun o σ => wins (call <| Oracle.hash ·) new o σ.2
/-- The sampler costs a factor `exp(2^-88)` for each share conversion, against every adversary. -/
def Masks : Prop := ∀ C new A, (gameSampled C new).chance A ≤ Real.exp ((1 + C.resharings) / 2 ^ 88) * (game C new).chance A
end Moulin.IdealSigner
