import LowerBounds.Reject.Talk.Statement
/-! # A weaker demand on the proof, for a control

`Plain.KeyFree` asks for a simulation of the passing transcript together with the response. The control in
`Witness/Open.lean` asks for the response alone, and then the bounds of `LowerBounds.Reject.Talk` fail. `Weaker` shows
that this demand adds nothing to `KeyFree`, and the control shows that it drops a part. -/
noncomputable section
namespace LowerBounds.Reject.Talk
open Function

/-- For each party in turn, against all the others, the proof simulates its response on a pass, and not the
transcript. -/
def Plain.ResponseKeyFree {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]
    (P : Plain T R n J D Ω Msg) (ε : ℝ) : Prop :=
  P.toSetting.KeyFree (V := Unit) (fun j d x _ k s => P.coins j {ω | ∃ tr, P.Passes d (update x j (s, ω)) tr k}) P.pass ε

/-- **The demand is weaker.** Dropping the transcript from the view cannot raise the error. -/
def Weaker : Prop :=
  ∀ (T R n J : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg] (P : Plain T R n J D Ω Msg)
    (ε : ℝ), P.Ok → P.KeyFree ε → P.ResponseKeyFree ε

end LowerBounds.Reject.Talk
