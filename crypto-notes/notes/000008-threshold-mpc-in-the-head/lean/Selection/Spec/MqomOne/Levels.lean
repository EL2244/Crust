import Selection.Spec.MqomOne.Ideal
/-! # The values after `simulators:mqom`, for the six sets -/
namespace Selection.MqomOne
open Selection.Mqom

/-- Calls of `Gen` and `Rec`, hidden calls of a session, and `ε₁` with `ν = 4`. -/
def Levels : Prop :=
  let ct := [Params.fast, .short, .shorterCt]
  let ot := [Params.fast, .short, .shorterOt]
  ct.map genCalls = [4288, 4288, 16300] ∧ ot.map genCalls = [4288, 4288, 16300] ∧
  ct.map Mqom.nodeCalls = [26078, 147432, 245740] ∧ ot.map nodeCalls = [26111, 147455, 491519] ∧
  ct.map (fun P => P.tau * (P.ell + 4)) = [204, 180, 160] ∧ ot.map (fun P => P.tau * (depth P + 5)) = [306, 240, 220] ∧
  ∀ qp : Nat, qp ≤ 2 ^ 64 →
    (∀ P ∈ ct, (choose qp 5 / 2 ^ (112 * 4) + qp ^ 2 * (P.tau * (P.ell + 5)) / 2 ^ 240 : Rat) ≤ 1 / 2 ^ 104) ∧
    ∀ P ∈ ot, (choose qp 5 / 2 ^ (104 * 4) + qp ^ 2 * (P.tau * (depth P + 5)) / 2 ^ 232 : Rat) ≤ 1 / 2 ^ 95

end Selection.MqomOne
