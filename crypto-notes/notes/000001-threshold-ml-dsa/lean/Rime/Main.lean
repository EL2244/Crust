import Rime.Proof.Top
import Rime.Statement.Further
import Rime.Proof.Game.All
import Rime.Proof.Closed.All
import Rime.Proof.Bound.Base
import Rime.Proof.ExpandA.Top
import Rime.Proof.HashBytes.Top
import Rime.Proof.Flags.All
import Rime.Proof.Wanted.All
import Rime.Proof.Adaptive.All
import Rime.Proof.Adaptive.Lift
import Rime.Proof.OtherGroups.Top
import Rime.Proof.Identity.Game.All
import Rime.Proof.Identity.Game.AwayAll
import Rime.Proof.Identity.Game.ShakeAll
import Rime.BoundSessions.Proof.StatementTop
import Rime.Proof.FewerAttempts.Top
import Rime.OpenForm.Proof.Host
import Rime.OpenForm.Proof.Numbers
import Rime.OpenForm.Proof.Solvers
import Rime.Reasons.Proof.StatementTop
import Rime.Reasons.Proof.Flags.All
import Rime.Reasons.Proof.Wanted.All
import Rime.Reasons.Proof.Adaptive.All
import Rime.Reasons.Proof.Shake.All
import Rime.Reasons.Proof.Streams
import Rime.Witness.Premises
import Rime.Witness.Idle
/-! # Rime: the top theorems -/
namespace Rime
theorem unforgeable : Claim :=
  ⟨numbers_of Model.Identity.claims.2.2.2.2.2.2.2.1, named_of Model.Closed.claims.1, figures_of Model.Closed.claims.2,
    classical_of Model.Identity.claims.2.2.2.2.1, quantum_of Model.Identity.claims.2.2.2.2.2.1,
    ⟨mlweAt_eq, selfTarget_eq, forge_le, cca_eq, prf_eq, fun _ _ => rfl,
      fun _ _ _ _ _ _ _ _ _ => (kem_late _ _ _ _ _ _ _).trans (cca_eq _ _)⟩,
    Model.claims.2.2.2.2.2.1, Model.claims.2.2.2.2.2.2, Wide.claims.2.2.2.2.2.2, Wide.claims.2.2.2.2.2.1, End.faces.2.2.1,
    Model.Identity.claims.2.2.2.2.2.2.2.2, lateRows⟩
theorem allFaces : AllFaces := Model.claims
theorem strong : Strong := ⟨Bound.claims, Wide.claims, Whole.claims⟩
theorem quantumNumber : QuantumNumber := ⟨Bound.all.2.2.2.2.1, End.faces.2.2.2.2.2.1.1, Bound.searched⟩
theorem keyOnlyEnd : KeyOnlyEnd := End.faces
theorem acceptBitsFirst : AcceptBitsFirst := ⟨Model.Flags.claims, Model.closed_forms.1⟩
theorem wantedAttempts : WantedAttempts := ⟨Model.Wanted.claims, Model.closed_forms.2⟩
theorem fewerAttempts : FewerAttempts := Fewer.claims
theorem adaptive : Adaptive := ⟨Model.Adaptive.claims, Model.Adaptive.Lifting.claims⟩
theorem hedgedIdentity : HedgedIdentity :=
  ⟨Model.Identity.claims, Model.Identity.more, Model.OtherGroups.Identity.claims, Shake.Identity.claims⟩
theorem identityStep : IdentityStep := Model.Identity.keys
theorem identityAsCode : IdentityAsCode :=
  ⟨Shake.more.1, Shake.more.2.1, Shake.more.2.2.2.1, Shake.more.2.2.2.2.1, Shake.more.2.2.2.2.2.1⟩
theorem otherGroups : OtherGroups := Model.OtherGroups.claims
theorem callCounts : CallCounts := ⟨Costs.all', Costs.decapsLate⟩
theorem boundSessions : WithBoundSessions :=
  ⟨BoundSessions.unforgeable, BoundSessions.Model.claims, BoundSessions.Model.Flags.claims,
    ⟨BoundSessions.Model.Identity.all, BoundSessions.Model.Identity.flagsClosed⟩, BoundSessions.claims⟩
theorem withReasons : WithReasons :=
  ⟨Reasons.unforgeable, Reasons.claims, Reasons.Flags.claims, Reasons.Wanted.claims, Reasons.Adaptive.claims, Shake.Reasons.claims,
    Reasons.furtherSolvers⟩
theorem smoothing : Smoothing := ⟨Constants.shared, Constants.holdsMasked, Constants.holdsOpen⟩
theorem openFormForgery : OpenFormForgery :=
  ⟨Tie.OpenTie.Outer.claims, Tie.OpenTie.Outer.numbers, Tie.OpenTie.Outer.figures, OpenForm.host,
    ⟨unforgeable.2.2.2.2.2.1, Tie.OpenTie.Outer.Num.msis_eq⟩, Tie.OpenTie.Outer.solvers⟩
theorem noFraming : NoFraming := OpenForm.Blame.claims
theorem premisesMet : Witness.PremisesMet := Witness.premisesMet
theorem idleForger : Witness.IdleForger := Witness.idleForger
theorem idleBound : Witness.IdleBound := Witness.idleBound
end Rime
