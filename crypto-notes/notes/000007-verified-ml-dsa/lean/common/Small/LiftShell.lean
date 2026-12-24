import Small.LiftRun
import Small.TopVoid
/-! An admissible shell exists. -/
namespace MlDsa.Processor
open Lang
theorem shell_exists {ε : Type} (B : Binary ε) (code : ε → Proc) (hT : B.T = Machine.x64 ∨ B.T = Machine.a64) (hb : ∀ b ∈ B.I.bytes, b < 256)
    (hI : B.I.bytes.length < 2 ^ 32 ∧ B.I.stack < 2 ^ 32 ∧ ∀ e, (B.entry e).1 < 2 ^ 33 ∧ (B.entry e).2 < 2 ^ 32)
    (h4 : ∀ e, (code e).head.params.map (·.size.isSome) ∈ [[false, false, false, true], [false, false, false, false]]) :
    ∃ H : Shell ε, H.Ok B code :=
  hT.elim (fun t => Small.Bridge.Lift.shell (.inl ⟨rfl, rfl⟩) t (fun e => (hI.2.2 e).1)
      (Small.shell_exists _ code (.inl rfl) hb ⟨hI.1, hI.2.1, fun e => (hI.2.2 e).2⟩ h4))
    fun t => Small.Bridge.Lift.shell (.inr ⟨rfl, rfl⟩) t (fun e => (hI.2.2 e).1)
      (Small.shell_exists _ code (.inr rfl) hb ⟨hI.1, hI.2.1, fun e => (hI.2.2 e).2⟩ h4)
end MlDsa.Processor
