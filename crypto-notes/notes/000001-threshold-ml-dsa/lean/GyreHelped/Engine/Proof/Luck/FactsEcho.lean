import GyreHelped.Engine.Proof.Basic
import GyreHelped.Engine.Statement.Hides
/-! # One view up to each passed echo

In a reached state, if an honest helper passed an echo after the view `W`, every honest helper of the batch made that echo on
`W`, and so every honest helper's view extends `W` (`Hide.EchoBound`), for each signing batch and each run's key
generation. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Function Common

variable {p : Setup} {L : Layer.LockField}

theorem member_view_of {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L}
    (hB : Basic expandA sl ω s) {rid : Rid p} {j : Fin p.M} {W : List (Input p.κ)} (h : (j, Said.echo rid W) ∈ s.said) :
    W <+: ((s.member rid j).map (·.view)).getD [] := by
  obtain ⟨-, y, hy, hW, -⟩ := hB.said _ _ h
  rw [Option.mem_def] at hy
  rw [hy]; exact hW

theorem key_view_of {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L}
    (hB : Basic expandA sl ω s) {r : Run p} {j : Fin p.M} {W : List (Input 1)} (h : (j, Said.keyEcho r W) ∈ s.said) :
    W <+: ((s.keyProc (.inl j) r).map (·.view)).getD [] := by
  obtain ⟨-, y, hy, hW, -⟩ := hB.said _ _ h
  rw [Option.mem_def] at hy
  rw [hy]; exact hW

/-- **Echoes bind one view**, for the members of a signing batch in a reached state. -/
theorem echoBound_sign {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L}
    (hB : Basic expandA sl ω s) (rid : Rid p) :
    Hide.EchoBound p.Ch (fun j => ((s.member rid j).map (·.view)).getD []) := by
  intro j hj j' hj' W hW
  simp only at hW ⊢
  cases hx : s.member rid j with
  | none => rw [hx] at hW; simp at hW
  | some x =>
    rw [hx] at hW
    exact member_view_of hB (hB.echoed rid j x W hx hW j' hj')

/-- **Echoes bind one view**, for the helpers' processes of a run's key generation in a reached state. -/
theorem echoBound_key {expandA : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {s : State p L}
    (hB : Basic expandA sl ω s) (r : Run p) :
    Hide.EchoBound p.Ch (fun j => ((s.keyProc (.inl j) r).map (·.view)).getD []) := by
  intro j hj j' hj' W hW
  simp only at hW ⊢
  cases hx : s.keyProc (.inl j) r with
  | none => rw [hx] at hW; simp at hW
  | some x =>
    rw [hx] at hW
    exact key_view_of hB (hB.keyEchoed r j x W hx hW j' hj')
end GyreHelped.Engine.Luck
