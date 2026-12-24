import Moulin.Proof.Signer.U.GEndCalls
import Moulin.Proof.Signer.U.GEndTurn
import Moulin.Proof.Signer.U.GEndUnpad
noncomputable section
namespace Moulin.Proof.FirmUp.End
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Box.KeepWave
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {t : Trio G}

theorem keeps (F : t.1.Facts O) (I : Inv t) (x : Call G) : ∀ r ∈ (fixed O (bothU x t)).support, Inv r.2 := by
  unfold bothU
  cases x with
  | ora z => exact play_step F I (.ora z) fun _ e => e
  | toss ρ v => exact play_step F I (.toss ρ v) fun _ e => e
  | look => exact play_step F I .look fun _ e => e
  | relay r j L => exact play_step F I (.relay r j L) fun _ e => e
  | keygen N => exact make_step F I N
  | batch P key nb x => exact batch_step F I P key nb x
  | reshare P key N => exact hand_step F I P key N
  | net r j x => exact net_step F I r j x
  | turn c x => exact turn_step F I c x
  | unpad c =>
    show ∀ r ∈ (fixed O (lifted (x := .unpad c) t (match t.1.1.s.led c with
      | some (u, a) => if (t.1.1.s.unpad u c a).isSome then do (← t.1.1.aim u c a).play (.unpad c) else pure (none, t.1.1)
      | none => t.1.1.play (.unpad c)))).support, Inv r.2
    cases hl : t.1.1.s.led c with
    | none => exact play_step F I (.unpad c) fun _ e => e
    | some p =>
      obtain ⟨u, a⟩ := p
      dsimp only
      split_ifs with hu
      · exact unpad_led_step F I hl hu
      · exact step_of (f := fun _ => False) I (.unpad c) (Yields.pure ⟨keeps_same F rfl rfl rfl, fun _ _ _ _ e => e.elim⟩)
          (Tells.pure _)

theorem inv_init (G : Setup) : Inv (Trio.init : Trio G) := by
  refine ⟨fun κ no i m aw sh w e => ?_, fun κ no i z e => ?_, fun c u a i h _ => ?_⟩
  · exact (List.not_mem_nil e).elim
  · exact (List.not_mem_nil e).elim
  · obtain ⟨hw, -, -⟩ := led_iff.1 h
    simp [Trio.init, Duo.init, Sim.init, State.init] at hw
end Moulin.Proof.FirmUp.End
