import Ml87.Nilas.Witness.Tests
import Ml87.Common.Tools.Steady
-- A copy of `Nilas.Witness.Steady` at the constants of ML-DSA-87.
/-! # The controls under the keys and verifier of ML-DSA

The controls ask that no run of the identity signer gives up (`Sure`). ML-DSA-87 with a cap on its passes, the scheme of the bounds at the rows, does not meet this premise. The same keys and
verifier meet it with a signer that answers on the nonce 0 at the cap, which shows the key, and `Nilas.bound` speaks of this scheme. -/
noncomputable section
namespace Nilas.Witness
open Common Common.Steady

/-- For each cap `L` on the passes: `stock L` is no instance of the controls; `steady L` meets their premises and the premise of `Nilas.bound` on identity keys; and it is forged at most as often as
`stock L`, beside the chance that this signer gives up, which no claim bounds. -/
def SteadyKeys : Prop := (∀ L, ¬ Sure (stock L) ∧ Sure (steady .rom L) ∧ @Usable (steady .rom L) ⟨tooLong⟩ ∧ Bounded (steady .rom L) (2 * L + 6)) ∧ Binds .rom

theorem steadyKeys : SteadyKeys := by
  have one (x : Bytes) : (World.rom.hash x).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
  have e (H : Bytes → Out) (x : Bytes) : fixed (V := World.rom.R) H (World.rom.hash x) = .pure (H x) := rfl
  refine ⟨fun L => ?_, binds _⟩
  have sure : Sure (steady .rom L) := fun H k hk m o ho =>
    let ⟨σ, h, p⟩ := signs (W := .rom) (e H) L k hk m o ho
    ⟨σ, h, (Steady.fixed_accepts (e H) ..).trans (congrArg PMF.pure (eq_true p))⟩
  refine ⟨fun h => ?_, sure, ⟨sure, fun k m => ?_⟩, fun _ _ => trivial, fun k m => ?_, fun k m s => (Prog.Calls.accepts one 75 _ m s).mono (by omega)⟩
  · obtain ⟨k, hk⟩ := PMF.support_nonempty (fixed (fun _ _ => 0) (stock L).keygen)
    obtain ⟨σ, n, -⟩ := h _ k hk [] none (givesUp (W := .rom) (e _) L k hk [])
    exact nomatch n
  · have long : ¬ size (centred tooLong.z) < 524288 - 120 := fun h =>
      absurd ((size_lt_iff (by norm_num)).1 h 0) (by simp only [tooLong, centred]; decide)
    exact fun _ _ _ _ h => long h.1.1
  · have zero : (onZero .rom k.1 k.2 m).Calls (fun _ => true) 4 :=
      Prog.Calls.bind_le (Prog.Calls.digest one _ m) (fun mu => Prog.Calls.bind_le (b := 0)
        (Prog.Calls.challengeOf one mu 0) (fun _ => trivial) (le_refl (2 * 1 + 0))) (by norm_num)
    refine Prog.Calls.bind_le (b := 4) (Prog.Calls.sign one 75 L k.1 k.2 m) (fun r => ?_) (by omega)
    cases r with
    | some σ => trivial
    | none => exact Prog.Calls.map zero
end Nilas.Witness
