import Freshet.Dealing.Witness.Coordinator
import Common.Threshold.Proof.Mldsa
import Common.Tools.Encoding
/-! # The identity schemes of the controls

The scheme `preimage` is correct, never gives up and rejects the empty signature. ML-DSA-65 on ideal draws is correct and
rejects a signature whose commitment hash is empty. -/
noncomputable section
namespace Freshet.Dealing.Witness.Coordinator
open Common ShortLived Classical Finset Function

theorem preimage_correct : Correct preimage := by
  intro H k hk m s hs
  obtain ⟨x, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hk
  obtain rfl := Option.some.inj ((PMF.mem_support_pure_iff _ _).1 hs)
  exact congrArg PMF.pure (eq_self (take 32 (H (List.ofFn x))))
theorem preimage_answers : Answers preimage := fun _ _ _ h => by
  have := (PMF.mem_support_pure_iff _ _).1 h
  cases this
theorem preimage_rejects : Rejects preimage (none : Option (Fin 32 → Fin 256)) := fun _ _ _ => rfl

theorem mldsa_correct : Correct (World.rom.mldsa false Stock.key 1000 55) := by
  intro H k hk m s hs
  obtain ⟨a, -, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
  obtain ⟨x, hx, hk⟩ := (PMF.mem_support_bind_iff _ _ _).1 hk
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hk
  exact Threshold.Witness.mldsa_correct false 1000 H m a x hx s hs
theorem mldsa_rejects : Rejects (World.rom.mldsa false Stock.key 1000 55) (⟨[], 0, fun _ => false⟩ : Sig) := by
  intro H pk m
  show fixed H (accepts (call (R := fun _ : Bytes => Out)) 55 (PK.of pk.1 pk.2) m ⟨[], 0, fun _ => false⟩) = _
  unfold accepts
  rw [ShortLived.Witness.fixed_bind, Threshold.Witness.verify_call, verify_fixed, ShortLived.Witness.fixed_pure,
    PMF.pure_bind, ShortLived.Witness.fixed_pure]
  refine congrArg PMF.pure (eq_false fun h => ?_)
  have := congrArg List.length h.1.2
  rw [length_take48] at this
  simp at this
end Freshet.Dealing.Witness.Coordinator
