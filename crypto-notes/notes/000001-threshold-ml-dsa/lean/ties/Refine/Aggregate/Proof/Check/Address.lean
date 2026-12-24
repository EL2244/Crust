import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Statement.Rounds
import Refine.Aggregate.Proof.Std
import Rust.AggregateVerify.Funs.Header
open aggregate_verify.header aggregate_verify.register

namespace Refine.Aggregate.Address
open Aeneas Aeneas.Std Result aggregate_verify

theorem module_spare : MODULE_SPARE = ok 64#usize := by
  have : MODULE_SPARE ⦃ r => r = 64#usize ⦄ := by
    unfold MODULE_SPARE DIGITS matrix.WIDTH matrix.RANK
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have e : d = 54#usize := by scalar_tac
    subst e
    have h : (if (54#usize).val ≤ 1 then 1 else 2 ^ (Nat.log2 ((54#usize).val - 1) + 1)) = 64 := by
      show (if 54 ≤ 1 then 1 else 2 ^ (Nat.log2 (54 - 1) + 1)) = 64
      decide
    refine WP.spec_mono (core.num.Usize.next_power_of_two_spec _ (by rw [h]; scalar_tac)) fun r hr => ?_
    rw [h] at hr
    scalar_tac
  obtain ⟨r, e, rfl⟩ := WP.spec_imp_exists this
  exact e

@[simp] theorem spare_each : Version.spare .Ring = ok 16#usize := by
  simp [Version.spare, RING_SPARE]

@[simp] theorem spare_module : Version.spare .Module = ok 64#usize := by
  simp [Version.spare, module_spare]

@[simp] theorem wide_each : Version.wide .Ring = ok true := rfl
@[simp] theorem wide_module : Version.wide .Module = ok true := rfl

end Refine.Aggregate.Address
