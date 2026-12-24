import Proof.Common.Logged
import Proof.Model.X86.Execute

/-!
# The events of an x86-64 step

A step of the model only adds events.
-/

namespace FrodoAsm.X86

/-- An operation only adds events. -/
theorem wide_operation.step_grows (p : wide_operation) (v : wide_state) : v.ev <:+ (p.step v).ev := by
  cases p <;>
    first | exact List.suffix_refl _ | exact List.suffix_cons _ _ | exact List.suffix_append _ _

theorem x86_grows {t u : X86State} (h : x86 t u) : t.events <:+ u.events := by
  obtain ⟨l, i, -, -, h⟩ := h
  unfold x86_effect at h
  split at h
  · exact h ▸ List.suffix_refl _
  · exact h ▸ List.suffix_append [_, _] _
  · exact h ▸ List.suffix_cons _ _
  · obtain ⟨-, z, rfl, -⟩ := h
    exact wide_operation.step_grows _ ⟨t.registers, t.vregs, some t.zf, t.memory, t.events⟩

end FrodoAsm.X86
