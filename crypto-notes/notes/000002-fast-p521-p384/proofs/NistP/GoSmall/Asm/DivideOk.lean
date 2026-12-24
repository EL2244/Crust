import NistP.GoSmall.Asm.Divide
import NistP.GoSmall.Asm.Runs.Divide
import NistP.GoSmall.Asm.Runs.Divide22
import NistP.GoSmall.Asm.Runs.Divide22Shown
import NistP.GoSmall.Asm.Runs.Divide29
import NistP.GoSmall.Asm.Runs.Divide29Shown
import Isa.RealizableSound
/-! # The units of the inversion with IFMA, as Go linked them -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Divide

/-- STATUS: `divide` takes the start to the state after all passes, or after fewer that end in g = 0, with the last matrix left to apply, for both values of `public`. -/
theorem divide_ok {env} (hl : Loaded env ifma) : ∃ e, ifma.labels.lookup "Lgo_divide" = some e ∧ ∀ N ∈ [22, 29], ∀ b, ∃ φ,
    Serves env ifma (divideCall ifma.data.length e · N b) 105 φ ∧ ∀ x, Divides N x (φ x) := by
  refine ⟨label ifma "divide", by decide +kernel, fun N h b => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> cases b
  exacts [divide_serves hl Runs.pass22 Runs.divide22 (by omega), divide_serves hl Runs.pass22Shown Runs.divide22Shown (by omega),
    divide_serves hl Runs.pass29 Runs.divide29 (by omega), divide_serves hl Runs.pass29Shown Runs.divide29Shown (by omega)]

/-- STATUS: `update` applies the matrix. -/
theorem update_ok {env} (hl : Loaded env ifma) : ∃ e, ifma.labels.lookup "Lgo_update" = some e ∧ ∀ l ∈ [0, 2 ^ 47], ∃ φ,
    Serves env ifma (updateCall ifma.data.length e · l) 105 φ ∧ ∀ x, Updates l x (φ x) := by
  refine ⟨label ifma "update", by decide +kernel, fun l h => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  exacts [update_serves hl Runs.update0 (.inl rfl), update_serves hl Runs.update1 (.inr rfl)]

/-- STATUS: the premises of the contracts of divide and update can be met. -/
theorem division_met : ∀ m < 64, ∀ c ∈ [updateCall ifma.data.length 0 (0x1f80 + m) 0, updateCall ifma.data.length 0 (0x1f80 + m) (2 ^ 47)] ++
    ([22, 29].flatMap fun N => [false, true].map (divideCall ifma.data.length 0 (0x1f80 + m) N)),
    ∃ env β, Loaded env ifma ∧ Layout env ifma c β ∧ ∀ x, ∃ s, c.Pre env ifma β x s := fun m hm c hc =>
  Isa.Witness.realizable_met (by revert c m; decide +kernel)

end NistP.GoSmall.Asm
