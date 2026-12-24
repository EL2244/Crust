import NistP.GoSmall.Asm.Divide30
import NistP.GoSmall.Asm.Runs.Divide30
import NistP.GoSmall.Asm.Runs.Divide43
import NistP.GoSmall.Asm.Runs.Divide43Shown
import NistP.GoSmall.Asm.Runs.Divide58
import NistP.GoSmall.Asm.Runs.Divide58Shown
import Isa.RealizableSound
/-! # The units of the inversion for AVX2, as Go linked them -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Divide30
open Divide (Serves label)

/-- STATUS: `divide30` takes the start to the state after all passes, or after fewer that end in g = 0, with the last matrix left to apply, for both values of `public`. -/
theorem divide30_ok {env} (hl : Loaded env avx2) : ∃ e, avx2.labels.lookup "Lgo_divide30" = some e ∧ ∀ N ∈ [43, 58], ∀ b, ∃ φ,
    Serves env avx2 (divide30Call avx2.data.length e · N b) 168 φ ∧ ∀ x, Divides N x (φ x) := by
  refine ⟨label avx2 "divide30", by decide +kernel, fun N h b => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> cases b
  exacts [divide_serves hl Runs.pass43 Runs.divide43 (by omega), (let ⟨_, _, _, _, a, b⟩ := Runs.divide43Shown; divide_serves hl a b (by omega)),
    divide_serves hl Runs.pass58 Runs.divide58 (by omega), (let ⟨_, _, _, _, a, b⟩ := Runs.divide58Shown; divide_serves hl a b (by omega))]

/-- STATUS: `update30` applies the matrix. -/
theorem update30_ok {env} (hl : Loaded env avx2) : ∃ e, avx2.labels.lookup "Lgo_update30" = some e ∧ ∀ l ∈ [0, 2 ^ 29], ∃ φ,
    Serves env avx2 (update30Call avx2.data.length e · l) 168 φ ∧ ∀ x, Updates l x (φ x) := by
  refine ⟨label avx2 "update30", by decide +kernel, fun l h => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  exacts [update_serves hl Runs.update30 (.inl rfl), update_serves hl Runs.update30Last (.inr rfl)]

/-- STATUS: the premises of the contracts of divide30 and update30 can be met. -/
theorem division30_met : ∀ m < 64, ∀ c ∈ [update30Call avx2.data.length 0 (0x1f80 + m) 0, update30Call avx2.data.length 0 (0x1f80 + m) (2 ^ 29)] ++
    ([43, 58].flatMap fun N => [false, true].map (divide30Call avx2.data.length 0 (0x1f80 + m) N)),
    ∃ env β, Loaded env avx2 ∧ Layout env avx2 c β ∧ ∀ x, ∃ s, c.Pre env avx2 β x s := fun m hm c hc =>
  Isa.Witness.realizable_met (by revert c m; decide +kernel)

end NistP.GoSmall.Asm
