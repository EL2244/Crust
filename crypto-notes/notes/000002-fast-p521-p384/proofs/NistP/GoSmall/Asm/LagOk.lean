import NistP.GoSmall.Asm.Lag
import NistP.GoSmall.Asm.Runs.Lag
import Isa.RealizableSound
/-! # The unit of the inversion with NEON, as Go linked it -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Lag

/-- STATUS: `divideNEON` takes the start to the numbers after all groups but the last, or after fewer that end in g = 0, for both values of `public` (`Lags`). -/
theorem divideNEON_ok {env} (hl : Loaded env armv8) : ∃ e, armv8.labels.lookup "Lgo_divideneon" = some e ∧ ∀ N ∈ [31, 41], ∀ b, ∃ f,
    Lag.Serves env armv8 e N b f ∧ ∀ a, Lags N (spread a) (halves (onCall f a)) := by
  refine ⟨Divide.label armv8 "divideneon", by decide +kernel, fun N h b => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> cases b
  exacts [serves (l := []) hl Runs.lagPass (by decide) Runs.secret31, serves (s := 0) hl Runs.lagPass (by decide) Runs.shown31,
    serves (l := []) hl Runs.lagPass (by decide) Runs.secret41, serves (s := 0) hl Runs.lagPass (by decide) Runs.shown41]

/-- STATUS: the premises of the contracts of divideNEON can be met. -/
theorem lag_met : ∀ c ∈ [31, 41].flatMap fun N => [false, true].map (lagCall neon.data.length 0 N),
    ∃ env β, Loaded env neon ∧ Layout env neon c β ∧ ∀ x, ∃ s, c.Pre env neon β x s := fun c hc =>
  Isa.Witness.realizable_met (by revert c; decide +kernel)

end NistP.GoSmall.Asm
