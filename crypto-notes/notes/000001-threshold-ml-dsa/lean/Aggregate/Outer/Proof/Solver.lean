import Aggregate.Outer.Proof.Decoder.All
import Aggregate.Outer.Proof.Scheme.Top
import Aggregate.Outer.Statement.Solver
open Aggregate.Iop.Decoder

namespace Aggregate.Outer
open Aggregate.Iop Aggregate.Iop.Mod Aggregate.Iop.Mod.Scheme

theorem Proof.koetterServes : KoetterServes := by
  intro b kd hk lv hl
  obtain ⟨c, hc, rfl⟩ := kind_class hk
  obtain ⟨l, rest, m, B, M, low, h1, hx, -, h2, -⟩ := Systems.ext_all c hc
  rw [h1] at hl
  cases hl
  have one : ∀ x ∈ choices, choices.find? (·.1 = x.1) = some x := by decide
  refine ⟨m, B, M, h2.2, ?_⟩
  simp only [koetter, one _ hx, Option.elim_some]
  exact koetter_solves _ _ _ m B M _ h2.1

end Aggregate.Outer
