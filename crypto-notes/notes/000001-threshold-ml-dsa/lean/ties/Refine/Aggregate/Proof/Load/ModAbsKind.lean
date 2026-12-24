import Refine.Aggregate.Proof.Abs
import Refine.Aggregate.Proof.Load.KindAbs
import Refine.Aggregate.Proof.Load.ModChkOk
import Refine.Aggregate.Proof.Std
import Refine.Aggregate.Statement.Systems
open Refine.Aggregate.Packed.Mod

namespace Refine.Aggregate.Load.Mod

open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme Refine.Aggregate.Packed aggregate_verify
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Refine.Aggregate.Load (absKind absLevel)

theorem kindOk_of_abs {b : Cls} {payload : ℕ} {kd : Kind} {k : outer.params.Params} (hk : kd ∈ kindOf own b)
    (h : absKind k = kindFor b payload kd) : ParamsOk b payload k := by
  simp only [absKind, kindFor, Params.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, hg, ha, hp, hn, hl⟩ := h
  have len : k.levels.val.length = kd.levels.length := by simpa using congrArg List.length hl
  refine ⟨kd, hk, h1, ?_, hg, len, fun i l hl' lv hv => ?_, ha, hp, hn⟩
  · simp only [absLayout, h2, h3, h4, h5, h6, h7, h8, h9]
  · have e := congrArg (·[i]?) hl
    have hi : i < kd.levels.length := (List.getElem?_eq_some_iff.1 hv).1
    simp only [List.getElem?_map, Option.mem_def.1 hl', List.getElem?_range hi, Option.map_some,
      List.getD_eq_getElem?_getD, Option.mem_def.1 hv, Option.getD_some, Option.some.injEq, absLevel,
      Level.mk.injEq] at e
    exact e

end Refine.Aggregate.Load.Mod
