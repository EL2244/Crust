import NistP.Cert.Field.Bridge
import NistP.Cert.Shell.P384.Defs
/-!
# P-384: the specifications of the scalar-multiplication routines, on lists of words
-/
namespace NistP.Shell.P384
open Isa NistP.Arith NistP.Cores

theorem loose (a : List W) : Cls 8 a := fun h => absurd h (by decide)

theorem baseIn_range {x : List W} (h1 : wv (sub x 0 6) < C.n) (h2 : sc (sub x 0 6) ≠ 0) :
    (baseIn C.n fmt384).InRange x :=
  ⟨nothing, (sum_runs [(64, 0, 6, ⟨1, C.n - 1⟩)] (by decide +kernel)).2 (by
    have := pos_of_cast h2
    simp only [List.mem_singleton, forall_eq]; unfold wv at *; omega), nothing, nothing⟩

theorem coreMul {g : Fun} (h : CoreMul C fmt384 g) : CoreMulJac g := by
  intro x P h1 h2 ⟨hx, hy, hP⟩
  obtain ⟨-, b⟩ := h x ⟨Side.words_of_upTo [] nothing (by decide +kernel),
    (sum_runs [(64, 0, 6, ⟨1, C.n - 1⟩), (64, 6, 6, ⟨0, C.p - 1⟩), (64, 12, 6, ⟨0, C.p - 1⟩)] (by decide +kernel)).2 (by
      have := pos_of_cast h2
      have := hx.lt
      have := hy.lt
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; unfold wv lv at *; omega),
    nothing, nothing⟩
  rw [Side.res_runs [(64, 0, 6), (64, 6, 6), (64, 12, 6)] (by decide +kernel),
    Side.res_runs [(64, 0, 6), (64, 6, 6), (64, 12, 6)] (by decide +kernel)] at b
  refine ⟨loose _, loose _, loose _, ?_⟩
  have := b P hP
  rwa [List.map, List.getD_cons_zero, scalar_val C h1] at this

theorem coreBase {g : Fun} (h : CoreBase C fmt384 g) : CoreBaseJac g := by
  intro x h1 h2
  obtain ⟨-, b⟩ := h x (baseIn_range h1 h2)
  rw [Side.res_runs [(64, 0, 6)] (by decide +kernel),
    Side.res_runs [(64, 0, 6), (64, 6, 6), (64, 12, 6)] (by decide +kernel)] at b
  refine ⟨loose _, loose _, loose _, ?_⟩
  rwa [List.map, List.getD_cons_zero, scalar_val C h1] at b

theorem coreBaseXyzz {g : Fun} (h : Cores.CoreBaseXyzz C fmt384 g) : CoreBaseXyzz g := by
  intro x h1 h2
  obtain ⟨-, b⟩ := h x (baseIn_range h1 h2)
  rw [Side.res_runs [(64, 0, 6)] (by decide +kernel),
    Side.res_runs [(64, 0, 6), (64, 6, 6), (64, 12, 6), (64, 18, 6)] (by decide +kernel)] at b
  refine ⟨loose _, loose _, loose _, loose _, ?_⟩
  rwa [List.map, List.getD_cons_zero, scalar_val C h1] at b

end NistP.Shell.P384
