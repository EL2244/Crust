import NistP.Cert.Field.Bridge
import NistP.Cert.Shell.P521.Defs
/-!
# P-521: the specifications of the scalar-multiplication routines, on lists of words
-/
namespace NistP.Shell.P521
open Isa NistP.Arith NistP.Cores

theorem below_iff (x : List W) (s : Nat) (b : List Nat) : Below b (sub x s b.length) ↔ UpTo x s b := by
  induction b generalizing s with
  | nil => simp [Below, UpTo]
  | cons b r ih => exact and_congr Iff.rfl (ih _)

def mag (m : Nat) : List Nat := bound (m * (2 ^ 58 + 2 ^ 16)) (m * (2 ^ 57 + 2 ^ 16))

theorem cls_iff (m : Nat) (x : List W) (s : Nat) : Cls m (sub x s 9) ↔ UpTo x s (mag m) := below_iff x s (mag m)

theorem looseOut_cls {c : Nat} {y : List W} (h : (looseOut c fmt521).InRange y) (s : Nat)
    (hc : ((looseOut c fmt521).words.unsigned && (looseOut c fmt521).gives s (mag 8)) = true) : Cls 8 (sub y s 9) :=
  (cls_iff ..).2 (h.upTo _ _ hc)

theorem baseIn_range {x : List W} (h1 : wv (sub x 0 9) < C.n) (h2 : sc (sub x 0 9) ≠ 0) :
    (baseIn C.n fmt521).InRange x :=
  ⟨nothing, (sum_runs [(64, 0, 9, ⟨1, C.n - 1⟩)] (by decide +kernel)).2 (by
    have := pos_of_cast h2
    simp only [List.mem_singleton, forall_eq]; unfold wv at *; omega), nothing, nothing⟩

theorem coreMul {g : Fun} (h : CoreMul C fmt521 g) : CoreMulJac g := by
  intro x P h1 h2 ⟨hx, hy, hP⟩
  obtain ⟨a, b⟩ := h x ⟨Side.words_of_upTo [(9, bound (2 ^ 58 - 1) (2 ^ 57 - 1)), (18, bound (2 ^ 58 - 1) (2 ^ 57 - 1))]
      (by simpa using ⟨(below_iff x 9 _).1 hx.1, (below_iff x 18 _).1 hy.1⟩) (by decide +kernel),
    (sum_runs [(64, 0, 9, ⟨1, C.n - 1⟩), (58, 9, 9, ⟨0, C.p - 1⟩), (58, 18, 9, ⟨0, C.p - 1⟩)] (by decide +kernel)).2 (by
      have := pos_of_cast h2
      have := hx.2
      have := hy.2
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; unfold wv lv at *; omega),
    nothing, nothing⟩
  rw [Side.res_runs [(64, 0, 9), (58, 9, 9), (58, 18, 9)] (by decide +kernel),
    Side.res_runs [(58, 0, 9), (58, 9, 9), (58, 18, 9)] (by decide +kernel)] at b
  refine ⟨looseOut_cls a _ (by decide +kernel), looseOut_cls a _ (by decide +kernel), looseOut_cls a _ (by decide +kernel), ?_⟩
  have := b P hP
  rwa [List.map, List.getD_cons_zero, scalar_val C h1] at this

theorem coreBase {g : Fun} (h : CoreBase C fmt521 g) : CoreBaseJac g := by
  intro x h1 h2
  obtain ⟨a, b⟩ := h x (baseIn_range h1 h2)
  rw [Side.res_runs [(64, 0, 9)] (by decide +kernel),
    Side.res_runs [(58, 0, 9), (58, 9, 9), (58, 18, 9)] (by decide +kernel)] at b
  refine ⟨looseOut_cls a _ (by decide +kernel), looseOut_cls a _ (by decide +kernel), looseOut_cls a _ (by decide +kernel), ?_⟩
  rwa [List.map, List.getD_cons_zero, scalar_val C h1] at b

theorem coreBaseXyzz {g : Fun} (h : Cores.CoreBaseXyzz C fmt521 g) : CoreBaseXyzz g := by
  intro x h1 h2
  obtain ⟨a, b⟩ := h x (baseIn_range h1 h2)
  rw [Side.res_runs [(64, 0, 9)] (by decide +kernel),
    Side.res_runs [(58, 0, 9), (58, 9, 9), (58, 18, 9), (58, 27, 9)] (by decide +kernel)] at b
  refine ⟨looseOut_cls a _ (by decide +kernel), looseOut_cls a _ (by decide +kernel), looseOut_cls a _ (by decide +kernel),
    looseOut_cls a _ (by decide +kernel), ?_⟩
  rwa [List.map, List.getD_cons_zero, scalar_val C h1] at b

end NistP.Shell.P521
