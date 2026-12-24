import NistP.Small.Text.Kernel
/-! # More units behind a table -/
namespace NistP.Small.Text
open Isa NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym
open NistP.SmallBase.Words.Modulus (Gives)

theorem at_left {T E : Table} {i : ℕ} {g} (h : T[i]?.join = some g) : (T ++ E)[i]?.join = some g := by
  rwa [List.getElem?_append_left (by by_contra c; simp [List.getElem?_eq_none (Nat.le_of_not_lt c)] at h)]
theorem gives_left {F : Calls} {T E : Table} (G : Gives F (T ++ E)) : Gives F T := fun i g h => G i g (at_left h)
theorem Units.more {P T E jobs others} (a : Units P T jobs) (b : Units P (T ++ E) others) : Units P (T ++ E) (jobs ++ others) :=
  ⟨b.1, fun F M Y j hj => (List.mem_append.1 hj).elim (a.2 F ⟨M.1, fun i g h => M.2 i g (at_left h)⟩ Y j) (b.2 F M Y j)⟩

end NistP.Small.Text
