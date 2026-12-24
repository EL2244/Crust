import Isa.Kernel.Eval
import NistP.Kernel.Ours
import NistP.Cores.Key.Pairs
/-! # P-521: the columns on the comb entries of one point -/
namespace NistP.Cores.Pairs
open NistP.Sched

/-- The sums of a first row that is taken as a column from `-E 0` and `-E 2`. -/
def topPairs : List (Lin × Lin) :=
  [(oneLin 0, oneLin 2), (oneLin 3, oneLin 0), (oneLin 1, oneLin 2), ([(1, 0), (1, 2)], [(1, 3), (-1, 0)]), ([(1, 0), (1, 2)], [(1, 1), (-1, 2)])]

theorem columns521_ok : apartOk P521.n key521.cols key521.teeth 0 (pairLins (columnPairs 36 ++ topPairs)) = true := by kernel_decide

theorem columns521 {P : P521.Point} {h : ℕ} (hP : P ≠ 0) (hh : High P521.n (key521.cols * key521.teeth.sum) h) :
    let E := fun i => combPick key521 0 h i • P
    Columns 36 E ∧ AddOk (E 0) (E 2) ∧ AddOk (E 3) (E 0) ∧ AddOk (E 1) (E 2) ∧ AddOk (E 0 + E 2) (E 3 - E 0) ∧ AddOk (E 0 + E 2) (E 1 - E 2) := by
  intro E
  have k := apartOk_sound columns521_ok (P521.addOrderOf_eq hP) hh
  have top : ∀ {a b}, (a, b) ∈ topPairs → AddOk (Lin.eval ((List.range (4 * 36)).map E) a) (Lin.eval ((List.range (4 * 36)).map E) b) :=
    fun m => addOk_of k (List.mem_append_right _ m)
  have g : ∀ i < 4, ((List.range (4 * 36)).map E).getD i 0 = E i := fun i hi => getD_points (by omega)
  simp only [topPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at top
  have t0 := top (.inl ⟨rfl, rfl⟩)
  have t1 := top (.inr (.inl ⟨rfl, rfl⟩))
  have t2 := top (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  have t3 := top (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
  have t4 := top (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))
  simp only [oneLin, Lin.eval, g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), one_smul, add_zero, neg_smul, ← sub_eq_add_neg] at t0 t1 t2 t3 t4
  exact ⟨columns_of (by decide) k (List.subset_append_left _ _), t0, t1, t2, t3, t4⟩

end NistP.Cores.Pairs
