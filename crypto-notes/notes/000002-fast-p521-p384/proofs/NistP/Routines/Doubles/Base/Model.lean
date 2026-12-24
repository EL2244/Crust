import NistP.Routines.Doubles.Base.Columns
import NistP.Routines.Doubles.Chain
import NistP.Routines.Doubles.Base.Table
/-! # `[k]G` in doubles: the model, and that it is right -/
namespace NistP.Routines.Doubles.Base
open NistP.Formulas NistP.Models.P384Avx2

section
variable {F : Type*} [CommRing F]

/-- The leaves in the order of lane, column, table; x before y. -/
def leaves (tx ty : ℕ → ℕ → F) (s : ℕ) : List F :=
  (List.range 4).flatMap fun l => (List.range 2).flatMap fun c => (List.range 8).flatMap fun t => [(entry tx ty s (2 * l + c) t).1, (entry tx ty s (2 * l + c) t).2]

/-- `[x, n, d, d², d³]` from `[x, n, d]`. -/
def powers (r : List F) : List F := r ++ [r.getD 2 0 ^ 2, r.getD 2 0 ^ 2 * r.getD 2 0]

/-- The column of lane `l`. -/
def column (tx ty : ℕ → ℕ → F) (s l : ℕ) : List F := powers (tree tx ty s l)
end

/-- One lane of the stage `leafTree`, on the leaves. -/
theorem column_of {F : Type*} [CommRing F] {tx ty : ℕ → ℕ → F} {s l : ℕ} {x y : ℕ → ℕ → F} (h : ∀ c < 2, ∀ t < 8, (x c t, y c t) = entry tx ty s (2 * l + c) t) :
    column tx ty s l = powers (lanes_comb_tree.prog.eval ((List.range 4).flatMap (fun i => [x 0 (2 * i) - x 0 (2 * i + 1), x 0 (2 * i) + x 0 (2 * i + 1), y 0 (2 * i) - y 0 (2 * i + 1), y 0 (2 * i) + y 0 (2 * i + 1)]) ++
      (List.range 4).flatMap fun i => [x 1 (2 * i) - x 1 (2 * i + 1), x 1 (2 * i) + x 1 (2 * i + 1), y 1 (2 * i + 1) - y 1 (2 * i), -y 1 (2 * i) - y 1 (2 * i + 1)])) := by
  rw [column, tree, pairs, pairs]
  congr 3 <;> refine List.flatMap_congr fun i hi => ?_
  · have hi := List.mem_range.1 hi
    rw [← show _ = entry tx ty s (2 * l) (2 * i) from h 0 (by decide) _ (by omega), ← show _ = entry tx ty s (2 * l) (2 * i + 1) from h 0 (by decide) _ (by omega)]; rfl
  · have hi := List.mem_range.1 hi
    rw [← h 1 (by decide) (2 * i) (by omega), ← h 1 (by decide) (2 * i + 1) (by omega)]
    simp only [record, List.cons.injEq, true_and, and_true]; constructor <;> ring

theorem rel_of {H : P384.Point} (hH : (-2 : ℤ) • H = P384.G) {tx ty : ℕ → ℕ → P384.F}
    (hT : ∀ m < 8, ∀ i < 32, IsAff ((Sched.p384_avx2_base.tables.getD m default).entry i • H) (tx m i) (ty m i)) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n)
    {C St : ℕ → List P384.F} (hC : ∀ l < 4, C l = column tx ty (k + offset) l) (s0 : St 0 = chainStart (C 3) 1) (hS : ∀ i < 3, St (i + 1) = chainStep (St i) (C (2 - i))) :
    ∃ X Y Z, chainEnd (St 3) 1 = [X, Y, Z] ∧ Rep.jac (k • P384.G) X Y Z := by
  obtain ⟨B, R, b, r0, r3, w⟩ := columns hH hT h0 hk
  rw [← r3]
  refine chain_rel h₂ h₃ (top := 3) (B := B) (fun i hi => ?_) r0 w s0 hS
  obtain ⟨x, n, z, e, j⟩ := b i (by omega)
  exact ⟨x, n, z, by rw [hC i (by omega), column, e, pow_succ z 2]; rfl, by rwa [mul_one]⟩

/-- STATUS: from the columns of the table's entries for `k + offset`, the chain with scale 1 gives Jacobian coordinates of `k G`, for `1 ≤ k < n`. -/
theorem base_rel {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) {C St : ℕ → List P384.F}
    (hC : ∀ l < 4, C l = column tableX tableY (k + offset) l)
    (s0 : St 0 = chainStart (C 3) 1) (hS : ∀ i < 3, St (i + 1) = chainStep (St i) (C (2 - i))) :
    ∃ X Y Z, chainEnd (St 3) 1 = [X, Y, Z] ∧ Rep.jac (k • P384.G) X Y Z :=
  let ⟨_, hH, hT⟩ := points_ok; rel_of hH hT h0 hk hC s0 hS

end NistP.Routines.Doubles.Base
