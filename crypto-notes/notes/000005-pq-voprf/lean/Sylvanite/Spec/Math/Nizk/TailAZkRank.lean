import Sylvanite.Spec.Lemmas.Math.Nizk.TailAZkRank
/-! The vectors `p_j`, `n_j` of tail A and the matrix of their first `2μ` columns. -/
open Polynomial ENNReal Finset
namespace Sylvanite.Nizk.ZkA
open TailA
variable {K : Type} [Field K] {k μ : ℕ}
/-- `p_j = a(r_<j, 0, …, 0)`. -/
def pv (μ : ℕ) (a : ℕ → Fin k → K) (rs : List K) (j : ℕ) : Fin k → K := foldAll μ (rs.take j) a 0
/-- `n_j = a(r_<j, 1, …, 1)`. -/
def nv (μ : ℕ) (a : ℕ → Fin k → K) (rs : List K) (j : ℕ) : Fin k → K :=
  foldAll μ (rs.take j) a (2 ^ (μ - j) - 1)

/-- The first `2μ` columns of `p_0, n_0, p_1, n_1, …`. -/
noncomputable def mat (μ : ℕ) (a : ℕ → Fin k → K) (rs : List K) :
    Matrix (Fin (2 * μ)) (Fin (2 * μ)) K := fun i c =>
  dot (if i.val % 2 = 0 then pv μ a rs (i / 2) else nv μ a rs (i / 2)) (X ^ c.val)

end Sylvanite.Nizk.ZkA
