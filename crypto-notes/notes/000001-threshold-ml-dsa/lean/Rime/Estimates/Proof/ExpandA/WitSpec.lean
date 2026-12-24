import Rime.Estimates.Proof.ExpandA.Game
noncomputable section
namespace Rime.Estimates.Wide
open Classical Function Common
def Tied : Prop := ((1753 : Fq) ^ brv 1 = 4808194 ∧ (1753 : Fq) ^ brv 255 = 7648983 ∧ zeta 0 = 1753 ∧ zeta 1 = -1753) ∧
  ∀ (a : Poly) (v : Vec 1 Fq), ntt (ringMul a v 0) = ntt a * ntt fun k => v (finProdFinEquiv (0, k))
def Needed : Prop := (∃ u : Stream, (taken u).length < 256 ∧ unif Stream u ≠ 0 ∧ rej (fill 1 u) ≠ 1) ∧
  ∀ x y : Stream, (∀ i, if i.val % 3 = 2 then (x i).val % 128 = (y i).val % 128 else x i = y i) → rej x = rej y
end Rime.Estimates.Wide
