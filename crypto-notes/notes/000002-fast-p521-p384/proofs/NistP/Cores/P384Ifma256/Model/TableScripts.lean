import NistP.Cores.P384Ifma256.Model.Common
import NistP.Cores.P384Ifma256.Model.PlaneChains
import NistP.OverScript.Kernel
/-! # The slope plane and the table of odd multiples: scripts -/
namespace NistP.P384Ifma256
open Sched OverScript

/-- The variables from `o` on, a state (w, t, s, eta) and its scale K, describe `c` times the point `j`. -/
def planeFacts (c : ℤ) (j o : ℕ) : List Fact :=
  let w := Expr.var o; let t := Expr.var (o + 1); let s := Expr.var (o + 2); let eta := Expr.var (o + 3); let K := Expr.var (o + 4)
  let l := Expr.add (.add s w) t
  let X := Expr.smul 3 (.add (.sq l) (.smul 4 (.mul s t)))
  let N := Expr.smul 216 (.mul (.mul s t) (.add s w))
  [.over [(c, j)] K X N, .nz K, .zero (.sub (numer a K X) (.mul N (.smul 6 l))),
   .zero (.sub (.smul 216 (.mul (cube eta) s)) (cube K))]

theorem enter_script : (script% "enter.script").proves params384.p params384.n a b enterChain
    [.over [(1, 0)] (.const 1) (.var 0) (.smul 2 (.var 1)), .pnz [(1, 0)]] (planeFacts 1 0 0) = true := by over_script

theorem step_script : (script% "step.script").proves params384.p params384.n a b stepChain
    (planeFacts 1 0 0 ++ [.pnz [(1, 0)]]) (planeFacts 2 0 0) = true := by over_script

def tableClaims : List Fact :=
  .nz (.mul (.var 64) (.var 66)) :: .zero (.sub (.var 64) (.var 65)) :: .zero (.sub (.var 66) (.var 67)) ::
  (List.range 4).flatMap fun j => (List.range 8).map fun i =>
    .over [((2 * i + 1 : ℕ), j)] (.mul (.var 64) (.var 66)) (.var (16 * j + i)) (.smul 2 (.var (16 * j + 8 + i)))

theorem table_script : (script% "table.script").proves params384.p params384.n a b lanesChain
    (planeFacts 1 0 0 ++ (planeFacts 1 1 5 ++ (planeFacts 1 2 10 ++ (planeFacts 1 3 15 ++
      [.pnz [(1, 0)], .pnz [(1, 1)], .pnz [(1, 2)], .pnz [(1, 3)]])))) tableClaims = true := by over_script

end NistP.P384Ifma256
