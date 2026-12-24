import NistP.Models.P521A64.MulRules
import NistP.Models.Specs.Table32AtScale
/-! # A table from a point at a scale -/
namespace NistP
namespace Models
open NistP.Sched NistP.Link NistP.Models.P521A64 NistP.Models.P521Adx

/-- The scalar, and the point as X, Y, Z. -/
def mulJobAt : Job where
  nIn := 4
  init := [{ rep := 20, args := [.var 0] }, P521Adx.jac [(1, 0)] 1 2 3]
  rep := Id.jac

/-- Arguments: X, Y and z⁴, of a point at the scale z.  The entries are at the scale F z. -/
def tableAtSpec : Link.Spec where
  nArg := 3
  nG := 1
  nOut := 65
  nPt := 1
  pre := [P521Adx.jac [(1, 0)] 0 1 3, { rep := 0, args := [.var 2, .sq (.sq (.var 3))] }]
  forbid := [[(1, 0)]]
  post := (List.range 32).map fun (j : Nat) => { rep := Id.jac, pt := [(2 * j + 1, 0)], args := [.var (5 + 2 * j), .var (6 + 2 * j), .mul (.var 4) (.var 3)] }

/-- The same with entry and rescaling in one program.  Arguments: X, Y, Z. -/
def tableOneSpec : Link.Spec where
  nArg := 3
  nOut := 65
  nPt := 1
  pre := [P521Adx.jac [(1, 0)] 0 1 2]
  forbid := [[(1, 0)]]
  post := P521A64.tableSpec.post

/-- The rules, and the table at a scale as number 28. -/
def withinAt : Cfg := { P521A64.within with rules := P521A64.within.rules ++ [Specs.table_32_at_scale.rule] }

def tableAtActs : List Act :=
  .use { rule := 28, vars := [at' 0, at' 1, some (.smul (-3) (.var 2))] } :: (List.range 32).map fun (j : Nat) =>
    .use { rule := 6, pts := [some [(2 * j + 1, 0)]], vars := [at' (4 + 2 * j), at' (5 + 2 * j)] }

end Models
end NistP
