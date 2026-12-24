import Isa.Include
import NistP.Arith.Net
/-!
# Lists of steps read from files

`net_file name "file.net"` defines `name : List (List FStep)` as the steps of the file, written out.  A step is a line
`id;base;n;args`, an argument `c i₁ c₁ i₂ c₂ …` stands for `c + c₁ xᵢ₁ + c₂ xᵢ₂ + …`, and empty lines part the lists.  This parser is
trusted in statements about "the steps of the file".
-/
namespace NistP.Link
open NistP.Arith.Net Isa Lean Elab Command

deriving instance ToExpr for Arith.Net.Lin
deriving instance ToExpr for Arith.Net.FStep

def readLin (s : String) : Option Lin := do
  let l ← (s.splitOn " ").mapM String.toInt?
  guard (l.length % 2 = 1)
  pure ⟨(List.range (l.length / 2)).map fun i => ((l.getD (2 * i + 1) 0).toNat, l.getD (2 * i + 2) 0), l.headD 0⟩

def readStep (s : String) : Option FStep :=
  match s.splitOn ";" with
  | [id, base, n, args] => do pure ⟨← id.toNat?, ← (args.splitOn ",").mapM readLin, ← base.toNat?, ← n.toNat?⟩
  | _ => none

elab "net_file " n:ident file:str : command => do
  let text := (← Isa.Core.readRelative #[file]).headD ""
  let some parts := (text.trimAscii.toString.splitOn "\n\n").mapM fun p => (p.splitOn "\n").mapM readStep
    | throwError "not a list of steps"
  let name := (← getCurrNamespace) ++ n.getId
  liftCoreM <| withTheReader Core.Context ({ · with maxHeartbeats := 0, maxRecDepth := 100000 }) do
    let ps ← parts.zipIdx.mapM fun (p, i) => Isa.Core.addList (name ++ Name.mkSimple s!"list{i}") p
    let ty := toTypeExpr (List FStep)
    Isa.Core.addDef name (mkApp (mkConst ``List [0]) ty)
      (ps.foldr (mkApp3 (mkConst ``List.cons [0]) ty) (mkApp (mkConst ``List.nil [0]) ty))

end NistP.Link
