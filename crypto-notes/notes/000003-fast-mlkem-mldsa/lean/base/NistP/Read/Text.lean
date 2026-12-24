import NistP.Edge.Texts
/-! # Files as strings

`c_text N "a.c"` defines `N : List String`, the text of the file in pieces of 1,024 characters. -/
namespace NistP.Edge
open Lean Elab Command

elab "c_text " n:ident file:str : command => do
  let text ← Isa.readSource file.getString
  let a := text.toList.toArray
  let l := (List.range ((a.size + 1023) / 1024)).map fun i => String.ofList (a.extract (1024 * i) (1024 * (i + 1))).toList
  liftCoreM (addDef ((← getCurrNamespace) ++ n.getId) (toTypeExpr (List String)) (toExpr l) (compile := false))

end NistP.Edge
