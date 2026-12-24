import NistP.Kernel.Written
import Isa.Include
/-! # Programs whose texts are computed -/
namespace NistP.Kernel
open Isa.Kernel
open Lean Elab Isa.Core Isa.X86

/-- `x86_more x p e` reads the texts in the list `e`, which begin with the code of `p` and have its data.  `x.code` and `x.labels` are what follows. -/
elab "x86_more " x:ident p:ident e:term:max : command => Command.liftTermElabM <| roomy do
  let (e, ty) ← closed e (toTypeExpr (List String))
  let texts ← M.run do return unsafe (unsafeCast (← unsafe running ty e) : List String)
  let q := (← ofExcept (parseFiles (texts.map (true, ·)))).prog
  let p ← unsafe Meta.evalExpr Program (mkConst ``Program) (mkConst (← realizeGlobalConstNoOverload p))
  unless p.code.isPrefixOf q.code && p.labels.isPrefixOf q.labels && toExpr (p.data.map fun d => (d.align, d.size, d.words)) == toExpr (q.data.map fun d => (d.align, d.size, d.words)) do
    throwError "another program"
  let x := (← getCurrNamespace) ++ x.getId
  discard <| addList (x ++ `code) (q.code.drop p.code.length)
  discard <| addList (x ++ `labels) (q.labels.drop p.labels.length)

end NistP.Kernel
