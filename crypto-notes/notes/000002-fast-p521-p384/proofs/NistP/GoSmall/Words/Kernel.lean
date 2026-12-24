import NistP.GoSmall.Words.Link
import NistP.Kernel.Word
/-! # Rules for evaluation in the kernel.  Not trusted. -/
namespace NistP.GoSmall.Words
open NistP.Kernel Isa.Kernel

open NistP.Edge NistP.Edge.Sym Isa Isa.Sym NistP.Word Isa.Word in
/-- checkJob, with the objects at the start given. -/
def checkFrom (o : Trie Edge.Sym.Obj × Nat) (B : Base) (T : Table) (sums : List Sum) (j : Edge.Sym.Job) : Bool :=
  (do
    let g ← fnAt T j.sum.id
    let gf ← faultAt T j.sum.fault
    let u := j.sum
    let E := B.env sums u (← turnsOf T j.turns (B.slots u))
    let a := startArgs u.objs u.params o.2
    let (ins, outs, s) ← (do
      guard (shaped u && !E.sums.any (·.name == u.name) && Nat.beq E.nArg u.objs.length && E.over == u.over)
      let ((ins, outs), s) ← (do
        let ins ← lift (fitArgs E · u.objs u.params a.1)
        let v ← Edge.Sym.call E B.fuel u.name a.1
        need (Nat.beq ·.top u.objs.length)
        let w := written u.params a.1
        let outs ← lift (fitArgs E · u.objs w.1 w.2)
        bif u.ret then do let r ← lift fun _ => num v; pure (ins, outs ++ [r.v])
        else do Edge.Sym.check (v == V.void); pure (ins, outs) : SM _) ⟨Bld.init a.2, cst 0, [], .nil, 0, o.1, u.objs.length, 1, []⟩
      pure (ins, outs, s) : Option _)
    Edge.Sym.agrees g (gf.map Prod.snd) ins outs s.fault s.b).isSome

open NistP.Edge.Sym in
@[kernel_rule] theorem checkJob_rule {B T sums j o} (a : startObjs j.sum.params j.sum.objs 0 0 = o) (b : checkFrom o B T sums j = true) :
    checkJob B T sums j = true := by subst a; exact b

open Lean Elab Command in
/-- Copies for the kernel, named by this module so that they clash with none; later modules find those of the checkers as k2. -/
elab "copies " fs:ident* : command => liftTermElabM <| withTheReader Core.Context ({ · with maxHeartbeats := 0 }) do
  let scope := `_kernel ++ (← getMainModule)
  Isa.Kernelize.scope.set scope
  try for f in fs do Copies.make (← realizeGlobalConstNoOverload f) finally Isa.Kernelize.scope.set .anonymous
  for (n, i) in (← getEnv).constants.map₂.toList do
    let .str p "k" := n | continue
    let c := p.replacePrefix scope .anonymous
    unless scope.isPrefixOf p && ((`NistP.Edge.Sym).isPrefixOf c || (`NistP.GoSmall).isPrefixOf c) && (← getEnv).contains c do continue
    let us := i.levelParams.map Level.param
    addDecl <| .defnDecl { name := c ++ `k2, levelParams := i.levelParams, type := i.type, value := .const n us, hints := .abbrev, safety := .safe }
    addDecl <| .thmDecl { name := c ++ `k2_eq, levelParams := i.levelParams, value := .const (p ++ `k_eq) us
                          type := mkApp3 (.const ``Eq [← Meta.getLevel i.type]) i.type (.const (c ++ `k2) us) (.const c us) }

copies check checkFrom picks scans noFault entersOk weaves

end NistP.GoSmall.Words
