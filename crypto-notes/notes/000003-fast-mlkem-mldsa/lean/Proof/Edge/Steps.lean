import Proof.Routine.Extract
/-! `steps N p "label" n` names the semantics `N.μ0`, .. of the `n` instructions from the label on, with a lemma `N.step0`, .. for each. -/
namespace PQ.Edge
open Isa Isa.Core Isa.X86 Isa.Sym Lean Elab Command Meta

deriving instance ToExpr for Src
deriving instance ToExpr for E
deriving instance ToExpr for Access
deriving instance ToExpr for Next
deriving instance ToExpr for Micro

/-- An instruction that cannot fault. -/
def sure (μ : Micro) : Bool := μ.require.isEmpty && μ.acc.all (·.align == 1)

def place (μ : Micro) (env : Env) (nx : W) (s : Isa.Core.State) : W := (μ.acc.map (·.addr.eval env.sym nx s.reg fun _ => 0)).getD 0

def value (μ : Micro) (env : Env) (nx : W) (s : Isa.Core.State) : E → W :=
  E.eval env.sym nx s.reg ((μ.acc.map fun x => if x.load then s.mem.word (place μ env nx s) x.size else fun _ => 0).getD fun _ => 0)

def after (μ : Micro) (env : Env) (nx : W) (u : Loc → W) (s : Isa.Core.State) : Isa.Core.State where
  reg := setAll s.reg (μ.sets.map (fun p => (p.1, value μ env nx s p.2)) ++ μ.undef.map fun l => (l, u l))
  mem := (μ.acc.map fun x => if x.store.isEmpty then s.mem else s.mem.write (place μ env nx s) x.size (x.store.map (value μ env nx s))).getD s.mem
  rip := match μ.next with
    | .fall => nx
    | .jump t => value μ env nx s t
    | .branch c t => if value μ env nx s c = 0 then nx else value μ env nx s t

def seen (μ : Micro) (env : Env) (nx : W) (s : Isa.Core.State) : Event :=
  ⟨s.rip, place μ env nx s, (μ.acc.map (·.size)).getD 0, μ.acc.any (!·.store.isEmpty), μ.leaks.map (value μ env nx s)⟩

theorem step_of {env p i ins μ u} {s : Isa.Core.State} (c : p.code[i]? = some ins) (m : sem ins = some μ) (k : sure μ = true) (hl : Loaded env p)
    (r : s.rip = env.sym (.code i)) :
    step env u s = some (after μ env (env.sym (.code (i + 1))) u s, seen μ env (env.sym (.code (i + 1))) s) := by
  obtain ⟨acc, sets, undef, leaks, require, next⟩ := μ
  simp only [sure, Bool.and_eq_true, List.isEmpty_iff] at k
  obtain ⟨rfl, k⟩ := k
  simp only [step, show env.code s.rip = _ from r ▸ hl i ins c, m]
  cases acc with
  | none => rfl
  | some x => exact ite_eq_left (by simp [show x.align = 1 by simpa using k, Nat.mod_one])

theorem run_step {env n u s s1 e r} (h : step env (u 0) s = some (s1, e)) (k : run env n (fun t => u (t + 1)) s1 = some r) :
    run env (n + 1) u s = some (r.1, e :: r.2) := by
  simp only [run, h, k]

theorem run_zero {env u s} : run env 0 u s = some (s, []) := rfl

elab "steps " N:ident p:ident l:str n:num : command => do
  let N := (← getCurrNamespace) ++ N.getId
  let pn ← liftTermElabM (realizeGlobalConstNoOverload p)
  let e ← liftTermElabM (entryOf pn l.getString)
  elabCommand (← `(abbrev $(mkIdent (`_root_ ++ N ++ `at)) : Nat := $(quote e)))
  for j in [0:n.getNat] do
    let (i, μ) := (N ++ .mkSimple s!"i{j}", N ++ .mkSimple s!"μ{j}")
    liftTermElabM do
      let pv ← unsafe evalExpr Program (mkConst ``Program) (mkConst pn)
      let some m := sem pv.code[e + j]! | throwError "no meaning"
      addAndCompile (.defnDecl (mkDefinitionValEx i [] (mkConst ``Instr) (toExpr pv.code[e + j]!) .abbrev .safe [i]))
      addAndCompile (.defnDecl (mkDefinitionValEx μ [] (mkConst ``Micro) (toExpr m) .abbrev .safe [μ]))
      enableRealizationsForConst μ
    elabCommand (← `(theorem $(mkIdent (`_root_ ++ N ++ .mkSimple s!"step{j}")) {env u} {s : Isa.Core.State} (hl : Loaded env $p)
      (r : s.rip = env.sym (.code $(quote (e + j)))) :
        step env u s = some (after $(mkIdent μ) env (env.sym (.code $(quote (e + j + 1)))) u s,
          seen $(mkIdent μ) env (env.sym (.code $(quote (e + j + 1)))) s) :=
      step_of (ins := $(mkIdent i)) (by decide +kernel) (by kernel_rfl) (by decide) hl r))

end PQ.Edge
