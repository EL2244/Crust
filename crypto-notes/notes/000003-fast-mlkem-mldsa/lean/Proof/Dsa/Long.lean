import Proof.Dsa.Final
import Proof.Dsa.Parts
import Proof.Dsa.Stages
/-! # Signing, whose trees are long -/
namespace PQ.Dsa
open Top Spec.Dsa NistP.Edge

def Build.ctx (B : Build) (n : Nat) : Option Fn → Ctx
  | some f => f.ctx B.T (setOf n)
  | none => muCtx

def Build.fin (B : Build) (n : Nat) (φ : Option Fn) (l : Leaf N) : Bool := l.vals.all (good l.st) &&
  match φ with
  | some f => f.fin B.T (setOf n) B.common l.code l.st l.vals
  | none => finMu l.code l.st l.vals

/-- The first stage, if the conditions that do not depend on the tree hold. -/
def Build.first (B : Build) (n : Nat) (φ : Option Fn) (t : Tree) : Option (Stage N Head) :=
  let (T, P) := (B.T, setOf n)
  match φ with
  | some f => let a := f.start T P B.common
    if f.fits T P && (f.ctx T P).under a.st.n && (segs (sub (seeded P).1 0 32)).map .seg == sub (seeded P).1 0 32 &&
      (segs (sub (seeded P).1 0 32)).length == 1 && (f.open T P).all (fun g => Nat.blt g.a a.st.n) && (sub (seeded P).1 0 32).len == 32 &&
      (seeded P).1.solid then some ⟨t, a.st, Dsa.names a.strs 0, f.open T P, []⟩ else none
  | none => some ⟨t, muStart.st, Dsa.names muStart.strs 0, [⟨1, 0, 0⟩, ⟨3, 0, 0⟩, ⟨5, 0, 0⟩], []⟩

def Build.after (B : Build) (n : Nat) (φ : Option Fn) (k : Nat) (c : Stage N Head) : Option (Option (Stage N Head)) :=
  stage (marking B.T (setOf n) B.common (B.ctx n φ)) (opened B.T (setOf n) B.common (B.ctx n φ)) (B.fin n φ) c.t c.S c.E c.D c.K k

def Build.next (B : Build) (n : Nat) (φ : Option Fn) (c : Stage N Head) := B.after n φ 1 c

def Build.begin (B : Build) (n : Nat) (φ : Option Fn) (t : Tree) := (B.first n φ t).bind (B.after n φ 0)

set_option maxRecDepth 100000 in
kernelize Build.next
set_option maxRecDepth 100000 in
kernelize Build.begin

def Build.Rest (B : Build) (n : Nat) (φ : Option Fn) (r : Option (Stage N Head)) : Prop := ∀ c, r = some c →
  c.Holds (marking B.T (setOf n) B.common (B.ctx n φ)) (opened B.T (setOf n) B.common (B.ctx n φ)) (B.fin n φ)

theorem Build.done {B : Build} {n φ} : B.Rest n φ none := nofun

theorem Build.step {B : Build} {n φ c r} (e : Build.next.k B n φ c = some r) (h : B.Rest n φ r) : B.Rest n φ (some c) := fun _ q => by
  cases q; rw [Build.next.k_eq] at e; exact stage_ok _ e h

theorem Build.judged {B : Build} {n φ t r} (e : Build.begin.k B n φ t = some r) (h : B.Rest n φ r) : B.judge n φ t = true := by
  rw [Build.begin.k_eq] at e
  obtain ⟨c, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨y, q, k⟩ := stage_ok _ e h
  cases φ with
  | none => cases e1; exact (Option.any_eq_true ..).2 ⟨y, q, List.all_eq_true.2 k⟩
  | some f =>
    obtain ⟨o, e1⟩ := Option.ite_none_right_eq_some.1 e1
    cases e1
    exact Bool.and_eq_true_iff.2 ⟨o, (Option.any_eq_true ..).2 ⟨y, q, List.all_eq_true.2 k⟩⟩

open Lean Elab Command Meta in
/-- Reduces N.judged to its stages. -/
elab "dsa_judge " N:ident B:ident n:num φ:term:max : command => liftTermElabM <| deep do
  let N := (← getCurrNamespace) ++ N.getId
  let φe ← instantiateMVars (← Term.elabTermEnsuringType φ (mkApp (mkConst ``Option [0]) (mkConst ``Fn)) <* Term.synthesizeSyntheticMVarsNoPostponing)
  let head := #[mkConst (← realizeGlobalConstNoOverload B), mkRawNatLit n.getNat, φe]
  let sty := mkApp2 (mkConst ``Stage) (mkConst ``Dsa.N) (mkConst ``Head)
  let opt (t : Expr) := mkApp (mkConst ``Option [0]) t
  let some' (t x : Expr) := mkApp2 (mkConst ``Option.some [0]) t x
  let next ← unsafe evalExpr (Stage Dsa.N Head → Option (Option (Stage Dsa.N Head))) (← mkArrow sty (opt (opt sty))) (mkAppN (mkConst ``Build.next) head)
  let begin ← unsafe evalExpr (Top.Tree → Option (Option (Stage Dsa.N Head))) (← mkArrow (mkConst ``Top.Tree) (opt (opt sty))) (mkAppN (mkConst ``Build.begin) head)
  let some tree := (← trees.get)[N]? | throwError "no tree"
  let mut r := begin tree
  let mut lhs := mkAppN (mkConst ``Build.begin.k) (head.push (mkConst (N ++ `tree)))
  let mut steps : Array (Expr × Expr × Expr) := #[]
  repeat
    let name := N ++ .mkSimple s!"stage{steps.size}"
    let some x := r | throwError "the tree is refused in stage {steps.size}"
    let xe ← match x with
      | none => pure (mkApp (mkConst ``Option.none [0]) sty)
      | some c => do pure (some' sty (← Isa.Kernel.M.run (unsafe define name sty (unsafeCast c))))
    steps := steps.push (lhs.appArg!, xe, ← later (name ++ `eq) lhs (some' (opt sty) xe))
    let some c := x | break
    r := next c
    lhs := mkAppN (mkConst ``Build.next.k) (head.push xe.appArg!)
  let mut p := mkAppN (mkConst ``Build.done) head
  for (c, x, e) in steps[1:].toArray.reverse do p := mkAppN (mkConst ``Build.step) (head ++ #[c, x, e, p])
  let (t, x, e) := steps[0]!
  let value := mkAppN (mkConst ``Build.judged) (head ++ #[t, x, e, p])
  assuming (N ++ `judged) (← inferType value) value

/-- Like `dsa_top`, in pieces: the search, which leaves `N.tree_eq` and `N.judged` to `kernel_part`, and the end. -/
macro "dsa_find " N:ident text:ident B:ident n:num φ:term:max f:str : command =>
  `(c_long $N $text $f (Build.sig $B $n $φ) (Build.pick $B $n) (Build.sigOf $B $n) strict policy
    dsa_judge $N $B $n $φ)

macro "dsa_end " N:ident text:ident B:ident n:num φ:term:max f:str : command => do
  let id (x : Lean.Name) := Lean.mkIdent (N.getId ++ x)
  let eq := Lean.mkIdent (text.getId ++ `globs_eq)
  `(kernel_join $(id `tree_eq) $(id `judged)
    theorem $(id `ran) : Build.Ran $B $text $f (@Build.function · $B $n $φ) :=
      Build.ran (by decide) $eq $(Lean.mkIdent `apart) (by decide +kernel) $(id `found) $(id `own) $(id `tree_eq) (Build.judge.k_eq ▸ $(id `judged)))

end PQ.Dsa
