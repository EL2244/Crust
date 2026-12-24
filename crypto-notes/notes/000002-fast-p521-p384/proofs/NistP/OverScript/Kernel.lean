import NistP.OverScript.Text
import Isa.Source
import NistP.Models.Link.Kernel
/-!
# Scripts in Lean's kernel

`script% "file"` is the script of the file, written out; `over_script` proves that it passes, some commands at a time.  Neither is trusted:
`checkChain_sound` holds for every script, and the kernel evaluates the check.
-/
namespace NistP.OverScript
open NistP.FPoly

def runFor {m : Nat} (cx : Ctx m) : List Cmd → List Fact × Nat → Option (List Fact × Nat)
  | [], s => some s
  | c :: r, s => (step cx s.1 s.2 c).bind fun new => runFor cx r (new ++ s.1, s.2 + new.length)

theorem run_append {m : Nat} {cx : Ctx m} : ∀ {l : List Cmd} {s t r}, runFor cx l s = some t →
    run cx (l ++ r) s.1 s.2 = run cx r t.1 t.2
  | [], _, _, _, h => by cases h; rfl
  | c :: l, s, t, r, h => by
    obtain ⟨new, e, h⟩ := Option.bind_eq_some_iff.1 h
    rw [List.cons_append, run, e]
    exact run_append h

def context (m n : Nat) (a b : Int) (s : Slp) (ghost : List Expr) : Ctx m := ⟨n, a, b, vars m 0 s.nIn ++ (s.lines ++ ghost).map poly⟩

def first (s : Slp) (given : List Fact) : List Fact × Nat :=
  (given.reverse.map (·.rename fun i => bif Nat.blt i s.nIn then .var i else .const 0), given.length)

def fits (m n : Nat) (s : Slp) (ghost : List Expr) (more : List Nat) (claims fs : List Fact) : Bool :=
  Nat.blt 0 m && triangular s.nIn ((s.lines ++ ghost).map (poly (m := m))) &&
    s.outs.all (fun i => Nat.blt i (s.nIn + s.lines.length)) && claims.all fun c =>
      fs.any (Fact.follows n (c.rename fun i => match (s.outs ++ more)[i]? with | some v => .var v | none => .const 0))

def substFrom {m : Nat} (d : List (FPoly m)) (lo hi : Nat) (c : Nat) : Mon → Terms
  | [] => [([], c)]
  | v :: a =>
      bif Nat.ble lo v && Nat.blt v hi then mul m (d.getD (v - lo) (var v)).t (substFrom d lo hi c a)
      else mulTerm m [v] 1 (substFrom d lo hi c a)

def substDrop {m : Nat} (defs : List (FPoly m)) (lo hi c : Nat) (a : Mon) : Terms := substFrom (defs.drop lo) lo hi c a

theorem substDrop_eq : @substDrop = @substMon := by
  funext m defs lo hi c a
  induction a with
  | nil => rfl
  | cons v a ih =>
    rw [substMon, ← ih]
    simp only [substDrop, substFrom]
    cases h : Nat.ble lo v
    · rfl
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
        Nat.add_sub_cancel' (Nat.le_of_ble_eq_true h)]

fast_copy substDrop

noncomputable def _root_.NistP.Link.Fast.NistP.FPoly.substMon.k := @Link.Fast.NistP.OverScript.substDrop.k
theorem _root_.NistP.Link.Fast.NistP.FPoly.substMon.k_eq : @Link.Fast.NistP.FPoly.substMon.k = @substMon :=
  Link.Fast.NistP.OverScript.substDrop.k_eq.trans substDrop_eq

fast_copy runFor fits

theorem piece {m : Nat} {cx : Ctx m} {l r s t fs} (h : Link.Fast.NistP.OverScript.runFor.k cx l s = some t)
    (k : run cx r t.1 t.2 = some fs) : run cx (l ++ r) s.1 s.2 = some fs := by
  rw [Link.Fast.NistP.OverScript.runFor.k_eq] at h
  exact (run_append h).trans k

theorem proves_of {sc : Script} {m m' n a b t given claims s cx s₀ l fs} (hm : m = m') (ht : flat t = some s)
    (hc : context m' n a b s sc.ghost = cx) (h₀ : first s given = s₀) (hl : l = sc.cmds) (h : run cx l s₀.1 s₀.2 = some fs)
    (e : Link.Fast.NistP.OverScript.fits.k m' n s sc.ghost sc.more claims fs = true) :
    sc.proves m n a b t given claims = true := by
  subst hm hc h₀ hl
  rw [Link.Fast.NistP.OverScript.fits.k_eq, fits, Bool.and_eq_true] at e
  rw [Script.proves, checkChain, ht]
  simp only [check, context, first] at h ⊢
  rw [h, e.1]
  exact e.2

open Lean Meta Elab Link Link.Write

elab "script% " file:str : term => do
  let text ← Isa.readSource file.getString
  M.run (unsafe write (mkConst ``Script) (Script.read text))

unsafe def prove (e : Lean.Expr) : M Lean.Expr := do
  let (``Script.proves, #[sc, m, n, a, b, t, given, claims]) := e.getAppFnArgs | throwError "over_script: not a script"
  let (m', hm) ← valueOf m
  let some s ← eval (Option Slp) (mkApp (mkConst ``flat) t) | throwError "over_script: not a chain"
  let s ← write (mkConst ``Slp) s
  let ht ← byRfl "chain" (mkApp (mkConst ``flat) t) (← mkSome (mkConst ``Slp) s)
  let (cx, hc) ← valueOf (mkApp6 (mkConst ``context) m' n a b s (mkApp (mkConst ``Script.ghost) sc))
  let (s₀, h₀) ← valueOf (mkApp2 (mkConst ``first) s given)
  let (state, cmd) := (← inferType s₀, mkConst ``Cmd)
  let mut cur := s₀
  let mut done := #[]
  for l in (← eval Script sc).cmds.toChunks 4 do
    let l ← write (mkApp (mkConst ``List [0]) cmd) l
    let some next ← eval (Option (List Fact × Nat)) (mkApp4 (mkConst ``runFor) m' cx l cur) | throwError "over_script: a command fails"
    let next ← write state next
    done := done.push (cur, l, next, ← byRfl "piece" (mkApp4 (mkConst ``Fast.NistP.OverScript.runFor.k) m' cx l cur) (← mkSome state next))
    cur := next
  let fs ← mkAppM ``Prod.fst #[cur]
  let mut rest := mkApp (mkConst ``List.nil [0]) cmd
  let mut prf ← mkEqRefl (← mkSome (← inferType fs) fs)
  for (x, l, y, h) in done.reverse do
    prf := mkAppN (mkConst ``piece) #[m', cx, l, rest, x, y, fs, h, prf]
    rest ← mkAppM ``HAppend.hAppend #[l, rest]
  let part (f : Name) := mkApp (mkConst f) sc
  return mkAppN (mkConst ``proves_of) #[sc, m, m', n, a, b, t, given, claims, s, cx, s₀, rest, fs, hm, ht, hc, h₀,
    ← byRfl "steps" rest (part ``Script.cmds), prf,
    ← byRfl "end" (mkAppN (mkConst ``Fast.NistP.OverScript.fits.k) #[m', n, s, part ``Script.ghost, part ``Script.more, claims, fs]) (mkConst ``true)]

elab "over_script" : tactic => Tactic.liftMetaFinishingTactic fun g => do
  let some (_, e, _) := (← instantiateMVars (← g.getType)).cleanupAnnotations.eq? | throwError "over_script: not an equation"
  g.assign (← M.run (unsafe prove e))

end NistP.OverScript
