import NistP.Kernel.FlatRun
import NistP.Machine.Strict.SafeFind
/-! # A checker, in pieces for the kernel -/
namespace Isa.Safe.Watched
open NistP
open Lean Meta NistP.Kernel Isa.Kernel Isa.Core X86

/-- Jobs that go through, in the place of what `findAll` finds. -/
noncomputable def findAll.chosen (p : Program) (_text : String) (entries : List (String × List Arg × Nat × Bool)) : Except String (List XJob) :=
  @Classical.epsilon _ ⟨.ok []⟩ fun r => r.toOption.any (fun xs => checkAll (tables p) [] xs &&
    entries.all fun e => xs.any fun x => topOk p e.1 e.2.1 e.2.2.1 e.2.2.2 (x.j.u, x.A)) = true

def found (p : Program) (text : String) (entries : List (String × List Arg × Nat × Bool)) : List XJob :=
  (findAll p text entries).toOption.getD []

@[kernel_rule] theorem strictLibrary_rule {p text entries xs t} (_ : Hint (found p text entries) xs) (a : tables p = t)
    (h : checkAll t [] xs = true) (k : (entries.all fun e => xs.any fun x => topOk p e.1 e.2.1 e.2.2.1 e.2.2.2 (x.j.u, x.A)) = true)
    (e : @findAll = @findAll.chosen) : strictLibrary p text entries = true := by
  subst a
  have := @Classical.epsilon_spec_aux _ ⟨.ok []⟩ (fun r : Except String (List XJob) => r.toOption.any (fun xs => checkAll (tables p) [] xs &&
    entries.all fun e => xs.any fun x => topOk p e.1 e.2.1 e.2.2.1 e.2.2.2 (x.j.u, x.A)) = true) ⟨.ok xs, and_rule h k⟩
  unfold strictLibrary
  rw [e, findAll.chosen]
  revert this
  generalize @Classical.epsilon (Except String (List XJob)) _ _ = r
  cases r with
  | error _ => nofun
  | ok _ => exact id

def jobX (t : Cfg) : List (Sum × Ann) × List XJob → Option (List (Sum × Ann) × List XJob)
  | (_, []) => none
  | (done, x :: r) => bif x.uses.all (done.contains ·) && checkWith t x then some ((x.j.u, x.A) :: done, r) else none

theorem iter_jobX {t} : ∀ {l done s}, iter (jobX t) l.length (done, l) = some s → checkAll t done l = true
  | [], _, _, _ => rfl
  | x :: r, done, s, h => by
    simp only [List.length_cons, iter, jobX, checkAll] at h ⊢
    cases c : x.uses.all (done.contains ·) && checkWith t x <;> rw [c] at h
    · cases h
    · exact iter_jobX h

@[kernel_rule] theorem checkAll_rule {t done l s} (h : iter (jobX t) l.length (done, l) = some s) : checkAll t done l = true := iter_jobX h

def oneX (X : XC) (T : XS) : Option XS :=
  match stepX X T with
  | some [T'] => some T'
  | _ => none

theorem runX_steps {X m} : ∀ {k n T T' r}, m + k = n → iter (oneX X) k T = some T' → runX X m T' = r → runX X n T = r
  | 0, _, _, _, _, e, h, b => by cases h; exact e ▸ b
  | k + 1, _, T, T', _, e, h, b => by
    rw [iter] at h
    cases c : oneX X T with
    | none => rw [c] at h; cases h
    | some U =>
      rw [c] at h
      have f : stepX X T = some [U] := by
        unfold oneX at c
        split at c
        · rename_i V f; cases c; exact f
        · cases c
      rw [← e, ← Nat.add_assoc, runX, f]
      exact runX_steps rfl h b

def singles (X : XC) : Nat → XS → Nat → Nat
  | 0, _, k => k
  | n + 1, T, k => match oneX X T with | some T' => singles X n T' (k + 1) | none => k

/-- The steps with one outcome as a loop. -/
unsafe def runXHandler : Handler := fun prove g e => do
  let #[c, n, s] := e.getAppArgs | return false
  let nat := mkConst ``Nat
  let (o, cost) ← costOf nat (mkApp4 (mkConst ``singles) c n s (mkRawNatLit 0))
  let k : Nat := unsafeCast o
  if k < 2 || cost < kernel.budget.get (← getOptions) then return false
  let total : Nat := unsafeCast (← evalObj nat n)
  let some (_, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  let s' ← mkFreshExprMVar (mkConst ``XS)
  let a ← mkFreshExprMVar (← mkEq (mkApp4 (mkConst ``iter) (mkConst ``XS) (mkApp (mkConst ``oneX) c) (mkRawNatLit k) s) (← mkAppM ``some #[s']))
  prove a.mvarId!
  let m := mkRawNatLit (total - k)
  let b ← mkFreshExprMVar (← mkEq (mkApp3 (mkConst ``runX) c m (← instantiateMVars s')) v)
  prove b.mvarId!
  g.assign (mkAppN (mkConst ``runX_steps) #[c, m, mkRawNatLit k, n, s, s', v, ← byRfl (← mkAdd m (mkRawNatLit k)) n, a, b])
  return true

initialize handlers.modify (·.insert ``runX (unsafe runXHandler))

kernelize checkWith
kernelize jobX
kernelize oneX

end Isa.Safe.Watched
