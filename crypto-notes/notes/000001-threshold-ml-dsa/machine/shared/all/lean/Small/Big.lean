import Small.Stmt
import Lang.HeapDef
/-! Runs on the heap without fault, cut at the first commit that fails, as a relation. -/
namespace Small
open Threshold Threshold.Processor
open Lang

/-- State and number of commits; none: the call has ended. -/
abbrev End := Option (St × Nat)
def Shown (s : St) (e : Expr) (v : Nat) (t : Events) : Prop := e.eval s = some v ∧ t = [.leak (e.leak s), .leak [v]]
def Reg (s : St) (y : Slice) (r : Region) (t : Events) : Prop :=
  ∃ t1 t2, Shown s y.off r.off t1 ∧ Shown s y.len r.len t2 ∧ r.a = y.a ∧ r.off + r.len ≤ (s.arr y.a).size ∧ t = t1 ++ t2
def Regs (s : St) : List Slice → List Region → Events → Prop
  | [], rs, t => rs = [] ∧ t = []
  | y :: ys, rs, t => ∃ r rs' t1 t2, Reg s y r t1 ∧ Regs s ys rs' t2 ∧ rs = r :: rs' ∧ t = t1 ++ t2
def Vals (s : St) : List Expr → List Nat → Events → Prop
  | [], vs, t => vs = [] ∧ t = []
  | e :: es, vs, t => ∃ v vs' t', e.eval s = some v ∧ Vals s es vs' t' ∧ vs = v :: vs' ∧ t = .leak (e.leak s) :: t'
/-- After the events t1 and the end r1 comes Q, if the call goes on. -/
def Then (t1 : Events) (r1 : End) (Q : St → Nat → Events → End → Prop) (t : Events) (r : End) : Prop :=
  match r1 with
  | none => t = t1 ∧ r = none
  | some (s, k) => ∃ t2, Q s k t2 r ∧ t = t1 ++ t2
def Iter (B : Nat → St → Nat → Events → End → Prop) : Nat → Nat → St → Nat → Events → End → Prop
  | 0, _, s, k, t, r => t = [] ∧ r = some (s, k)
  | n + 1, j, s, k, t, r => ∃ t1 r1, B j s k t1 r1 ∧ Then t1 r1 (Iter B n (j + 1)) t r
def _root_.Threshold.Lang.St.setO (s : St) (x : Option Nat) (v : Nat) : St := match x with | some x => s.set x v | none => s
/-- The places and the state of a callee. -/
def inner (g : Head) (rs : List Region) (s : St) : Places := rs ++ fresh s.arrs.size g.locals
def entered (g : Head) (vs : List Nat) (s : St) : St := ⟨(g.frame vs []).vars, s.arrs ++ (g.frame vs []).arrs⟩
def left (s t : St) : St := ⟨s.vars, t.arrs.extract 0 s.arrs.size⟩

variable (O : Oracle) (dur : Nat → Bool)
def Big : Stmt → Places → St → Nat → Events → End → Prop
  | .skip, _, s, k, t, r => t = [] ∧ r = some (s, k)
  | .seq a b, ρ, s, k, t, r => ∃ t1 r1, Big a ρ s k t1 r1 ∧ Then t1 r1 (Big b ρ) t r
  | .set x e, ρ, s, k, t, r => ∃ v, e.eval (ρ.view s) = some v ∧ t = [.leak (e.leak (ρ.view s))] ∧ r = some (s.set x v, k)
  | .put a i e, ρ, s, k, t, r => ∃ j v t1, Shown (ρ.view s) i j t1 ∧ e.eval (ρ.view s) = some v ∧ j < (ρ.at a).len ∧
      t = t1 ++ [.leak (e.leak (ρ.view s))] ∧ r = some (s.change (ρ.at a).a (wr · ((ρ.at a).off + j) v), k)
  | .ite c a b, ρ, s, k, t, r => ∃ v t1 t2, Shown (ρ.view s) c v t1 ∧ (if v = 0 then Big b ρ s k t2 r else Big a ρ s k t2 r) ∧ t = t1 ++ t2
  | .for i lo hi body, ρ, s, k, t, r => ∃ l h t1 t2 t3, Shown (ρ.view s) lo l t1 ∧ Shown (ρ.view s) hi h t2 ∧
      Iter (fun j s => Big body ρ (s.set i j)) (h - l) l s k t3 r ∧ t = t1 ++ (t2 ++ t3)
  | .call g body res x args arrs, ρ, s, k, t, r => ∃ vs rs t1 t2 t3 r3 t4, Vals (ρ.view s) args vs t1 ∧ Regs (ρ.view s) arrs rs t2 ∧
      g.fits vs.length (rs.map (·.len)) = true ∧ Big body (inner g (rs.map ρ.ptr) s) (entered g vs s) k t3 r3 ∧
      Then t3 r3 (fun u k' t' r' => ∃ v, res.eval ((inner g (rs.map ρ.ptr) s).view u) = some v ∧
        t' = [.leak (res.leak ((inner g (rs.map ρ.ptr) s).view u))] ∧ r' = some ((left s u).setO x v, k')) t4 r ∧
      t = t1 ++ (t2 ++ t4)
  | .xof d dst parts, ρ, s, k, t, r => ∃ rs q t1, Regs (ρ.view s) (parts ++ [dst]) (rs ++ [q]) t1 ∧ rs.length = parts.length ∧
      t = t1 ++ [.hash d (rs.map (·.len)) q.len] ∧
      r = some (s.write (ρ.ptr q) (stream O d (rs.flatMap fun r => (s.read (ρ.ptr r)).toList) q.len).toArray, k)
  | .reveal x e, ρ, s, k, t, r => ∃ v, e.eval (ρ.view s) = some v ∧ t = [.leak (e.leak (ρ.view s)), .reveal [v]] ∧ r = some (s.set x v, k)
  | .reveals y z, ρ, s, k, t, r => ∃ a b t1 t2, Reg (ρ.view s) y a t1 ∧ Reg (ρ.view s) z b t2 ∧ a.len = b.len ∧
      t = t1 ++ (t2 ++ [.reveal ((copy (ρ.ptr a) (ρ.ptr b) s).read (ρ.ptr a)).toList]) ∧ r = some (copy (ρ.ptr a) (ρ.ptr b) s, k)
  | .commit y z c, ρ, s, k, t, r => ∃ a b t1 t2, Reg (ρ.view s) y a t1 ∧ Reg (ρ.view s) z b t2 ∧ a.len = b.len ∧
      if dur k then
        t = t1 ++ (t2 ++ [.commit (((copy (ρ.ptr a) (ρ.ptr b) s).read (ρ.at a.a)).toList, ((copy (ρ.ptr a) (ρ.ptr b) s).read (ρ.at c)).toList)]) ∧
          r = some (copy (ρ.ptr a) (ρ.ptr b) s, k + 1)
      else t = t1 ++ t2 ∧ r = none
  | .reply y z, ρ, s, k, t, r => ∃ a b t1 t2, Reg (ρ.view s) y a t1 ∧ Reg (ρ.view s) z b t2 ∧
      t = t1 ++ (t2 ++ [.reply (s.read (ρ.ptr a)).toList (s.read (ρ.ptr b)).toList]) ∧ r = some (s, k)
  | .stop, _, _, _, t, r => t = [] ∧ r = none

end Small
