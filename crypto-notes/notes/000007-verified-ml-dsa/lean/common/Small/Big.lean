import Small.Stmt
import Lang.HeapDef
/-! Runs on the heap without fault, as a relation. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang

/-- none: the call has ended. -/
abbrev End := Option St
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
def Then (t1 : Events) (r1 : End) (Q : St → Events → End → Prop) (t : Events) (r : End) : Prop :=
  match r1 with
  | none => t = t1 ∧ r = none
  | some s => ∃ t2, Q s t2 r ∧ t = t1 ++ t2
def Iter (B : Nat → St → Events → End → Prop) : Nat → Nat → St → Events → End → Prop
  | 0, _, s, t, r => t = [] ∧ r = some s
  | n + 1, j, s, t, r => ∃ t1 r1, B j s t1 r1 ∧ Then t1 r1 (Iter B n (j + 1)) t r
def _root_.MlDsa.Lang.St.setO (s : St) (x : Option Nat) (v : Nat) : St := match x with | some x => s.set x v | none => s
/-- The places and the state of a callee. -/
def inner (g : Head) (rs : List Region) (s : St) : Places := rs ++ fresh s.arrs.size g.locals
def entered (g : Head) (vs : List Nat) (s : St) : St := ⟨(g.frame vs []).vars, s.arrs ++ (g.frame vs []).arrs⟩
def left (s t : St) : St := ⟨s.vars, t.arrs.extract 0 s.arrs.size⟩

variable (O : Oracle)
def Big : Stmt → Places → St → Events → End → Prop
  | .skip, _, s, t, r => t = [] ∧ r = some s
  | .seq a b, ρ, s, t, r => ∃ t1 r1, Big a ρ s t1 r1 ∧ Then t1 r1 (Big b ρ) t r
  | .set x e, ρ, s, t, r => ∃ v, e.eval (ρ.view s) = some v ∧ t = [.leak (e.leak (ρ.view s))] ∧ r = some (s.set x v)
  | .put a i e, ρ, s, t, r => ∃ j v t1, Shown (ρ.view s) i j t1 ∧ e.eval (ρ.view s) = some v ∧ j < (ρ.at a).len ∧
      t = t1 ++ [.leak (e.leak (ρ.view s))] ∧ r = some (s.change (ρ.at a).a (wr · ((ρ.at a).off + j) v))
  | .ite c a b, ρ, s, t, r => ∃ v t1 t2, Shown (ρ.view s) c v t1 ∧ (if v = 0 then Big b ρ s t2 r else Big a ρ s t2 r) ∧ t = t1 ++ t2
  | .for i lo hi body, ρ, s, t, r => ∃ l h t1 t2 t3, Shown (ρ.view s) lo l t1 ∧ Shown (ρ.view s) hi h t2 ∧
      Iter (fun j s => Big body ρ (s.set i j)) (h - l) l s t3 r ∧ t = t1 ++ (t2 ++ t3)
  | .call g body res x args arrs, ρ, s, t, r => ∃ vs rs t1 t2 t3 r3 t4, Vals (ρ.view s) args vs t1 ∧ Regs (ρ.view s) arrs rs t2 ∧
      g.fits vs.length (rs.map (·.len)) = true ∧ Big body (inner g (rs.map ρ.ptr) s) (entered g vs s) t3 r3 ∧
      Then t3 r3 (fun u t' r' => ∃ v, res.eval ((inner g (rs.map ρ.ptr) s).view u) = some v ∧
        t' = [.leak (res.leak ((inner g (rs.map ρ.ptr) s).view u))] ∧ r' = some ((left s u).setO x v)) t4 r ∧
      t = t1 ++ (t2 ++ t4)
  | .xof d dst parts, ρ, s, t, r => ∃ rs q t1, Regs (ρ.view s) (parts ++ [dst]) (rs ++ [q]) t1 ∧ rs.length = parts.length ∧
      t = t1 ++ [.hash d (rs.map (·.len)) q.len] ∧
      r = some (s.write (ρ.ptr q) (stream O d (rs.flatMap fun r => (s.read (ρ.ptr r)).toList) q.len).toArray)
  | .reveal x e, ρ, s, t, r => ∃ v, e.eval (ρ.view s) = some v ∧ t = [.leak (e.leak (ρ.view s)), .reveal [v]] ∧ r = some (s.set x v)
  | .reveals y z, ρ, s, t, r => ∃ a b t1 t2, Reg (ρ.view s) y a t1 ∧ Reg (ρ.view s) z b t2 ∧ a.len = b.len ∧
      t = t1 ++ (t2 ++ [.reveal ((copy (ρ.ptr a) (ρ.ptr b) s).read (ρ.ptr a)).toList]) ∧ r = some (copy (ρ.ptr a) (ρ.ptr b) s)
  | .reply y z, ρ, s, t, r => ∃ a b t1 t2, Reg (ρ.view s) y a t1 ∧ Reg (ρ.view s) z b t2 ∧
      t = t1 ++ (t2 ++ [.reply (s.read (ρ.ptr a)).toList (s.read (ρ.ptr b)).toList]) ∧ r = some s
  | .stop, _, _, t, r => t = [] ∧ r = none

end Small
