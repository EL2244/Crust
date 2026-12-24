import Lang.Trace
/-! The program logic: definitions. States are two lists, of the values of variables and of the arrays. -/
namespace Threshold.Lang

abbrev Vec := Array Nat
abbrev Post := List Nat → List Vec → Events → Prop

def St.of (vs : List Nat) (as : List Vec) : St := ⟨vs.toArray, as.toArray⟩

/-- c runs without leaving Q, or ends the call with events in H. -/
@[irreducible] def wp (O : Oracle) (c : Stmt) (vs : List Nat) (as : List Vec) (tr : Events) (Q : Post) (H : Events → Prop) : Prop :=
  match den O c (St.of vs as) tr with
  | (some s, tr') => Q s.vars.toList s.arrs.toList tr'
  | (none, tr') => H tr'

/-- All entries are below b. -/
def Bnd (a : Vec) (b : Nat) : Prop := ∀ i, rd a i < b
def rotl (w : W) (x n : Nat) : Nat := x <<< n % w.lim ||| x >>> (w.bits - n)
def cat : List Vec → Bytes
  | [] => []
  | [b] => b.toList
  | b :: bs => b.toList ++ cat bs

def Val (vs : List Nat) (as : List Vec) (e : Expr) (v : Nat) : Prop := e.eval (St.of vs as) = some v
inductive Vals (vs : List Nat) (as : List Vec) : List Expr → List Nat → Prop
  | nil : Vals vs as [] []
  | cons {e v es xs} : Val vs as e v → Vals vs as es xs → Vals vs as (e :: es) (v :: xs)
/-- The slice x is the region r, within bounds, and holds b. -/
def Reg (vs : List Nat) (as : List Vec) (x : Slice) (r : Region) (b : Vec) : Prop :=
  r.a = x.a ∧ Val vs as x.off r.off ∧ Val vs as x.len r.len ∧ r.off + r.len ≤ (as.getD r.a #[]).size ∧
    slice (as.getD r.a #[]) r.off r.len = b
inductive Regs (vs : List Nat) (as : List Vec) : List Slice → List Region → List Vec → Prop
  | nil : Regs vs as [] [] []
  | cons {x r b xs rs bs} : Reg vs as x r b → Regs vs as xs rs bs → Regs vs as (x :: xs) (r :: rs) (b :: bs)
inductive Fits : List Arr → List Region → Prop
  | nil : Fits [] []
  | any {p r ps rs} : p.size = none → Fits ps rs → Fits (p :: ps) (r :: rs)
  | fix {p r ps rs k} : p.size = some k → r.len = k → Fits ps rs → Fits (p :: ps) (r :: rs)

/-- The statement writes only variables of xs and arrays of ys. -/
def Stmt.setsIn (xs ys : List Nat) : Stmt → Bool
  | .skip | .stop | .reply .. => true
  | .seq a b | .ite _ a b => a.setsIn xs ys && b.setsIn xs ys
  | .set x _ | .reveal x _ => xs.contains x
  | .put a .. => ys.contains a
  | .for i _ _ b => xs.contains i && b.setsIn xs ys
  | .call h _ _ x _ arrs => x.all xs.contains && (h.params.zip arrs).all fun (p, s) => !p.out || ys.contains s.a
  | .xof _ dst _ | .reveals dst _ | .commit dst .. => ys.contains dst.a

/-- P for all values of the variables xs. -/
def HavocV : List Nat → List Nat → (List Nat → Prop) → Prop
  | [], vs, P => P vs
  | x :: xs, vs, P => ∀ v, HavocV xs (vs.set x v) P
/-- P for all contents of the arrays ys. -/
def HavocA : List Nat → List Vec → (List Vec → Prop) → Prop
  | [], as, P => P as
  | y :: ys, as, P => ∀ b : Vec, b.size = (as.getD y #[]).size → HavocA ys (as.set y b) P
/-- P for all lists of arrays of these sizes. -/
def Fresh : List Nat → (List Vec → Prop) → Prop
  | [], P => P []
  | n :: ns, P => ∀ b : Vec, b.size = n → Fresh ns fun l => P (b :: l)
def unroll (O : Oracle) (i : Nat) (body : Stmt) (H : Events → Prop) : Nat → Nat → Post → Post
  | 0, _, Q => Q
  | n + 1, k, Q => fun vs as tr => wp O body (vs.set i k) as tr (unroll O i body H n (k + 1) Q) H

def Head.frameV (h : Head) (vs : List Nat) : List Nat := vs ++ List.replicate (h.vars.length - h.nargs) 0
def Head.frameA (h : Head) (as : List Vec) : List Vec := as ++ h.locals.map fun l => zeros (l.size.getD 0)
/-- The arrays at parameters marked out. -/
def outsOf : List Arr → List Vec → List Vec
  | p :: ps, a :: as => bif p.out then a :: outsOf ps as else outsOf ps as
  | _, _ => []
def outLens : List Arr → List Region → List Nat
  | p :: ps, r :: rs => bif p.out then r.len :: outLens ps rs else outLens ps rs
  | _, _ => []
def backL : List Arr → List Region → List Vec → List Vec → List Vec
  | p :: ps, r :: rs, outs, as =>
    bif p.out then backL ps rs outs.tail (as.set r.a (splice (as.getD r.a #[]) r.off (outs.headD #[]))) else backL ps rs outs as
  | _, _, _, as => as
def setOpt (vs : List Nat) : Option Nat → Nat → List Nat
  | some x, v => vs.set x v
  | none, _ => vs

/-- Contract of a procedure without events: on scalars xs and arrays bs it ends with a result r and written arrays out 0,
out 1, ... (in the order of the parameters marked mut) that meet post. -/
def Proc.Does (p : Proc) (O : Oracle) (xs : List Nat) (bs : List Vec) (post : Nat → (Nat → Vec) → Prop) : Prop :=
  ∀ tr, wp O p.body (p.head.frameV xs) (p.head.frameA bs) tr
    (fun vs as tr' => tr' = tr ∧ ∃ r, Val vs as p.res r ∧ post r fun j => (outsOf p.head.params as).getD j #[]) fun _ => False
/-- Contract of a procedure that reveals: ms are its events. -/
def Proc.Shows (p : Proc) (O : Oracle) (xs : List Nat) (bs : List Vec) (post : Nat → (Nat → Vec) → Events → Prop) : Prop :=
  ∀ tr, wp O p.body (p.head.frameV xs) (p.head.frameA bs) tr
    (fun vs as tr' => ∃ ms, tr' = tr ++ ms ∧ ∃ r, Val vs as p.res r ∧ post r (fun j => (outsOf p.head.params as).getD j #[]) ms)
    fun _ => False
/-- Contract of an entry on arrays bs: its events without leakage meet P. -/
def Proc.Gives (p : Proc) (O : Oracle) (bs : List Vec) (P : Events → Prop) : Prop :=
  wp O p.body (p.head.frameV []) (p.head.frameA bs) [] (fun _ _ tr => P tr) P

end Threshold.Lang
