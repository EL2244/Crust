import Lang.Syntax
/-! The check for constant time: two levels, true for secret. Conditions, bounds, addresses, lengths, shift amounts and
operands of divisions are public, and secret factors of 64-bit products are below 2^32. A callee is checked at the level of its actual arguments. -/
namespace Threshold.Lang

def Lab.at (hi : Bool) : Lab → Bool | .pub => false | .any => hi | .sec => true
/-- The levels of a list of labels as the bits of a number (quick to read for the kernel). -/
def mask (hi : Bool) : List Lab → Nat
  | [] => 0
  | l :: ls => Nat.add (Nat.mul 2 (mask hi ls)) (cond (l.at hi) 1 0)
def level (hi : Bool) (l : List Lab) (i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight (mask hi l) i) 1) 1

structure Levels where
  var : Nat → Bool
  arr : Nat → Bool
def Head.env (h : Head) (hi : Bool) : Levels :=
  ⟨level hi (h.vars.map (·.lab)), level hi ((h.params ++ h.locals).map (·.lab))⟩

/-- The value may depend on secrets. -/
def Expr.hi (Γ : Levels) : Expr → Bool
  | .lit _ | .len _ => false
  | .var x => Γ.var x
  | .get a i => Γ.arr a || i.hi Γ
  | .tab _ i => i.hi Γ
  | .bin _ _ a b => a.hi Γ || b.hi Γ
  | .sel c a b => c.hi Γ || a.hi Γ || b.hi Γ
  | .low _ e | .fit _ e => e.hi Γ

/-- Does the time of the operation depend on its first, its second operand? -/
def Op.first : Op → Bool | .div | .mod => true | _ => false
def Op.second : Op → Bool | .shl | .wshl | .shr | .rotl | .div | .mod => true | _ => false

/-- A product of 64-bit words reveals the upper halves of its operands. -/
def Op.wide (w : W) : Op → Bool | .mul | .wmul | .mulhi => w == .u64 | _ => false
/-- The value is below 2^32 in every state. -/
def Expr.narrow : Expr → Bool
  | .lit n => Nat.blt n (2 ^ 32)
  | .low w _ | .fit w _ => w != .u64
  | .sel _ a b => a.narrow && b.narrow
  | .bin op w a b => match op with
    | .lt | .le | .eq | .ne => true
    | .add | .mul | .shl | .wadd | .wsub | .wmul | .wshl => w != .u64
    | .and => a.narrow || b.narrow
    | _ => false
  | _ => false

/-- The leakage does not depend on secrets. -/
def Expr.ok (Γ : Levels) : Expr → Bool
  | .lit _ | .len _ | .var _ => true
  | .get _ i | .tab _ i => i.ok Γ && !i.hi Γ
  | .bin op w a b => a.ok Γ && b.ok Γ && !(op.first && a.hi Γ) && !(op.second && b.hi Γ) &&
      (!op.wide w || ((a.narrow || !a.hi Γ) && (b.narrow || !b.hi Γ)))
  | .sel c a b => c.ok Γ && a.ok Γ && b.ok Γ
  | .low _ e | .fit _ e => e.ok Γ
def Expr.pub (Γ : Levels) (e : Expr) : Bool := e.ok Γ && !e.hi Γ
def Slice.ok (Γ : Levels) (x : Slice) : Bool := x.off.pub Γ && x.len.pub Γ

/-- The level of a call: secret if a secret stands at a parameter that follows the call. -/
def anyVar (Γ : Levels) : List Var → List Expr → Bool
  | v :: vs, e :: es => (v.lab == .any && e.hi Γ) || anyVar Γ vs es
  | _, _ => false
def anyArr (Γ : Levels) : List Arr → List Slice → Bool
  | p :: ps, x :: xs => (p.lab == .any && Γ.arr x.a) || anyArr Γ ps xs
  | _, _ => false
/-- Scalar arguments j, j + 1, ... and slices j, j + 1, ... may rise into the callee. -/
def argsIn (Γ Δ : Levels) : Nat → List Expr → Bool
  | _, [] => true
  | j, e :: es => e.ok Γ && (!e.hi Γ || Δ.var j) && argsIn Γ Δ (j + 1) es
def arrsIn (Γ Δ : Levels) : Nat → List Slice → Bool
  | _, [] => true
  | j, x :: xs => x.ok Γ && (!Γ.arr x.a || Δ.arr j) && arrsIn Γ Δ (j + 1) xs
/-- Written arrays may rise on their way back. -/
def arrsOut (Γ Δ : Levels) : Nat → List Arr → List Slice → Bool
  | j, p :: ps, x :: xs => (!p.out || !Δ.arr j || Γ.arr x.a) && arrsOut Γ Δ (j + 1) ps xs
  | _, _, _ => true
def resOut (Γ Δ : Levels) (res : Expr) : Option Nat → Bool
  | some x => res.ok Δ && (!res.hi Δ || Γ.var x)
  | none => res.ok Δ
def callOk (Γ Δ : Levels) (h : Head) (res : Expr) (x : Option Nat) (args : List Expr) (arrs : List Slice) : Bool :=
  argsIn Γ Δ 0 args && arrsIn Γ Δ 0 arrs && arrsOut Γ Δ 0 h.params arrs && resOut Γ Δ res x

def Stmt.ok : Stmt → Levels → Bool
  | .skip, _ | .stop, _ => true
  | .seq a b, Γ => a.ok Γ && b.ok Γ
  | .set x e, Γ => e.ok Γ && (!e.hi Γ || Γ.var x)
  | .put a i e, Γ => i.pub Γ && e.ok Γ && (!e.hi Γ || Γ.arr a)
  | .ite c a b, Γ => c.pub Γ && a.ok Γ && b.ok Γ
  | .for _ lo hi body, Γ => lo.pub Γ && hi.pub Γ && body.ok Γ
  | .call h body res x args arrs, Γ =>
    bif anyVar Γ h.vars args || anyArr Γ h.params arrs
    then callOk Γ (h.env true) h res x args arrs && body.ok (h.env true)
    else callOk Γ (h.env false) h res x args arrs && body.ok (h.env false)
  | .xof _ dst parts, Γ => dst.ok Γ && parts.all (·.ok Γ) && (Γ.arr dst.a || parts.all (!Γ.arr ·.a))
  | .reveal _ e, Γ => e.ok Γ
  | .reveals dst src, Γ => dst.ok Γ && src.ok Γ
  | .commit dst src _, Γ => dst.ok Γ && src.ok Γ
  | .reply a b, Γ => a.ok Γ && b.ok Γ && !Γ.arr a.a

/-- The check of an entry: what is not labelled public is secret. -/
def Proc.checked (p : Proc) : Bool := p.body.ok (p.head.env true)
/-- An entry on pub, sec, inp, msg, priv, coins: it is checked, and sec, priv and coins are not labelled public. -/
def Proc.entryChecked (p : Proc) : Bool :=
  p.checked && (p.head.env true).arr 1 && (p.head.env true).arr 4 && (p.head.env true).arr 5

end Threshold.Lang
