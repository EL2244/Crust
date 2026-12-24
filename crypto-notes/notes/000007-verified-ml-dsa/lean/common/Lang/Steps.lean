import Lang.StepsDef
/-! A static bound on the work of a call, by upper bounds on variables, lengths of arrays and their entries. -/
namespace MlDsa.Lang

/-- Bounds on the lengths and the entries of the arrays of a frame, and the largest words of its variables and arrays. -/
structure Caps where
  lens : List Nat
  ents : List Nat
  caps : List Nat
  decl : List Nat

def allOnes (n : Nat) : Nat := 2 ^ (n.log2 + 1) - 1
/-- a, b: bounds on the operands; the second operand is at least lo. -/
def Op.top (w : W) (a b lo : Nat) : Op → Nat
  | .add => min (a + b) (w.lim - 1)
  | .sub => a - lo
  | .mul => min (a * b) (w.lim - 1)
  | .shl => min (a * 2 ^ min b 64) (w.lim - 1)
  | .wadd | .wsub | .wmul | .wshl => w.lim - 1
  | .mulhi => a * b / w.lim
  | .and | .mod => min a b
  | .or | .xor => allOnes (max a b)
  | .shr => a / 2 ^ min lo 64
  | .rotl => allOnes (max (w.lim - 1) a)
  | .div => a / max lo 1
  | .lt | .le | .eq | .ne => 1
def Expr.bot : Expr → Nat | .lit n => n | _ => 0
def Table.top (T : Table) : Nat := T.data.toList.foldl max 0
def Expr.top (A : Caps) (Γ : List Nat) : Expr → Nat
  | .lit n => n
  | .var x => Γ.getD x 0
  | .len a => A.lens.getD a 0
  | .get a _ => A.ents.getD a 0
  | .tab T _ => T.top
  | .bin op w a b => op.top w (a.top A Γ) (b.top A Γ) b.bot
  | .sel _ a b => max (a.top A Γ) (b.top A Γ)
  | .low w e | .fit w e => min (e.top A Γ) (w.lim - 1)
/-- The bounds where the condition is not zero. -/
def Expr.granted (A : Caps) : Expr → List Nat → List Nat
  | .bin .and _ a b, Γ => b.granted A (a.granted A Γ)
  | .bin .lt _ (.var x) e, Γ => Γ.set x (min (Γ.getD x 0) (e.top A Γ))
  | _, Γ => Γ
/-- A bound on hi - lo. -/
def loopGap (A : Caps) (Γ : List Nat) : Expr → Expr → Nat
  | .var x, .bin .add w (.var y) e => if x = y then e.top A Γ else (Expr.bin .add w (.var y) e).top A Γ
  | lo, hi => hi.top A Γ - lo.bot
def Slice.top (A : Caps) (Γ : List Nat) (x : Slice) : Nat := min (x.len.top A Γ) (A.lens.getD x.a 0)
def Slice.steps (A : Caps) (Γ : List Nat) (x : Slice) : Nat := x.off.nodes + x.len.nodes + x.top A Γ

/-- Evaluation before use, for the kernel. -/
def atOnce {α : Type} (n : Nat) (k : Nat → α) : α := match n with | 0 => k 0 | m + 1 => k (m + 1)
def allAtOnce {α : Type} : List Nat → (List Nat → α) → α
  | [], k => k []
  | a :: l, k => atOnce a fun a => allAtOnce l fun l => k (a :: l)

def underTop : List Nat → List Nat → Bool
  | a :: l, b :: k => a ≤ b && underTop l k
  | [], _ => true
  | _, [] => false
def joinTop : List Nat → List Nat → List Nat
  | a :: l, b :: k => max a b :: joinTop l k
  | l, [] => l
  | [], k => k
def bindVar (Γ : List Nat) (x v n : Nat) : Option (Nat × List Nat) :=
  if x < Γ.length then atOnce v fun v => allAtOnce (Γ.set x v) fun Γ => some (n, Γ) else none
/-- The guess for the variables that a statement assigns. -/
def Stmt.widen (caps : List Nat) : Stmt → List Nat → List Nat
  | .seq a b, Γ | .ite _ a b, Γ => b.widen caps (a.widen caps Γ)
  | .for i _ _ b, Γ => b.widen caps (Γ.set i (caps.getD i 0))
  | .set x _, Γ | .reveal x _, Γ | .call _ _ _ (some x) _ _, Γ => Γ.set x (caps.getD x 0)
  | _, Γ => Γ
def Head.lim (h : Head) (lens ents : List Nat) : Caps :=
  ⟨lens ++ h.locals.map (·.size.getD 0), ents ++ h.locals.map (·.w.lim - 1), h.vars.map (·.w.lim - 1),
    (h.params ++ h.locals).map (·.w.lim - 1)⟩
def Head.start (h : Head) (vs : List Nat) : List Nat := vs ++ List.replicate (h.vars.length - h.nargs) 0
def frameWords (A : Caps) (Γ : List Nat) : Nat := Γ.length + (A.lens.map (1 + ·)).sum

/-- A bound on the work, and bounds on the variables afterwards. -/
def steps : Stmt → Caps → List Nat → Option (Nat × List Nat)
  | .skip, _, Γ | .stop, _, Γ => some (1, Γ)
  | .seq a b, A, Γ => (steps a A Γ).bind fun x => (steps b A x.2).bind fun y => atOnce (x.1 + y.1) fun n => some (n, y.2)
  | .set x e, A, Γ => bindVar Γ x (e.top A Γ) (1 + e.nodes)
  | .reveal x e, A, Γ => bindVar Γ x (max (e.top A Γ) (A.caps.getD x 0)) (1 + e.nodes)
  | .put a i e, A, Γ => if e.top A Γ ≤ A.ents.getD a 0 then some (1 + i.nodes + e.nodes, Γ) else none
  | .ite c a b, A, Γ => (steps a A (c.granted A Γ)).bind fun x => (steps b A Γ).bind fun y =>
      allAtOnce (joinTop x.2 y.2) fun Δ => some (1 + c.nodes + max x.1 y.1, Δ)
  | .for i lo hi b, A, Γ => atOnce (hi.top A Γ) fun u => allAtOnce (b.widen A.caps (Γ.set i (max u (Γ.getD i 0)))) fun Δ =>
      (bindVar Δ i u 0).bind fun z => (steps b A z.2).bind fun x =>
        if underTop Γ Δ && underTop x.2 Δ then some (1 + lo.nodes + hi.nodes + loopGap A Γ lo hi * (1 + x.1), Δ) else none
  | .call h b res x args arrs, A, Γ => allAtOnce (arrs.map (·.top A Γ)) fun lens => allAtOnce (arrs.map fun y => A.ents.getD y.a 0) fun ents =>
      allAtOnce (args.map (·.top A Γ)) fun vs => (steps b (h.lim lens ents) (h.start vs)).bind fun y =>
        let n := 1 + res.nodes + (args.map (·.nodes)).sum + (arrs.map (·.steps A Γ)).sum +
          frameWords (h.lim lens ents) (h.start vs) + y.1
        match x with
        | some x => bindVar Γ x (res.top (h.lim lens ents) y.2) n
        | none => some (n, Γ)
  | .xof _ y ys, A, Γ => if 255 ≤ A.ents.getD y.a 0 then some ((1 + y.steps A Γ / 64) * (64 + (ys.map (·.steps A Γ)).sum), Γ) else none
  | .reveals y z, A, Γ => if max (A.ents.getD z.a 0) (A.decl.getD y.a 0) ≤ A.ents.getD y.a 0 then
      some (1 + y.steps A Γ + z.steps A Γ, Γ) else none
  | .reply y z, A, Γ => some (1 + y.steps A Γ + z.steps A Γ, Γ)

/-- For four strings of at most L bytes. -/
def Proc.stepsAt (p : Proc) (L : Nat) : Option Nat :=
  let A := p.head.lim (List.replicate 4 L) (List.replicate 4 255)
  (steps p.body A (p.head.start [])).map fun x => frameWords A (p.head.start []) + x.1
def Proc.steps (p : Proc) : Option Nat := p.stepsAt (2 ^ 32)

end MlDsa.Lang
