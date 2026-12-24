import Small.Lower
/-! Statements and procedures. The events of the code follow from those of the statement; a number counts the commits. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

/-- The arrays of a procedure with a frame of its own: parameters in variables from v on, local arrays in the frame from off on. -/
def paramAcc : List Arr → Nat → List Acc × List Nat × Nat
  | [], v => ([], [], v)
  | a :: as, v => match a.size with
    | some k => let r := paramAcc as (v + 1); (⟨some v, 0, .lit k⟩ :: r.1, v :: r.2.1, r.2.2)
    | none => let r := paramAcc as (v + 2); (⟨some v, 0, .var (v + 1)⟩ :: r.1, v :: (v + 1) :: r.2.1, r.2.2)
def room (a : Arr) : Nat := (max 1 (a.size.getD 0 * nb a.w) + 15) / 16 * 16
def localAcc : List Arr → Nat → List Acc × Nat
  | [], off => ([], off)
  | a :: as, off => let r := localAcc as (off + room a); (⟨none, off, .lit (a.size.getD 0)⟩ :: r.1, r.2)
def sized : List Acc → List Arr → List Acc
  | c :: cs, a :: as => (match a.size with | some k => { c with len := .lit k } | none => c) :: sized cs as
  | _, _ => []
def passed : List (Nat × Nat) → List Arr → List Nat
  | r :: rs, a :: as => if a.size.isSome then r.1 :: passed rs as else r.1 :: r.2 :: passed rs as
  | _, _ => []
/-- An array that is written is passed once. -/
def once (ys : List Slice) (as : List Arr) : Bool := (ys.zip as).all fun (y, a) => !a.out || (ys.filter (·.a == y.a)).length == 1
/-- A scalar is revealed in the frame of this procedure. -/
def scalars : Stmt → Bool
  | .seq a b | .ite _ a b => scalars a || scalars b
  | .for _ _ _ b => scalars b
  | .reveal .. => true
  | _ => false
/-- The context of the body c of a procedure with head h, its first free variable, and the variables of its parameters. -/
def frameOf (C : Cfg) (top : Bool) (h : Head) (c : Stmt) : Option (Ctx × Nat × List Nat) := do
  let gap ← C.gap.lookup (key h.name)
  let (ps, vs, n) := paramAcc h.params (1 + h.vars.length)
  let (ls, size) := localAcc h.locals (gap + if scalars c then 16 else 0)
  pure (⟨h, 1, ps ++ ls, gap, size, top⟩, n, List.range (1 + h.nargs) ++ vs)
/-- In the frame at fp, with the array parameters at rs. -/
def Dyn.enter (d : Dyn) (fp : Nat) (y : Ctx) (rs : List Nat) : Dyn :=
  { d with fp := fp, ad := rs ++ (y.arr.drop rs.length).map (fp + ·.disp) }
def K.rounds (f : Nat → K Nat) : Nat → Nat → K Nat
  | 0, k => pure k
  | n + 1, k => do K.rounds f n (← f k)
abbrev Flow := Dyn → Nat → K Nat
def Flow.of (f : Dyn → K Unit) : Flow := fun d k => do f d; pure k

variable (C : Cfg)
/-- The test of a condition: code before it, the comparison, and the events. -/
def lowT (x : Ctx) (c : Expr) (n : Nat) : Option (Code × Cond × Opd × Opd × Words) :=
  match c with
  | .bin op _ u v => match cmpOf op with
    | some k => do
      let (p, u, n, f) ← lowE C x false u n
      let (q, v, _, g) ← lowE C x false v n
      pure (.seq p q, k, u, v, f.seq g)
    | none => do let (p, o, _, f) ← lowE C x false c n; pure (p, .ne, o, .lit 0, f)
  | c => do let (p, o, _, f) ← lowE C x false c n; pure (p, .ne, o, .lit 0, f)

/-- The code of a statement; it writes the variables of the procedure and those from n on. -/
def lowC : Stmt → Ctx → Nat → Option (Code × Flow)
  | .skip, _, _ => some (.skip, fun _ k => pure k)
  | .seq a b, x, n => do
    let (p, f) ← lowC a x n
    let (q, g) ← lowC b x n
    pure (.seq p q, fun d k => do g d (← f d k))
  | .set v e, x, n => do
    let (p, o, _, f) ← lowE C x false e n
    pure (.seq p (← assign x v (e.width x.h) o), .of f.run)
  | .put a i e, x, n => do
    let c ← x.acc a
    let s := sh (x.h.arr a).w
    guard (x.h.writable a ∧ fits x.h e (x.h.arr a).w)
    let (p, o, n, f) ← lowE C x true i n
    let (q, u, n, g) ← lowE C x false e n
    let (r, at_, _) := place C.both c.base c.disp s o (split i) n
    pure (.seq p (.seq q (.seq r (.ins (.put (2 ^ s) at_ u)))), .of fun d => do
      let j ← f.shown d; g.run d; K.put [d.ad.getD a 0 + j <<< s])
  | .ite c a b, x, n => do
    let (a, f) ← lowC a x n
    let (b, g) ← lowC b x n
    let (p, t, u, v, w) ← lowT C x c n
    pure (.seq p (.ite t u v a b), fun d k => do
      if (← w.shown d) = 0 then do K.put [0]; g d k else do K.put [1]; f d k)
  | .for i lo hi body, x, n => do
    let (p, l, n, f) ← lowE C x false lo n
    let (q, h, n, g) ← lowE C x false hi n
    let (b, e) ← lowC body x (n + 2)
    let c := counted n l h (n + 1) (.seq (← assign x i .u64 (.var n)) b)
    pure (.seq p (.seq q c.1), fun d k => do
      let l ← f.shown d; let h ← g.shown d
      c.2 l h; K.rounds (e d) (h - l) k)
  | .call g body res dst args arrs, x, n => do
    guard (args.length = g.nargs ∧ g.nargs ≤ g.vars.length ∧ once arrs g.params)
    let (p, os, n, f) ← lowArgs C x args g.vars n
    let (q, cs, n, f') ← lowArrs C x arrs g.params n
    if inline g body then
      let y : Ctx := ⟨g, n, sized cs g.params, x.scr, x.frame, false⟩
      let (b, e) ← lowC body y (n + g.vars.length)
      let (r, o, _, e') ← lowE C y false res (n + g.vars.length)
      let last ← match dst with | some v => assign x v (res.width g) o | none => some .skip
      pure (.seq p (.seq q (.seq (movs n (os ++ .replicate (g.vars.length - g.nargs) (.lit 0))) (.seq b (.seq r last)))), fun d k => do
        f d; let rs ← f' d
        let d' := { d with ad := rs.map (·.1) }
        let k ← e d' k; e'.run d'; pure k)
    else
      let (r, ps, n) := pass cs g.params n
      let last ← match dst with | some v => assign x v (res.width g) (.var n) | none => some .skip
      pure (.seq p (.seq q (.seq r (.seq (.call (key g.name) (.var 0 :: os ++ ps) (dst.map fun _ => n)) last))), fun d k => do
        f d; let rs ← f' d
        match C.vec ⟨g, body, res⟩, frameOf C false g body with
        | some v, _ => v.2 { d with fp := d.fp + x.frame, ad := rs.map (·.1) }; pure k
        | none, some (y, m, _) => match lowC body y m, lowE C y false res m with
          | some b, some r =>
            let d' := d.enter (d.fp + x.frame) y (rs.map (·.1))
            let k ← b.2 d' k; r.2.2.2.run d'; pure k
          | _, _ => pure k
        | _, _ => pure k)
  | .xof m dst parts, x, n => do
    let g := (hasher m parts.length).head
    guard (once (parts ++ [dst]) g.params)
    let (q, cs, n, f) ← lowArrs C x (parts ++ [dst]) g.params n
    let (r, ps, _) := pass cs g.params n
    pure (.seq .skip (.seq q (.seq r (.seq (.call (key g.name) (.var 0 :: ps) none) .skip))), .of fun d => do
      K.put (d.io :: passed (← f d) g.params); let _ ← K.get)
  | .reveal v e, x, n => do
    let (p, o, n, f) ← lowE C x false e n
    let at_ : Ref := ⟨none, none, 0, x.scr⟩
    pure (.seq p (.seq (.ins (.put 8 at_ o)) (.seq (.ins (.lea n at_)) (.seq (.call 2 [.var 0, .var n, .lit 8, .lit 8] none)
      (.seq (.ins (.get 8 n at_)) (← assign x v (e.width x.h) (.var n)))))), .of fun d => do
      f.run d; K.put [d.fp + x.scr]; K.put [d.io, d.fp + x.scr, 8, 8]; let _ ← K.get; K.put [d.fp + x.scr])
  | .reveals y z, x, n => do
    let w := (x.h.arr y.a).w
    guard ((x.h.arr z.a).w = w ∧ x.h.writable y.a)
    let (p, a, n, f) ← lowS C x y n
    let (q, b, n, g) ← lowS C x z n
    let c := copied (sh w) a b n
    pure (.seq p (.seq q (.seq c.1 (.seq (.ins (.alu .shl 64 (n + 1) a.len (.lit (sh w))))
      (.call 2 [.var 0, .var n, .var (n + 1), .lit (nb w)] none)))), .of fun d => do
      let u ← f d; let v ← g d; c.2 u.1 v.1 u.2; K.put [sh w]; K.put [d.io, u.1, u.2 <<< sh w, nb w]; let _ ← K.get)
  | .commit y z s, x, n => do
    guard (x.top ∧ bytesArr x y true ∧ bytesArr x z false ∧ (x.h.arr s).w = .u8 ∧ y.a < x.h.params.length ∧ s < x.h.params.length)
    let (p, a, n, f) ← lowS C x y n
    let (q, b, n, g) ← lowS C x z n
    let (u, v) := (← x.acc y.a, ← x.acc s)
    let c := copied 0 a b n
    pure (.seq p (.seq q (.seq c.1 (.seq (ptr u n) (.seq (ptr v (n + 1))
      (.call 1 [.var 0, .var n, u.len, .var (n + 1), v.len] none))))), fun d k => do
      let u ← f d; let v ← g d; c.2 u.1 v.1 u.2
      K.put [d.io, d.ad.getD y.a 0, d.lens.getD y.a 0, d.ad.getD s 0, d.lens.getD s 0]
      if d.durable k then do let _ ← K.get; pure (k + 1) else do K.put []; fun _ => .done)
  | .reply y z, x, n => do
    guard (bytesArr x y false ∧ bytesArr x z false)
    let (p, a, n, f) ← lowS C x y n
    let (q, b, n, g) ← lowS C x z n
    pure (.seq p (.seq q (.seq (ptr a n) (.seq (ptr b (n + 1)) (.call 3 [.var 0, .var n, a.len, .var (n + 1), b.len] none)))),
      .of fun d => do let u ← f d; let v ← g d; K.put [d.io, u.1, u.2, v.1, v.2]; let _ ← K.get)
  | .stop, x, _ => if x.top then some (.exit, fun _ _ _ => .done) else none

/-- A procedure with a frame of its own; the events of its body. -/
def lowFn (top : Bool) (p : Proc) : Option (Fn × Flow) := do
  let (x, n, ps) ← frameOf C top p.head p.body
  let (b, f) ← lowC C p.body x n
  let (r, o, _, _) ← lowE C x false p.res n
  pure (⟨ps, .seq (if x.scr < x.frame then .zero x.scr (x.frame - x.scr) else .skip) (.seq b r), o, x.scr, x.frame⟩, f)
/-- The code of a callee. -/
def fnOf (p : Proc) : Option Fn := ((C.vec p).map (·.1)).or ((lowFn C false p).map (·.1))

end Small
