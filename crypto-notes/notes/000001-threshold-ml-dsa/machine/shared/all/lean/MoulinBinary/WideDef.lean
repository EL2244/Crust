import Small.VecDef
/-! The lowering of callees, with words that are read or written byte by byte in one access. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

def Cfg.bare (C : Cfg) : Cfg := { C with vec := fun _ => none }
namespace Wide

/-- Entry u.1 of array 0, shifted by u.2. -/
abbrev Terms := List (Nat × Nat)
/-- The expression as a sum of terms; env gives the sums in variables. -/
def terms (env : List (Nat × Terms)) : Expr → Option Terms
  | .get a i => if a = 0 then (lit? i).map fun k => [(k, 0)] else none
  | .var y => env.lookup y
  | .bin op _ a b =>
    if op = .add then (terms env a).bind fun s => (terms env b).map (s ++ ·)
    else if op = .shl then (lit? b).bind fun k => (terms env a).map (·.map fun u => (u.1, u.2 + k)) else none
  | _ => none
/-- Calls that give such sums on parts of array 0, and the number of their events. -/
def gathers (nv : Nat) : Stmt → List (Nat × Terms) → Option (List (Nat × Terms) × Nat)
  | .skip, env => some (env, 0)
  | .seq a b, env => (gathers nv a env).bind fun r => (gathers nv b r.1).map fun r' => (r'.1, r.2 + r'.2)
  | .call g b res x args arrs, env =>
    match b, x, args, arrs with
    | .skip, some y, [], [z] =>
      if z.a = 0 ∧ y < nv ∧ g.locals.isEmpty then
        (lit? z.off).bind fun o => (terms [] res).map fun t => ((y, t.map fun u => (o + u.1, u.2)) :: env, 5)
      else none
    | _, _, _, _ => none
  | _, _ => none
/-- The amount s in low8(x >> s), for the first variable x. -/
def byte : Expr → Option Expr
  | .low w (.bin op _ (.var x) s) => if w = .u8 ∧ op = .shr ∧ x = 0 then some s else none
  | _ => none
/-- Bytes j, j + 1, ... of x go to the same entries of array 0. -/
def spells : Stmt → Nat → Option Nat
  | .seq a b, j => (spells a j).bind (spells b)
  | .put a i e, j => if a = 0 ∧ lit? i = some j ∧ (byte e).bind lit? = some (8 * j) then some (j + 1) else none
  | _, _ => none
/-- The same as a loop. -/
def looped (nv : Nat) : Stmt → Option Nat
  | .for i lo hi (.put a (.var u) e) =>
    match byte e with
    | some (.bin op _ (.lit c) (.var v)) =>
      if lit? lo = some 0 ∧ a = 0 ∧ u = i ∧ v = i ∧ 0 < i ∧ i < nv ∧ op = .mul ∧ c = 8 then lit? hi else none
    | _ => none
  | _ => none

/-- Code of body and result, the result, and the events. -/
abbrev Both := Code × Code × Opd × Flow
def at_ (c : Acc) (k : Nat) : Ref := ⟨c.base, none, 0, c.disp + k⟩
def wideGet (y : Ctx) (body : Stmt) (res : Expr) (n : Nat) : Option Both := do
  let c ← y.acc 0
  let (env, e) ← gathers y.h.vars.length body []
  let t ← terms env res
  let k := t.length
  guard ((y.h.arr 0).w = .u8 ∧ t = (List.range k).map (fun j => (j, 8 * j)) ∧ 2 ^ (8 * k) ≤ (res.width y.h).lim)
  if k = 3 then
    pure (.seq (.ins (.get 2 n (at_ c 0))) (.seq (.ins (.get 1 (n + 1) (at_ c 2)))
      (.seq (.ins (.alu .shl 64 (n + 1) (.var (n + 1)) (.lit 16))) (.ins (.alu .add 64 n (.var n) (.var (n + 1)))))), .skip, .var n,
      .of fun d => do Vec.K.skip (e + 1); K.put [d.ad.getD 0 0]; K.put [d.ad.getD 0 0 + 2]; K.put [16])
  else if k = 4 ∨ k = 8 then
    pure (.ins (.get k n (at_ c 0)), .skip, .var n, .of fun d => do Vec.K.skip (e + 1); K.put [d.ad.getD 0 0])
  else none
def widePut (y : Ctx) (body : Stmt) (res : Expr) (n : Nat) : Option Both := do
  let c ← y.acc 0
  let (k, e) ← ((spells body 0).map fun k => (k, 3 * k)).or ((looped y.h.vars.length body).map fun k => (k, 4 + 3 * k))
  guard ((y.h.arr 0).w = .u8 ∧ y.h.writable 0 ∧ 0 < y.h.vars.length ∧ lit? res = some 0)
  if k = 3 then
    pure (.seq (.ins (.put 2 (at_ c 0) (.var y.vb))) (.seq (.ins (.alu .shr 64 n (.var y.vb) (.lit 16))) (.ins (.put 1 (at_ c 2) (.var n)))),
      .skip, .lit 0, .of fun d => do Vec.K.skip (e + 1); K.put [d.ad.getD 0 0]; K.put [16]; K.put [d.ad.getD 0 0 + 2])
  else if k = 4 ∨ k = 8 then
    pure (.ins (.put k (at_ c 0) (.var y.vb)), .skip, .lit 0, .of fun d => do Vec.K.skip (e + 1); K.put [d.ad.getD 0 0])
  else none

variable (C : Cfg) (V : Proc → Option (Fn × (Dyn → Processor.K Unit)))
/-- Body by low, then the result. -/
def plain (low : Ctx → Nat → Option (Code × Flow)) (y : Ctx) (res : Expr) (n : Nat) : Option Both := do
  let (b, e) ← low y n
  let (r, o, _, e') ← lowE C y false res n
  pure (b, r, o, fun d k => do let k ← e d k; e'.run d; pure k)
def both (w : Bool) (low : Ctx → Nat → Option (Code × Flow)) (y : Ctx) (body : Stmt) (res : Expr) (n : Nat) : Option Both :=
  (if w then (wideGet y body res n).or (widePut y body res n) else none).or (plain C low y res n)
def made (low : Ctx → Nat → Option (Code × Flow)) (p : Proc) : Option (Fn × (Dyn → Processor.K Unit)) := do
  let (y, n, ps) ← frameOf C false p.head p.body
  let (b, r, o, f) ← both C true low y p.body p.res n
  pure (⟨ps, .seq (if y.scr < y.frame then .zero y.scr (y.frame - y.scr) else .skip) (.seq b r), o, y.scr, y.frame⟩,
    fun d => do let _ ← f (d.enter d.fp y d.ad) 0)
/-- The code of a callee: that of V, or its own. If the lowering fails, the code calls itself and so passes no check. -/
def pack (low : Ctx → Nat → Option (Code × Flow)) (p : Proc) : Fn × (Dyn → Processor.K Unit) :=
  ((V p).or (made C low p)).getD (⟨[], .call (key p.head.name) [] none, .lit 0, 0, 0⟩, fun _ => pure ())

/-- The call is put in line. -/
def folds (w : Bool) (g : Head) (body : Stmt) : Bool := inline g body || w && g.locals.isEmpty && (looped g.vars.length body).isSome
/-- As lowC; w: in a callee. -/
def lowW : Stmt → Bool → Ctx → Nat → Option (Code × Flow)
  | .seq a b, w, x, n => do
    let (p, f) ← lowW a w x n
    let (q, g) ← lowW b w x n
    pure (.seq p q, fun d k => do g d (← f d k))
  | .ite c a b, w, x, n => do
    let (a, f) ← lowW a w x n
    let (b, g) ← lowW b w x n
    let (p, t, u, v, z) ← lowT C x c n
    pure (.seq p (.ite t u v a b), fun d k => do
      if (← z.shown d) = 0 then do K.put [0]; g d k else do K.put [1]; f d k)
  | .for i lo hi body, w, x, n => do
    let (p, l, n, f) ← lowE C x false lo n
    let (q, h, n, g) ← lowE C x false hi n
    let (b, e) ← lowW body w x (n + 2)
    let c := counted n l h (n + 1) (.seq (← assign x i .u64 (.var n)) b)
    pure (.seq p (.seq q c.1), fun d k => do
      let l ← f.shown d; let h ← g.shown d
      c.2 l h; K.rounds (e d) (h - l) k)
  | .call g body res dst args arrs, w, x, n => do
    guard (args.length = g.nargs ∧ g.nargs ≤ g.vars.length ∧ once arrs g.params)
    let (p, os, n, f) ← lowArgs C x args g.vars n
    let (q, cs, n, f') ← lowArrs C x arrs g.params n
    if folds w g body then
      let (b, r, o, e) ← both C w (lowW body w) ⟨g, n, sized cs g.params, x.scr, x.frame, false⟩ body res (n + g.vars.length)
      let last ← match dst with | some v => assign x v (res.width g) o | none => some .skip
      pure (.seq p (.seq q (.seq (movs n (os ++ .replicate (g.vars.length - g.nargs) (.lit 0))) (.seq b (.seq r last)))), fun d k => do
        f d; let rs ← f' d; e { d with ad := rs.map (·.1) } k)
    else
      let (r, ps, n) := pass cs g.params n
      let last ← match dst with | some v => assign x v (res.width g) (.var n) | none => some .skip
      pure (.seq p (.seq q (.seq r (.seq (.call (key g.name) (.var 0 :: os ++ ps) (dst.map fun _ => n)) last))), fun d k => do
        f d; let rs ← f' d
        (pack C V (lowW body true) ⟨g, body, res⟩).2 { d with fp := d.fp + x.frame, ad := rs.map (·.1) }; pure k)
  | c, _, x, n => lowC C c x n
/-- The code of the callee p. -/
def own (p : Proc) : Fn × (Dyn → Processor.K Unit) := pack C V (lowW C V p.body true) p
end Wide

/-- C with this code for all callees; those with the keys in names have lanes, if they can. -/
def Cfg.wide (C : Cfg) (names : List Nat) : Cfg := { C with vec := fun p => some (Wide.own C.bare (C.lanes names).vec p) }

end Small
