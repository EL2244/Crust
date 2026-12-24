import NistP.Kernel.For.Paths
import NistP.Kernel.For.Small
import NistP.Kernel.Written
import NistP.Small.Paths
import NistP.Kernel.For.Plan
/-! # `Covered` in the kernel: paths share their beginnings, and so do the checks on them -/
namespace NistP.Kernel
open Isa.Kernel
open Lean Meta Elab NistP.Small NistP.Edge.Sym Isa.Sym

theorem fine_step {r r' : Rev} {m} (h : Small.Fine r) (d : r'.drop m = r) (c : fineN r' m = true) : Small.Fine r' := Small.Fine.more (d ▸ h) c
theorem walked_of {P rules sums u E π ins o s outs b} (e : pathEnv P rules sums u [] = E) (h : ∃ n, whole (along E π) u n = some (ins, o, s)) (c : closeOut π o s = some (outs, b))
    (i : Word.nodesFrom 0 b.base = ins) (f : Small.Fine b.rev) : Walked P rules sums u π outs b :=
  h.elim fun n h => ⟨n, o, s, by rw [pathEnv_along e, i]; exact h, c, f⟩
theorem way_of {P rules sums u E π ins o s outs b tests base rev} (e : pathEnv P rules sums u [] = E) (h : ∃ n, whole (along E π) u n = some (ins, o, s)) (c : closeOut π o s = some (outs, b))
    (i : Word.nodesFrom 0 b.base = ins) (f : Small.Fine b.rev) (t : s.tests.reverse = tests) (hb : b.base = base) (hr : b.rev = rev) : Way.Walked P rules sums u ⟨π, tests, outs, base, rev⟩ :=
  h.elim fun n h => ⟨n, o, s, b, by rw [pathEnv_along e, i]; exact h, c, f, t, hb, hr⟩
theorem all_cons {α} {p : α → Prop} {a l} (h : p a) (k : ∀ x ∈ l, p x) : ∀ x ∈ a :: l, p x := List.forall_mem_cons.2 ⟨h, k⟩
theorem all_nil {α} {p : α → Prop} : ∀ x ∈ ([] : List α), p x := nofun
theorem all_same {α} {p : α → Prop} {l l' : List α} (e : l = l') (k : ∀ x ∈ l', p x) : ∀ x ∈ l, p x := e ▸ k
instance : Inhabited Aim := ⟨⟨none, [], fun _ _ => false⟩⟩
/-- The first n members -/
def upTo {α} [Inhabited α] (l : List α) : Nat → List α
  | 0 => []
  | n + 1 => l.getD n default :: upTo l n
theorem all_upTo {α} [Inhabited α] {p : α → Prop} {l : List α} {n} (e : Nat.beq l.length n = true) (k : ∀ x ∈ upTo l n, p x) : ∀ x ∈ l, p x := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  suffices ∀ n, i < n → l[i] ∈ upTo l n from k _ (this n (Nat.eq_of_beq_eq_true e ▸ hi))
  intro n h
  induction n with
  | zero => cases h
  | succ n ih => rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl; exacts [.tail _ (ih h), by simp [upTo, hi]]
instance : Inhabited ((Lane → Bool) × Bool) := ⟨(fun _ => true, true)⟩

@[kernel_rule] theorem gives_rule {c : Small.Ctx} {outs want sides e s o w n r x vs ds} (ho : outs = o) (hw : want = w) (hn : o.length = n) (_ : Hint (Plot.ropeOf o.toArray) r)
    (hr : (r.eats 0 n o).isSome = true) (he : e = some x) (a : SmallBase.Trace.each (s.net.arg c.le raws (r.over n [])) w = some vs) (d : SmallBase.Trace.each (asData c.look) vs = some ds)
    (k : (s.sides.all (sides ds) && s.net.needs.isEmpty && Nat.beq (Nat.lor x.1 s.bits) x.1 && Small.Ctx.alike x.2 ds) = true) : c.gives outs want sides e s = true := by
  subst ho hw hn he
  obtain ⟨_, hr⟩ := Option.isSome_iff_exists.1 hr
  have : r.over outs.length [] = nodesOf outs := funext fun p => by
    by_cases h : p < outs.length
    · simpa [Rope.over, nodesOf, h] using (Rope.eats_some hr).2 p (Nat.zero_le _) h
    · simp [Rope.over, nodesOf, h, List.getElem?_eq_none (Nat.le_of_not_lt h)]
  simp only [Small.Ctx.gives, Small.Ctx.ends, Small.Ctx.values, ← this, a, d, k, Option.any_some, Option.bind_some]

/-- A named value of the type. -/
unsafe def namedValue (ty : Lean.Expr) (o : Obj) : M Lean.Expr := do
  let q ← plain ty o
  if q.isConst || q.isLit || isBoxed o then pure q else addValue (← freshName "value") ty q o

unsafe def trueBy (e : Lean.Expr) : M Lean.Expr := byRfl e (mkConst ``true)

/-- The value of the term, with the proof -/
unsafe def evaluated (e : Lean.Expr) : M (Lean.Expr × Lean.Expr) := do
  if ← isValue e then return (e, ← mkEqRefl e)
  let x ← mkFreshExprMVar (← inferType e)
  let h ← mkFreshExprMVar (← mkEq e x)
  unfolded.set {}
  kernelDecide h.mvarId!
  pure (← instantiateMVars x, ← instantiateMVars h)

unsafe def members (α p : Lean.Expr) (l : Lean.Expr) (prove : Lean.Expr → MVarId → M Unit := fun _ h => kernelDecide h) : M Lean.Expr := do
  alignConsts l
  let mut (cells, rest) := (#[], ← whnfD l)
  while rest.isAppOf ``List.cons do cells := cells.push rest; rest ← whnfD rest.appArg!
  let mut all := mkApp2 (mkConst ``all_nil [0]) α p
  for c in cells.reverse do
    let x := c.appFn!.appArg!
    let x ← if x.isConst then pure x else addValue (← freshName "value") α x (← unquote x)
    let h ← mkFreshExprMVar (p.beta #[x])
    unfolded.set {}
    prove x h.mvarId!
    all := mkAppN (mkConst ``all_cons [0]) #[α, p, x, c.appArg!, ← addThm (p.beta #[x]) (← instantiateMVars h), all]
  return all

structure Walk where
  π : List Bool
  outs : Lean.Expr
  b : Lean.Expr
  proof : Lean.Expr          -- of Walked
  rev : Rev
  parts : Array Lean.Expr      -- E, hE, ins, o, s, whole, closeOut, inputs, Fine
  tail : Rev → M Lean.Expr   -- a name for a part of rev
  deriving Inhabited

/-- `Walked P rules sums u π outs b` for each path -/
unsafe def proveWalks (P rules sums u : Lean.Expr) (πs : List (List Bool)) : M (Array Walk) := do
  let (E, hE) ← proveEnv P rules sums u
  progress "walks"
  let (ins, r) ← provePaths E u πs
  progress "walked"
  let (rev, atoms, bld) := (mkConst ``Rev, mkApp (mkConst ``List [0]) (mkConst ``Isa.Atom), mkConst ``Bld)
  let names ← IO.mkRef ({} : Std.HashMap USize Lean.Expr)
  let tail (r : Rev) : M Lean.Expr := do
    if let some c := (← names.get)[ptrAddrUnsafe r]? then return c
    let c ← namedValue rev (unsafeCast r)
    names.modify (·.insert (ptrAddrUnsafe r) c)
    return c
  let fine ← IO.mkRef ({} : Std.HashMap USize Lean.Expr)
  let pair := mkApp2 (mkConst ``Prod [0, 0]) atoms bld
  let mut closed := #[]
  for π in πs do
    let some (_, o, s, h) := r.find? (·.1 == π) | throwError "path"
    let y ← mkFreshExprMVar pair
    let c ← mkFreshExprMVar (← mkEq (mkApp3 (mkConst ``Small.closeOut) (toExpr π) o s) (mkApp2 (mkConst ``Option.some [0]) pair y))
    kernelRfl c.mvarId!
    let y ← instantiateMVars y
    let #[_, _, p, q] := (← getConstInfo y.constName!).value!.getAppArgs | throwError "not a pair"
    let v : List Isa.Atom × Bld := unsafeCast (← constValue y.constName!)
    let outs ← if p.isConst then pure p else addValue (← freshName "value") atoms p (unsafeCast v.1)
    let b ← if q.isConst then pure q else addValue (← freshName "value") bld q (unsafeCast v.2)
    closed := closed.push (π, o, s, h, ← instantiateMVars c, outs, b, v.2)
  let mut shared : Std.HashMap USize Nat := {}      -- how many paths have the part
  for x in closed do for t in Small.Ctx.tails x.2.2.2.2.2.2.2.rev x.2.2.2.2.2.2.2.rev.length [] do shared := shared.alter (ptrAddrUnsafe t) fun n => some (n.getD 0 + 1)
  let mut inputs := none
  let mut out := #[]
  for (π, o, s, h, c, outs, b, v) in closed do
    let ts := (Small.Ctx.tails v.rev v.rev.length []).toArray
    let mut (cur, prf, from', size) := (← tail [], mkConst ``Small.Fine.nil, 0, 0)
    for q in [0:ts.size] do
      let a := ptrAddrUnsafe ts[q]!
      if let some p := (← fine.get)[a]? then cur ← tail ts[q]!; prf := p; from' := q + 1; size := 0; continue
      size := size + 3 + ts[q]!.head!.2.atoms.length
      if size > 60000 || q + 1 == ts.size || shared[a]! != shared[ptrAddrUnsafe ts[q + 1]!]! then
        let (r1 , m) := (← tail ts[q]!, mkRawNatLit (q + 1 - from'))
        prf ← addThm (mkApp (mkConst ``Small.Fine) r1) (mkAppN (mkConst ``fine_step) #[cur, r1 , m, prf, ← mkEqRefl cur, ← trueBy (mkApp2 (mkConst ``fineN) r1 m)])
        fine.modify (·.insert a prf)
        cur := r1; from' := q + 1; size := 0
    let n := mkRawNatLit v.base
    if inputs.isNone then inputs := some (← byRfl (mkApp2 (mkConst ``Word.nodesFrom) (mkRawNatLit 0) n) ins)
    let w := mkAppN (mkConst ``walked_of) #[P, rules, sums, u, E, toExpr π, ins, o, s, outs, b, hE, h, c, inputs.get!, prf]
    out := out.push ⟨π, outs, b, ← addThm (← instantiateMVars (← inferType w)) w, v.rev, #[E, hE, ins, o, s, h, c, inputs.get!, prf], tail⟩
  return out

/-- The way, and the proof of Way.Walked -/
unsafe def wayOf (P rules sums u : Lean.Expr) (w : Walk) : M (Lean.Expr × Lean.Expr) := do
  let way := mkConst ``Way
  let #[E, hE, ins, o, s, h, c, i, f] := w.parts | unreachable!
  let svs := mkApp (mkConst ``List [0]) (mkConst ``SV)
  let te := mkApp2 (mkConst ``List.reverse [0]) (mkConst ``SV) (mkApp (mkConst ``S.tests) s)
  let tests ← namedValue svs (← running svs te)
  let base := mkRawNatLit (unsafeCast (← running (mkConst ``Nat) (mkApp (mkConst ``Bld.base) w.b)))
  let rev ← w.tail w.rev
  let x := mkAppN (mkConst ``Way.mk) #[toExpr w.π, tests, w.outs, base, rev]
  let x ← addValue (← freshName "value") way x (← running way x)
  return (x, mkAppN (mkConst ``way_of) #[P, rules, sums, u, E, toExpr w.π, ins, o, s, w.outs, w.b, tests, base, rev, hE, h, c, i, f, ← mkEqRefl tests, ← mkEqRefl base, ← mkEqRefl rev])

/-- For Together: the paths and the search. -/
unsafe def proveCovered (g : MVarId) (hunt : Lean.Expr) (joined : Option (Lean.Expr × Lean.Expr) := none) : M Unit := do
  let whole ← instantiateMVars (← g.getType)
  let (inl, P, rules0, sums0, u0, πs, c1, given0, aims) ← match whole.getAppFnArgs, joined with
    | (``Covered, #[inl, P, r, s, u, πs, c, g, a]), none | (``Together, #[inl, P, r, s, u, c, g, a, _, _]), some (πs, _) => pure (inl, P, r, s, u, πs, c, g, a)
    | _, _ => throwError "not Covered"
  alignConsts whole
  let (runs, e5) ← evaluated c1.appFn!.appArg!
  let at' := Lean.Expr.lam `r (← inferType runs) (mkApp2 c1.appFn!.appFn! (.bvar 0) c1.appArg!) .default
  let c0 := at'.beta #[runs]
  let ((rules, e1), (sums, e2), (u, e3), (given, e4)) := (← evaluated rules0, ← evaluated sums0, ← evaluated u0, ← evaluated given0)
  let paths := toTypeExpr (List (List Bool))
  let l : List (List Bool) := unsafeCast (← running paths πs)
  let ws ← proveWalks P rules sums u l
  let t0 ← IO.monoMsNow
  let cv : Small.Ctx := unsafeCast (← running (mkConst ``Small.Ctx) c0)
  let n : Nat := unsafeCast (← running (mkConst ``Nat) (mkApp (mkConst ``Bld.base) ws[0]!.b))
  let aimTy := mkApp (mkConst ``List [0]) (mkConst ``Aim)
  let goals ← ws.mapM fun w => do pure (unsafeCast (← running aimTy (mkApp2 aims (toExpr w.π) w.outs)) : List Aim)
  let #[A, _, _, _, _, _] := c0.getAppArgs | throwError "not a context"
  let list {α} (t : Trie α) : List α := ((List.range 100000).map t.get).takeWhile (·.isSome) |>.filterMap id
  let stock ← IO.mkRef (Plot.Stock.of (unsafeCast (← running (mkConst ``SmallBase.Trace.Atoms) A)) (list cv.laws) (list cv.known))
  let pl ← Plot.plan stock false (unsafeCast (← running (mkConst ``Plot.Hunt) hunt)) (variants.map cv.but).toArray (·.ok (unsafeCast (← running (← inferType inl) inl)) 4 cv.means)
    (unsafeCast (← running (mkApp (mkConst ``List [0]) (mkConst ``Given)) given)) n (ws.map (·.rev))
    (goals.zipIdx.flatMap fun (l, p) => (l.map (⟨·, p⟩)).toArray) (kernel.budget.get (← getOptions) / 4)
  progress s!"planned {pl.pieces.size} pieces in {(← IO.monoMsNow) - t0} ms"
  let laws := mkApp (mkConst ``List [0]) (mkConst ``Law)
  let more ← namedValue laws (unsafeCast (← stock.get).more.toList)
  let c := mkApp2 (mkConst ``Small.Ctx.also) c0 more
  let t := mkAppN (mkConst ``Reached) #[P, rules, sums, u, πs, c, given, aims]
  let vTy ← inferType (mkConst ``variants)
  let variant (v : Nat) : MetaM Lean.Expr := do mkAppM ``List.getD #[mkConst ``variants, mkRawNatLit v, ← mkAppOptM ``default #[vTy.appArg!, none]]
  let ctx (v : Nat) : MetaM Lean.Expr := return mkApp2 (mkConst ``Small.Ctx.but) c (← variant v)
  let (st, nE) := (mkConst ``Small.St, mkRawNatLit n)
  let value (e : Lean.Expr) (s : Small.St) : M (Lean.Expr × Lean.Expr) := do
    let x ← mkFreshExprMVar st
    let h ← mkFreshExprMVar (← mkEq e (mkApp2 (mkConst ``Option.some [0]) st x))
    match ← planning.get with
    | some (_, leave) => discard <| leaveEq leave h.mvarId! (← inferType e) e (mkApp2 (mkConst ``Option.some [0]) st x) (unsafeCast (some s)) 100000
    | none => kernelRfl h.mvarId! (some (unsafeCast (some s)))
    pure (← instantiateMVars x, ← instantiateMVars h)
  let steps (v : Nat) (r s : Lean.Expr) : MetaM Lean.Expr := return mkAppN (mkConst ``Steps) #[← ctx v, given, nE, r, s]
  let starts ← IO.mkRef ({} : Std.HashMap Nat (Lean.Expr × Lean.Expr × Nat × Lean.Expr))
  let start (v : Nat) : M (Lean.Expr × Lean.Expr × Nat × Lean.Expr) := do      -- statements, state, their number, proof
    if let some x := (← starts.get)[v]? then return x
    let (s, h) ← value (mkApp3 (mkConst ``Small.Ctx.start) (← ctx v) given nE) pl.starts[v]!
    let r ← ws[0]!.tail []
    let x := (r, s, 0, ← addThm (← steps v r s) (mkAppN (mkConst ``Steps.start) #[← ctx v, given, nE, r, s, h]))
    starts.modify (·.insert v x)
    return x
  let mut wanted := Array.replicate pl.pieces.size false
  for (_, e) in pl.ends do
    let mut k := e
    while k.any (!wanted[·]!) do wanted := wanted.set! k.get! true; k := pl.pieces[k.get!]!.prev
  let tails := ws.map fun w => (Small.Ctx.tails w.rev w.rev.length []).toArray
  let mut done : Array (Lean.Expr × Lean.Expr × Nat × Lean.Expr) := #[]
  let actTy := mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Act))
  for p in pl.pieces, k in [0:pl.pieces.size] do
    unless wanted[k]! do done := done.push default; continue
    let (r, s, len, h) ← match p.prev with | some q => pure done[q]! | none => start p.ctx
    let r1 ← ws[p.p]!.tail (tails[p.p]!)[p.last]!
    let (acts, m) := (← namedValue actTy (unsafeCast p.acts), mkRawNatLit p.m)
    let (s1 , e) ← value (mkAppN (mkConst ``Small.Ctx.seg) #[← ctx p.ctx, r1 , m, acts, s]) p.st
    done := done.push (r1 , s1 , p.last + 1, ← addThm (← steps p.ctx r1 s1)
      (mkAppN (mkConst ``Steps.more) #[← ctx p.ctx, given, nE, r, r1 , s, s1 , mkRawNatLit (p.last + 1 - len), m, acts, h, ← mkEqRefl r, e]))
  let .forallE _ α (.forallE _ _ body _) _ ← whnfD t | throwError "Covered"
  let motive := Lean.Expr.lam `π α (body.lowerLooseBVars 1 1) .default
  let mut k := pl.ends.size
  let mut all := mkApp2 (mkConst ``all_nil [0]) α motive
  let mut rest := toExpr ([] : List (List Bool))
  let mut reached := []
  for w in ws.reverse, l in goals.reverse do
    k := k - l.length
    let (list, rev, base) := (mkApp2 aims (toExpr w.π) w.outs, mkApp (mkConst ``Bld.rev) w.b, mkApp (mkConst ``Bld.base) w.b)
    let reaches := mkAppN (mkConst ``Reaches) #[c, given, base, rev, list]
    let .forallE _ β (.forallE _ _ body _) _ ← whnfD reaches | throwError "Reaches"
    let p := Lean.Expr.lam `g β (body.lowerLooseBVars 1 1) .default
    let inh ← synthInstance (mkApp (mkConst ``Inhabited [1]) β)
    let mut each := mkApp2 (mkConst ``all_nil [0]) β p
    for i in [0:l.length] do
      let (v, e) := pl.ends[k + i]!
      let (r, s, len, h) ← match e with | some q => pure done[q]! | none => start v
      let a := mkApp4 (mkConst ``List.getD [0]) β list (mkRawNatLit i) (mkApp2 (mkConst ``default [1]) β inh)
      let ok := mkApp2 (mkConst ``Aim.ok) a (← ctx v)
      let fine ← if (unsafeCast (← running (mkConst ``Nat) (← mkAppM ``List.length #[w.outs])) : Nat) < 1000 then trueBy (mkApp ok s) else do      -- many results: in pieces
        let g ← mkFreshExprMVar (← mkEq ((← whnfD a).appArg!.beta #[← ctx v, s]).headBeta (mkConst ``true))
        kernelDecide g.mvarId!
        addThm (← mkEq (mkApp ok s) (mkConst ``true)) (← instantiateMVars g)
      let h := mkAppN (mkConst ``Steps.wider) #[← ctx v, given, nE, r, rev, s, mkRawNatLit (w.rev.length - len), h, ← mkEqRefl r]
      let e ← addThm (mkAppN (mkConst ``Small.Ends) #[← ctx v, given, base, rev, ok]) (← mkAppOptM ``Exists.intro #[st, Lean.Expr.lam `s st (mkAnd (← steps v rev (.bvar 0)) (← pure (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp ok (.bvar 0)) (mkConst ``true)))) .default, s,
        mkApp4 (mkConst ``And.intro) (← steps v rev s) (← mkEq (mkApp ok s) (mkConst ``true)) h fine])
      let q := p.beta #[a]
      each := mkAppN (mkConst ``all_cons [0]) #[β, p, a, mkApp4 (mkConst ``upTo [0]) β inh list (mkRawNatLit i), mkApp4 (mkConst ``Exists.intro [1]) q.appFn!.appArg! q.appArg! (← variant v) e, each]
    let m := mkRawNatLit l.length
    let h ← addThm reaches (mkAppN (mkConst ``all_upTo [0]) #[β, inh, p, list, m, ← mkEqRefl (mkConst ``true), each])
    reached := (w, h) :: reached
    let q := motive.beta #[toExpr w.π]
    let q' := q.appArg!.beta #[w.outs]
    let q'' := q'.appArg!.beta #[w.b]
    let x := mkApp4 (mkConst ``Exists.intro [1]) q.appFn!.appArg! q.appArg! w.outs (mkApp4 (mkConst ``Exists.intro [1]) q'.appFn!.appArg! q'.appArg! w.b
      (mkApp4 (mkConst ``And.intro) q''.appFn!.appArg! q''.appArg! w.proof h))
    all := mkAppN (mkConst ``all_cons [0]) #[α, motive, toExpr w.π, rest, x, all]
    rest := mkApp3 (mkConst ``List.cons [0]) α (toExpr w.π) rest
  if let some (_, search) := joined then
    let (H, chk, way) := (whole.appFn!.appArg!, whole.appArg!, mkConst ``Way)
    let ways := mkApp (mkConst ``List [0]) way
    let .app (.app _ _) q ← whnfD (mkAppN (mkConst ``Together) #[inl, P, rules, sums, u, c0, given, aims, H, chk]) | throwError "Together"
    let q1 := q.beta #[more]
    let .forallE _ β (.forallE _ _ body _) _ := q1.appFn!.appArg! | throwError "Together"
    let ok ← members β (.lam `L β (body.lowerLooseBVars 1 1) .default) more
    let p := Lean.Expr.lam `w way (mkAnd (mkAppN (mkConst ``Way.Walked) #[P, rules, sums, u, .bvar 0]) (mkAppN (mkConst ``Reaches) #[c, given, mkApp (mkConst ``Way.base) (.bvar 0), mkApp (mkConst ``Way.rev) (.bvar 0),
      mkApp2 aims (mkApp (mkConst ``Way.π) (.bvar 0)) (mkApp (mkConst ``Way.outs) (.bvar 0))])) .default
    let mut (every, later) := (mkApp2 (mkConst ``all_nil [0]) way p, mkApp (mkConst ``List.nil [0]) way)
    for (w, h) in reached.reverse do
      let (x, walked) ← wayOf P rules sums u w
      let y := p.beta #[x]
      every := mkAppN (mkConst ``all_cons [0]) #[way, p, x, later, ← addThm y (mkApp4 (mkConst ``And.intro) y.appFn!.appArg! y.appArg! walked h), every]
      later := mkApp3 (mkConst ``List.cons [0]) way x later
    let list ← addValue (← freshName "value") ways later (← running ways later)
    let h ← namedValue H (← running H (mkApp search list))
    let q2 := q1.appArg!.appArg!.beta #[list]
    let q3 := q2.appArg!.beta #[h]
    let inner := mkApp4 (mkConst ``Exists.intro [1]) ways q1.appArg!.appArg! list (mkApp4 (mkConst ``Exists.intro [1]) H q2.appArg! h
      (mkApp4 (mkConst ``And.intro) q3.appFn!.appArg! q3.appArg! every (← trueBy (mkApp2 chk list h).headBeta)))
    return ← g.assign (← addThm whole (mkAppN (mkConst ``Together.same) #[inl, P, rules0, sums0, u0, c1, given0, aims, H, chk, rules, sums, u, given, c0, e1, e2, e3, e4, ← mkCongrArg at' e5,
      mkApp4 (mkConst ``Exists.intro [1]) laws q more (mkApp4 (mkConst ``And.intro) q1.appFn!.appArg! q1.appArg! ok inner)]))
  let h ← addThm t (mkAppN (mkConst ``all_same [0]) #[α, motive, πs, rest, ← byRfl πs rest, all])
  let .app (.app _ _) q ← whnfD (mkAppN (mkConst ``Covered) #[inl, P, rules, sums, u, πs, c0, given, aims]) | throwError "Covered"
  let q1 := q.beta #[more]
  let .forallE _ β (.forallE _ _ body _) _ := q1.appFn!.appArg! | throwError "Covered"
  let ok ← members β (.lam `L β (body.lowerLooseBVars 1 1) .default) more
  g.assign (← addThm whole (mkAppN (mkConst ``Covered.same) #[inl, P, rules0, sums0, u0, πs, c1, given0, aims, rules, sums, u, given, c0, e1, e2, e3, e4, ← mkCongrArg at' e5,
    mkApp4 (mkConst ``Exists.intro [1]) laws q more (mkApp4 (mkConst ``And.intro) q1.appFn!.appArg! q1.appArg! ok h)]))

initialize for f in [``Small.Ctx.seg, ``Small.Ctx.start] do handlers.modify (·.insert f fun _ g _ => do unsafe kernelRfl g; return true)

/-- `covered h` proves `Covered ..`; h says what the search is to look for. -/
elab "covered " h:term : tactic => do
  noAsync
  let h ← instantiateMVars (← Tactic.elabTermEnsuringType h (mkConst ``Plot.Hunt))
  withTheReader Core.Context ({ · with maxHeartbeats := 0, maxRecDepth := 1000000 }) <| Tactic.liftMetaFinishingTactic fun g => M.run (unsafe proveCovered g h)

/-- `joined h l search` proves `Together ..` with the paths l. -/
elab "joined " h:term:max l:term:max search:term:max : tactic => do
  noAsync
  let H := (← instantiateMVars (← Tactic.getMainTarget)).appFn!.appArg!
  let h ← instantiateMVars (← Tactic.elabTermEnsuringType h (mkConst ``Plot.Hunt))
  let l ← instantiateMVars (← Tactic.elabTermEnsuringType l (toTypeExpr (List (List Bool))))
  let search ← instantiateMVars (← Tactic.elabTermEnsuringType search (← mkArrow (mkApp (mkConst ``List [0]) (mkConst ``Way)) H))
  withTheReader Core.Context ({ · with maxHeartbeats := 0, maxRecDepth := 1000000 }) <| Tactic.liftMetaFinishingTactic fun g => M.run (unsafe proveCovered g h (l, search))

unsafe def proveWays (g : MVarId) (l search : Lean.Expr) : M Unit := do
  let whole' ← instantiateMVars (← g.getType)
  let (``Walks, #[P, rules0, sums0, u0, H, chk]) := whole'.getAppFnArgs | throwError "not Walks"
  alignConsts whole'
  let ((rules, e1), (sums, e2), (u, e3)) := (← evaluated rules0, ← evaluated sums0, ← evaluated u0)
  let t := mkAppN (mkConst ``Walks) #[P, rules, sums, u, H, chk]
  let (way, lists) := (mkConst ``Way, toTypeExpr (List (List (List Bool))))
  let ways := mkApp (mkConst ``List [0]) way
  let l : List (List (List Bool)) := unsafeCast (← running lists l)
  let E : List Bool → Edge.Sym.Env := unsafeCast (← running (← mkArrow (toTypeExpr (List Bool)) (mkConst ``Edge.Sym.Env)) (mkApp4 (mkConst ``pathEnv) P rules sums u))
  let uv : Edge.Sym.Sum := unsafeCast (← running (mkConst ``Edge.Sym.Sum) u)
  let through (π : List Bool) := ((whole (E π) uv 1000000).bind fun r => closeOut π r.2.1 r.2.2).isSome
  let some πs := if l.isEmpty then some (Plot.treeOf through 40 []) else l.find? fun x => l.length == 1 || x.all through | throwError "no list of paths"
  let ws ← proveWalks P rules sums u πs
  let p := Lean.Expr.lam `w way (mkAppN (mkConst ``Way.Walked) #[P, rules, sums, u, .bvar 0]) .default
  let mut (all, rest) := (mkApp2 (mkConst ``all_nil [0]) way p, mkApp (mkConst ``List.nil [0]) way)
  for w in ws.reverse do
    let (x, h) ← wayOf P rules sums u w
    all := mkAppN (mkConst ``all_cons [0]) #[way, p, x, rest, h, all]
    rest := mkApp3 (mkConst ``List.cons [0]) way x rest
  let list ← addValue (← freshName "value") ways rest (← running ways rest)
  let h ← namedValue H (← running H (mkApp search list))
  progress "planned"
  let c ← mkFreshExprMVar (← mkEq (mkApp2 chk list h).headBeta (mkConst ``true))
  unfolded.set {}
  kernelDecide c.mvarId!
  let .app (.app _ α) q ← whnfD t | throwError "Walks"
  let q1 := q.beta #[list]
  let q2 := q1.appArg!.beta #[h]
  g.assign (← addThm whole' (mkAppN (mkConst ``Walks.same) #[P, rules0, sums0, u0, rules, sums, u, H, chk, e1, e2, e3, mkApp4 (mkConst ``Exists.intro [1]) α q list (mkApp4 (mkConst ``Exists.intro [1]) H q1.appArg! h
    (mkApp4 (mkConst ``And.intro) q2.appFn!.appArg! q2.appArg! all (← instantiateMVars c)))]))

/-- `walks l search` proves `Walks P rules sums u check` with the first list of paths in l that compiled code gets through (for l = [], with those that it finds), and with what the search finds on them. -/
elab "walks " l:term:max search:term:max : tactic => do
  noAsync
  let H := (← instantiateMVars (← Tactic.getMainTarget)).appFn!.appArg!
  let l ← instantiateMVars (← Tactic.elabTermEnsuringType l (toTypeExpr (List (List (List Bool)))))
  let search ← instantiateMVars (← Tactic.elabTermEnsuringType search (← mkArrow (mkApp (mkConst ``List [0]) (mkConst ``Way)) H))
  withTheReader Core.Context ({ · with maxHeartbeats := 0, maxRecDepth := 1000000 }) <| Tactic.liftMetaFinishingTactic fun g => M.run (unsafe proveWays g l search)

/-- `each_way l search` proves `∀ x ∈ c, Walks ..`; the search is given x. -/
elab "each_way " l:term:max search:term:max : tactic => do
  noAsync
  let t ← instantiateMVars (← Tactic.getMainTarget)
  let .forallE _ α (.forallE _ m body _) _ := t | throwError "not of the form ∀ x ∈ l, p x"
  let l ← instantiateMVars (← Tactic.elabTermEnsuringType l (toTypeExpr (List (List (List Bool)))))
  let search ← instantiateMVars (← Tactic.elabTermEnsuringType search (← mkArrow α (← mkArrow (mkApp (mkConst ``List [0]) (mkConst ``Way)) body.appFn!.appArg!)))
  withTheReader Core.Context ({ · with maxHeartbeats := 0, maxRecDepth := 1000000 }) <| Tactic.liftMetaFinishingTactic fun g => M.run do
    let p := Lean.Expr.lam `x α (body.lowerLooseBVars 1 1) .default
    unsafe alignConsts t
    let (c, e) ← unsafe evaluated m.appFn!.appArg!
    let all ← unsafe members α p c fun x h => proveWays h l (search.beta #[x])
    g.assign (← addThm t (mkAppN (mkConst ``all_same [0]) #[α, p, m.appFn!.appArg!, c, e, all]))

/-- `each_case t` takes `∀ x ∈ [a, b, ..], p x` apart and runs t on each part. -/
macro "each_case " t:tactic : tactic => `(tactic| (repeat' first | exact all_nil | refine all_cons ?_ ?_) <;> $t)

/-- `each_member` proves `∀ x ∈ l, p x` for a list that is written out, member by member. -/
elab "each_member" : tactic => do
  noAsync
  withTheReader Core.Context ({ · with maxHeartbeats := 0, maxRecDepth := 1000000 }) <| Tactic.liftMetaFinishingTactic fun g => M.run do
    let t ← instantiateMVars (← g.getType)
    let .forallE _ α (.forallE _ m body _) _ := t | throwError "not of the form ∀ x ∈ l, p x"
    let l := m.appFn!.appArg!
    let p := Lean.Expr.lam `x α (body.lowerLooseBVars 1 1) .default
    unsafe alignConsts l
    let (c, e) ← unsafe evaluated l
    g.assign (← addThm t (mkAppN (mkConst ``all_same [0]) #[α, p, l, c, e, ← unsafe members α p c]))

end NistP.Kernel
