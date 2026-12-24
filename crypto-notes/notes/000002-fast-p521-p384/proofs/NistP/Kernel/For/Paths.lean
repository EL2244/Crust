import NistP.Edge.Sym.StepSound
import NistP.Kernel.Word
import NistP.Kernel.For.Kept
/-! # The paths of a function, in the kernel: common beginnings are run once -/
namespace NistP.Kernel
open Isa.Kernel
open Lean Meta NistP.Edge.Sym Isa.Sym

/-- `rfl`, which only the kernel checks. -/
elab "any_rfl%" : term <= t => do
  let some (_, a, _) := (← instantiateMVars t).eq? | throwError "not an equation"
  mkExpectedTypeHint (← mkEqRefl a) t

def along (E : Edge.Sym.Env) (π : List Bool) : Edge.Sym.Env := { E with path := π }

theorem move_along (E π) : move (along E π) = move E := by cases E; exact any_rfl%
theorem target_along (E π) : target (along E π) = target E := by cases E; exact any_rfl%
theorem choose_along (E π) : choose (along E π) = choose E := by cases E; exact any_rfl%
theorem opening_along (E π) : opening (along E π) = opening E := by cases E; exact any_rfl%
theorem closing_along (E π) : closing (along E π) = closing E := by cases E; exact any_rfl%

theorem finds_along {E tg} (T : Finds E tg) (π) : Finds (along E π) tg := fun f => target_along E π ▸ T f

theorem iter_ends {E tg L fin} (T : Finds E tg) (hL : E.path.length ≤ L) : ∀ {n c d}, iter (move E tg L) n c = some d → Ends E fin d → Ends E fin c
  | 0, _, _, e, h => by cases e; exact h
  | n + 1, c, d, e, h => by
    simp only [iter] at e
    split at e
    · exact move_ends T hL ‹_› (iter_ends T hL e h)
    · cases e

/-- On all paths that begin with ρ, c leads to d. -/
def Via (E : Edge.Sym.Env) (ρ : List Bool) (c d : Conf) : Prop :=
  ∀ π, ρ <+: π → π.length ≤ Cells.far → ∀ fin, Ends (along E π) fin d → Ends (along E π) fin c

theorem Via.root {E tg n c d} (T : Finds E tg) (e : iter (move E tg Cells.far) n c = some d) : Via E [] c d :=
  fun π _ l _ h => iter_ends (finds_along T π) l (move_along E π ▸ e) h

theorem Via.test {E tg ρ i nz n c d d' d''} (T : Finds E tg) (h : Via E ρ c d) (hi : Nat.beq ρ.length i = true) (e : choose E i nz d = some d')
    (k : iter (move E tg Cells.far) n d' = some d'') : Via E (ρ ++ [nz]) c d'' := fun π p l fin z => by
  obtain ⟨r, rfl⟩ := p
  cases Nat.eq_of_beq_eq_true hi
  exact h _ ⟨[nz] ++ r, (List.append_assoc ..).symm⟩ l fin (choose_ends (E := along E _) (i := ρ.length) (nz := nz) (by simp [along]) (by rw [choose_along]; exact e) (iter_ends (finds_along T _) l (by rw [move_along]; exact k) z))

theorem Via.leaf {E tg ρ π L u ins n c d d' outs s} (T : Finds E tg) (h : Via E ρ c d) (p : ρ = π) (hL : (Nat.beq π.length L && Nat.ble L Cells.far) = true) (a : opening E u = some (ins, c))
    (k : iter (move E tg L) n d = some d') (b : closing E u d' = some (outs, s)) : ∃ n, whole (along E π) u n = some (ins, outs, s) := by
  subst p
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hL
  exact whole_ends (by rw [opening_along]; exact a) (fun fin z => h ρ (List.prefix_refl _) (hL.1 ▸ hL.2) fin
    (iter_ends (finds_along T ρ) (Nat.le_of_eq hL.1) (by rw [move_along]; exact k) z)) (by rw [closing_along]; exact b)

theorem pathEnv_along {P rules sums u E} (e : pathEnv P rules sums u [] = E) (π) : pathEnv P rules sums u π = along E π := e ▸ rfl

/-- The copies for the kernel are made once, under the name of this module. -/
elab "copies " cs:ident* : command => Elab.Command.liftTermElabM do
  for c in cs do
    let c ← realizeGlobalConstNoOverload c
    let (k, h) ← forKernel' (mkConst c)
    discard <| addPlain (c ++ `k2) (← inferType k) k
    addDecl <| .thmDecl { name := c ++ `k2_eq, levelParams := [], type := ← mkEq (mkConst (c ++ `k2)) (mkConst c), value := h }
set_option kernel.close true in
copies targetIn target move choose opening closing

abbrev Inl := String → Option (List V → Run V)

/-- One level of `comp` -/
elab "layer%" : term => do
  let some q ← getUnfoldEqnFor? ``comp | throwError "comp"
  forallTelescope (← inferType (mkConst q)) fun xs t => do
    withLocalDeclD `go (← mkArrow (mkConst ``Edge.Code) (mkConst ``Box)) fun go =>
      mkLambdaFVars #[xs[0]!, xs[1]!, xs[2]!, xs[3]!, go, xs[4]!] (t.appArg!.replace fun e => if e.isAppOfArity ``comp 4 then some go else none)
def layer : Edge.Sym.Env → (String → Target) → Inl → Nat → (Edge.Code → Box) → Edge.Code → Box := layer%

@[noinline] def BaseIO.lazily {α : Type} (f : Unit → α) : BaseIO α := pure (f ())

@[noinline] unsafe def memoComp (E : Edge.Sym.Env) (tg : String → Target) (i : Inl) (most : Nat) (seen : IO.Ref (Std.HashMap USize (Edge.Code × Box))) (c : Edge.Code) : Box := unsafeBaseIO do
  if let some x := (← seen.get)[ptrAddrUnsafe c]? then return x.2
  let x ← BaseIO.lazily fun _ => layer E tg i most (memoComp E tg i most seen) c
  seen.modify (·.insert (ptrAddrUnsafe c) (c, x))
  return x

@[noinline] unsafe def memoCall (E : Edge.Sym.Env) (tg : String → Target) (go : Nat → Edge.Code → Box) (seen : IO.Ref (Std.HashMap String (Option (List V → Run V)))) (f : String) :
    Option (List V → Run V) := unsafeBaseIO do
  if let some x := (← seen.get)[f]? then return x
  let x ← BaseIO.lazily fun _ => byBody E tg go f
  seen.modify (·.insert f x)
  return x

@[noinline] unsafe def memoTarget (E : Edge.Sym.Env) (short : String → Nat) (seen : IO.Ref (Std.HashMap String Target)) (f : String) : Target := unsafeBaseIO do
  if let some x := (← seen.get)[f]? then return x
  let x ← BaseIO.lazily fun _ => (target E f).allow (short f)
  seen.modify (·.insert f x)
  return x

/-- `comp E (atOnce E d)` for compiled code, which builds the functions of each piece of code once. -/
unsafe def memoBox (E : Edge.Sym.Env) (tg : String → Target)  (d : Nat) : BaseIO (Nat → Edge.Code → Box) := do
  let i ← match d with | 0 => pure (bySummary E tg) | d + 1 => pure (memoCall E tg (← memoBox E tg d) (← IO.mkRef {}))
  let (a, b) := (← IO.mkRef {}, ← IO.mkRef {})
  return fun n => memoComp E tg i n (if n == 0 then a else b)

register_option kernel.stretch : Nat := { defValue := 24000000, descr := "allocations of the kernel in one piece of a run" }

register_option kernel.stretches : Nat := { defValue := 40, descr := "pieces of a run in a part that a plan leaves" }

/-- A state written out, with a proof of what it says of its statements that rests on the earlier state cur (natively was) only. -/
unsafe def writeApart (σ cur : Lean.Expr) (was o : Obj) : M Lean.Expr := do
  let (v, #[h]) ← quoteValue σ o | throwError "one proof in a state"
  let p ← whnfR (← instantiateMVars (← inferType h.var))
  let #[base, next, rev, memo, flags] := p.getAppArgs | throwError "not Inv"
  let b := mkApp (mkConst ``S.b) (mkApp (mkConst ``Conf.s) cur)
  let x ← mkAppM ``Prod.mk #[mkApp (mkConst ``Bld.next) b, ← mkAppM ``Prod.mk #[mkApp (mkConst ``Bld.rev) b, ← mkAppM ``Prod.mk #[mkApp (mkConst ``Bld.memo) b, mkApp (mkConst ``Bld.flags) b]]]
  let y ← mkAppM ``Prod.mk #[next, ← mkAppM ``Prod.mk #[rev, ← mkAppM ``Prod.mk #[memo, flags]]]
  let t := (← inferType (mkConst ``redo)).bindingDomain!
  let B := (unsafeCast was : Conf).s.b
  let parts := let l := (added B (unsafeCast o : Conf).s.b).toArray; (List.range (l.size / 500 + 1)).map fun i => (l.extract (500 * i) (500 * i + 500)).toList      -- long lists are too deep for some kernels
  let mut (x, now, inv) := (x, (B.next, B.rev, B.memo, B.flags), mkApp (mkConst ``Bld.inv) b)
  for (l, i) in parts.zipIdx do
    now := redo l now
    let z ← if i + 1 = parts.length then pure y else do addValue (← freshName "value") (mkConst ``Made) (← quoteValue (← inferType y) (unsafeCast now)).1 (unsafeCast now)
    let l ← addValue (← freshName "value") t (← quoteValue t (unsafeCast l)).1 (unsafeCast l)
    let step := mkAppN (mkConst ``redo_inv) #[base, l, x, z, inv, ← addThm (← mkEq (mkApp2 (mkConst ``redo) l x) z) (← mkEqRefl z)]
    (x, inv) := (z, ← addThm (← if i + 1 = parts.length then pure p else inferType step) step)
  h.var.mvarId!.assign inv
  addValue (← freshName "value") σ (← instantiateMVars v) o

/-- Runs `f` (natively `step`) from the constant `s` until it stops, or for the steps and to the state given: the number of steps, the last state and the proof of `iter f n s = some t`.
A plan leaves long stretches to other modules. -/
unsafe def runOut (σ f : Lean.Expr) (step : Obj → Option Obj) (s : Lean.Expr) (most : IO.Ref Nat) (goal : Option (Nat × Lean.Expr) := none) : M (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let oTy := mkApp (mkConst ``Option [0]) σ
  let it := mkApp2 (mkConst ``iter) σ f
  let st ← readThe (IO.Ref Store)
  let (fk, hf) ← match (← st.get).proved[it]? with
    | some r => pure r
    | none => do
      let (fk, hf) ← forKernel it
      let fk ← addPlain (← freshName "fn") (← inferType it) fk
      let hf ← addThm (← mkEq fk it) hf
      st.modify fun s => { s with proved := s.proved.insert it (fk, hf) }
      pure (fk, hf)
  let sm := mkApp2 (mkConst ``Option.some [0]) σ
  let eq := mkApp3 (mkConst ``Eq [1]) oTy
  let mut cur := s
  let mut o ← evalObj σ s
  let mut steps := #[]
  let mut done := 0
  let mut measured := false
  repeat      -- most: the effort of compiled code that makes a piece
    let mut (o', m, cost) := (o, 0, 0)
    let limit ← most.get
    if let some (_, leave) := (← planning.get).filter fun _ => measured then
      while cost ≤ limit * kernel.stretches.get (← getOptions) do
        let h ← effort
        let some x := step o' | break
        o' := x; m := m + 1; cost := cost + (← effort) - h + 20
      if cost > 4 * limit then
        progress s!"{m} steps left"
        let c ← writeApart σ cur o o'
        steps := steps.push (m, cur, c, ← leave (eq (mkApp2 it (mkRawNatLit m) cur) (sm c)) (cost * 100000 / limit))
        cur := c; o := o'; measured := false
        continue
      (o', m, cost) := (o, 0, 0)
    while cost ≤ limit && goal.all (done + m < ·.1) do
      let h ← effort
      let some x := step o' | break
      let c := (← effort) - h + 20
      if m > 0 && c > limit then break
      o' := x; m := m + 1; cost := cost + c
    if m == 0 then break
    progress s!"{m} steps"
    let lhs := mkApp2 fk (mkRawNatLit m) cur
    kernelCost.set 0
    let refl (c : Lean.Expr) := mkApp2 (mkConst ``Eq.refl [1]) oTy (sm c)
    let (c, t) ← match goal.filter (·.1 == done + m) with
      | some (_, c) => do pure (c, ← addThm (eq lhs (sm c)) (refl c))
      | none => writeOut σ (inSome σ lhs) o' (fun c => eq lhs (sm c)) refl
    let t := mkApp6 (mkConst ``Eq.subst [1]) (← inferType it) (.lam `g (← inferType it) (eq (mkApp2 (.bvar 0) (mkRawNatLit m) cur) (sm c)) .default) fk it hf t
    measured := 2 * cost > limit; done := done + m
    if 2 * cost > limit then most.set (max 2000 (min (3 * limit) ((limit + cost * kernel.stretch.get (← getOptions) / ((← kernelCost.get) + 1)) / 2)))
    steps := steps.push (m, cur, c, t)
    cur := c; o := o'
  let r := sm cur
  let mut count := 0
  let mut prf := mkApp2 (mkConst ``Eq.refl [1]) oTy r
  for (m, a, b, t) in steps.reverse do
    prf := mkAppN (mkConst ``iter_add) #[σ, f, mkRawNatLit m, mkRawNatLit count, a, b, r, t, prf]
    count := count + m
  progress s!"run: {count} steps in {steps.size} pieces"
  return (mkRawNatLit count, cur, ← addThm (eq (mkApp2 it (mkRawNatLit count) s) r) prf)

/-- A stretch that a plan has left -/
unsafe def runLeft : Handler := fun _ g e => do
  let (``iter, #[σ, f, n, s]) := e.getAppFnArgs | return false
  let some (_, _, .app _ c) := (← instantiateMVars (← g.getType)).eq? | return false
  let #[E, tg, L] := f.getAppArgs | return false
  alignConsts e
  let env : Edge.Sym.Env := unsafeCast (← evalObj (mkConst ``Edge.Sym.Env) E)
  let find : String → Target := unsafeCast (← evalObj (← inferType tg) tg)
  let (_, _, h) ← runOut σ f (unsafeCast (moveBy env find ((← memoBox env find 6) 0) (L.rawNatLit?.getD Cells.far))) s (← IO.mkRef 20000) (n.rawNatLit?.map (·, c))
  g.assign h
  return true
initialize handlers.modify (·.insert ``move (unsafe runLeft))

/-- Names are compared by their numbers first. -/
def sameName (f g : String) : Bool := bif Nat.beq (nameKey f) (nameKey g) then f == g else false
theorem sameName_eq (f g) : sameName f g = (f == g) := by
  unfold sameName
  cases e : Nat.beq (nameKey f) (nameKey g)
  · exact (beq_eq_false_iff_ne.2 fun c => by subst c; simp at e).symm
  · rfl
def lookName (f : String) : List (String × Edge.Func) → Option Edge.Func
  | [] => none
  | x :: r => bif sameName f x.1 then some x.2 else lookName f r
def targetBy (E : Edge.Sym.Env) (f : String) : Target :=
  bif E.sums.any (sameName ·.name f) then .sums (E.sums.filter (sameName ·.name f)) else
    match lookName f E.funcs with
    | some F => .body F (E.rules.filter (sameName ·.name f)) 0
    | none => .none
theorem targetBy_eq (E f) : targetBy E f = target E f := by
  have : ∀ l, lookName f l = l.lookup f := fun l => by
    induction l with
    | nil => rfl
    | cons x r ih => rw [lookName, sameName_eq, ih, List.lookup]; cases f == x.1 <;> rfl
  simp only [targetBy, target, sameName_eq, this]; rfl
def targetsOf (E : Edge.Sym.Env) (l : List (Nat × List (String × Nat))) : List (Nat × List (String × Target)) := l.map fun x => (x.1, x.2.map fun f => (f.1, (targetBy E f.1).allow f.2))
def nameTable (l : List (Nat × List (String × Target))) : Trie (List (String × Target)) := l.foldr (fun x t => t.set x.1 x.2) Trie.nil
theorem finds_table {E l t} (e : nameTable (targetsOf E l) = t) : Finds E (targetIn t) := finds_in e.symm fun x hx y hy => by
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨f, -, rfl⟩ := List.mem_map.1 hy
  exact ⟨f.2, congrArg (Target.allow f.2) (targetBy_eq ..)⟩

/-- The names that are asked for in runs along the paths, and whether all calls are short (a search). -/
unsafe def namesUsed (E : Edge.Sym.Env) (u : Edge.Sym.Sum) (paths : List (List Bool)) : BaseIO (List (Nat × List (String × Nat))) := do
  let seen ← IO.mkRef ({} : Std.HashMap String Target)
  let tg := memoTarget E (fun _ => 0) seen
  let bx := (← memoBox E tg 6) 0
  let long ← IO.mkRef ({} : Std.HashSet USize)
  let out (L : Nat) (c : Conf) (stack : List (USize × Nat × Nat)) : BaseIO (Conf × List (USize × Nat × Nat)) := do      -- body, frames, step
    let mut (c, stack, n) := (c, stack, 0)
    for x in stack do long.modify (·.insert x.1)
    repeat
      let some d ← BaseIO.lazily fun _ => moveBy E tg bx L c | break
      c := d; n := n + 1
      let k := c.todo.length
      repeat
        let x :: r := stack | break
        if x.2.1 ≤ k then break
        if n > x.2.2 + 60 then long.modify (·.insert x.1)
        stack := r
      if let (.st b, .back .. :: _) := (c.ctl, c.todo) then
        if stack.head?.all (·.2.1 < k) then stack := (ptrAddrUnsafe b, k, n) :: stack
    return (c, stack)
  let rec go (i : Nat) (c : Conf) (stack : List (USize × Nat × Nat)) (l : List (List Bool)) : BaseIO Unit := do
    let (c, stack) ← out Cells.far c stack
    if l.contains [] then discard <| out i c stack
    for nz in [true, false] do
      let l := l.filterMap fun | b :: r => if b == nz then some r else none | [] => none
      unless l.isEmpty do if let some d := choose E i nz c then go (i + 1) d stack l
  if let some (_, c) := opening E u then go 0 c [] paths
  let names := (← seen.get).toList.mergeSort (·.1 ≤ ·.1)
  let long ← long.get
  let names := names.map fun (f, t) => (f, match t with | .body F .. => if long.contains (ptrAddrUnsafe F.body) then 0 else 64 | _ => 0)
  return (names.map (nameKey ·.1)).eraseDups.map fun k => (k, names.filter (nameKey ·.1 == k))

theorem env_of {P rules sums u ds g r n o} (h : P.data.map datum = ds) (hg : globsFrom ds = g) (hr : rawFrom ds 0 = r) (hn : u.objs.length = n) (ho : u.over = o) :
    pathEnv P rules sums u [] = ⟨P.funcs, g, sums, rules, [], [], [], n, o, [], [], r, []⟩ := by subst h hg hr hn ho; rfl
theorem data_cons {d l x y} (a : datum d = x) (b : List.map datum l = y) : List.map datum (d :: l) = x :: y := by rw [← a, ← b]; rfl

/-- The values of `datum` that this module and those below it have proved -/
initialize dataExt : SimplePersistentEnvExtension (Lean.Expr × Name × Name) (Std.HashMap Lean.Expr (Name × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := fun m x => m.insert x.1 x.2, addImportedFn := fun a => a.foldl (fun m l => l.foldl (fun m x => m.insert x.1 x.2) m) {} }

/-- For a written program: a constant E with the proof of `pathEnv P rules sums u [] = E`. -/
unsafe def proveEnv (P rules sums u : Lean.Expr) : M (Lean.Expr × Lean.Expr) := do
  let value (e : Lean.Expr) : M (Lean.Expr × Lean.Expr) := do
    let t ← inferType e
    let x ← mkFreshExprMVar t
    let h ← mkFreshExprMVar (← mkEq e x)
    kernelDecide h.mvarId!
    let x ← instantiateMVars x
    let x ← if x.isConst then pure x else addValue (← freshName "value") t x (← evalObj t x)
    pure (x, ← addThm (← mkEq e x) (← instantiateMVars h))
  let kept (e : Lean.Expr) (make : M (Lean.Expr × Lean.Expr)) : M (Lean.Expr × Lean.Expr) := do
    if let some (x, h) := (dataExt.getState (← getEnv))[e]? then return (mkConst x, mkConst h)
    let (x, h) ← make
    modifyEnv (dataExt.addEntry · (e, x.constName!, h.constName!))
    pure (x, h)
  let data := mkApp (mkConst ``Edge.Program.data) P
  let all := mkApp (← mkAppM ``List.map #[mkConst ``datum]) data
  let (ds, h) ← kept all do
    let mut (cells, rest) := (#[], ← whnfD data)
    while rest.isAppOf ``List.cons do cells := cells.push rest; rest ← whnfD rest.appArg!
    let ty := (← inferType all).appArg!
    let mut (y, b) := (mkApp (mkConst ``List.nil [0]) ty, ← mkEqRefl (mkApp (mkConst ``List.nil [0]) ty))
    for c in cells.reverse do
      let d := c.appFn!.appArg!
      let (x, a) ← kept d (value (mkApp (mkConst ``datum) d))
      b := mkAppN (mkConst ``data_cons) #[d, c.appArg!, x, y, a, b]
      y := mkApp3 (mkConst ``List.cons [0]) ty x y
    let ds ← addPlain (← freshName "value") (← inferType all) y
    pure (ds, ← addThm (← mkEq all ds) b)
  let keptValue (e : Lean.Expr) := kept e (value e)
  let ((g, hg), (r, hr)) := (← keptValue (mkApp (mkConst ``globsFrom) ds), ← keptValue (mkApp2 (mkConst ``rawFrom) ds (mkRawNatLit 0)))
  alignConsts u
  let uv : Edge.Sym.Sum := unsafeCast (← evalObj (mkConst ``Edge.Sym.Sum) u)
  let (n, o) := (mkRawNatLit uv.objs.length, toExpr uv.over)
  let p := mkAppN (mkConst ``env_of) #[P, rules, sums, u, ds, g, r, n, o, h, hg, hr, ← mkEqRefl n, ← mkEqRefl o]
  let some (ty, l, v) := (← instantiateMVars (← inferType p)).eq? | unreachable!
  alignConsts v
  let E ← addValue (← freshName "value") ty v (← evalObj ty v)
  return (E, ← addThm (← mkEq l E) p)

/-- For the constant E (an environment without path), u and the paths: the inputs, and for each path the results, the state and a proof of
`∃ n, whole (along E π) u n = some (ins, outs, s)`. -/
unsafe def provePaths (E u : Lean.Expr) (paths : List (List Bool)) : M (Lean.Expr × Array (List Bool × Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let conf := mkConst ``Conf
  let svs := mkApp (mkConst ``List [0]) (mkConst ``SV)
  let sm (t x : Lean.Expr) := mkApp2 (mkConst ``Option.some [0]) t x
  let value (t e : Lean.Expr) : M (Lean.Expr × Lean.Expr) := do
    let x ← mkFreshExprMVar t
    let h ← mkFreshExprMVar (← mkEq e (sm t x))
    kernelRfl h.mvarId!
    let x ← instantiateMVars x
    pure (x, ← addThm (← mkEq e (sm t x)) (← instantiateMVars h))
  alignConsts E
  let env : Edge.Sym.Env := unsafeCast (← evalObj (mkConst ``Edge.Sym.Env) E)
  let names ← namesUsed env (unsafeCast (← evalObj (mkConst ``Edge.Sym.Sum) u)) paths
  let all := mkApp (mkConst ``nameTable) (mkApp2 (mkConst ``targetsOf) E (toExpr names))
  let t ← mkFreshExprMVar (← inferType all)
  let ht ← mkFreshExprMVar (← mkEq all t)
  kernelRfl ht.mvarId!
  let t ← instantiateMVars t
  let tg := mkApp (mkConst ``targetIn) t
  let T ← addThm (mkApp2 (mkConst ``Finds) E tg) (mkApp4 (mkConst ``finds_table) E (toExpr names) t (← instantiateMVars ht))
  let find := memoTarget env (fun f => ((names.findSome? (·.2.lookup f)).getD 0)) (← IO.mkRef {})
  let bx := (← memoBox env find 6) 0
  let most ← IO.mkRef 20000
  let run (L c : Lean.Expr) : M (Lean.Expr × Lean.Expr × Lean.Expr) := do
    runOut conf (mkApp3 (mkConst ``move) E tg L) (unsafeCast (moveBy env find bx (L.rawNatLit?.getD Cells.far))) c most
  let parts (a b x : Lean.Expr) : M (Lean.Expr × Lean.Expr) := do      -- the two halves of a pair that is written out
    let v := (← getConstInfo x.constName!).value!
    let #[_, _, p, q] := v.getAppArgs | throwError "not a pair"
    let name (t y : Lean.Expr) : M Lean.Expr := do
      if y.isConst then return y
      let c ← addPlain (← freshName "value") t y
      let o ← evalObj (mkApp2 (mkConst ``Prod [0, 0]) a b) x
      let o := if y == p then (unsafeCast o : Obj × Obj).1 else (unsafeCast o : Obj × Obj).2
      (← readThe (IO.Ref Store)).modify fun st => { st with values := st.values.insert c.constName! o }
      align c o
      pure c
    pure (← name a p, ← name b q)
  let far := mkConst ``Cells.far
  let (x, ha) ← value (mkApp2 (mkConst ``Prod [0, 0]) svs conf) (mkApp2 (mkConst ``opening) E u)
  let (ins, c0) ← parts svs conf x
  let (n, d, h) ← run far c0
  let via (ρ : List Bool) (d : Lean.Expr) := mkApp4 (mkConst ``Via) E (toExpr ρ) c0 d
  let rec go (fuel : Nat) (ρ : List Bool) (d h : Lean.Expr) (l : List (List Bool)) : M (Array (List Bool × Lean.Expr × Lean.Expr × Lean.Expr)) := do
    let fuel + 1 := fuel | throwError "path too long"
    let mut out := #[]
    if l.contains [] then
      let L := mkRawNatLit ρ.length
      let (n, d', k) ← run L d
      let (y, b) ← value (mkApp2 (mkConst ``Prod [0, 0]) svs (mkConst ``S)) (mkApp3 (mkConst ``closing) E u d')
      let (outs, s) ← parts svs (mkConst ``S) y
      let π := toExpr ρ
      let p := mkAppN (mkConst ``Via.leaf) #[E, tg, π, π, L, u, ins, n, c0, d, d', outs, s, T, h, ← mkEqRefl π, ← mkEqRefl (mkConst ``true), ha, k, b]
      out := out.push (ρ, outs, s, ← addThm (← instantiateMVars (← inferType p)).headBeta p)
    for nz in [true, false] do
      let l := l.filterMap fun | b :: r => if b == nz then some r else none | [] => none
      if l.isEmpty then continue
      let i := mkRawNatLit ρ.length
      let (d', e) ← value conf (mkApp4 (mkConst ``choose) E i (toExpr nz) d)
      let (n, d'', k) ← run far d'
      let h ← addThm (via (ρ ++ [nz]) d'') (mkAppN (mkConst ``Via.test) #[E, tg, toExpr ρ, i, toExpr nz, n, c0, d, d', d'', T, h, ← mkEqRefl (mkConst ``true), e, k])
      out := out ++ (← go fuel (ρ ++ [nz]) d'' h l)
    pure out
  pure (ins, ← go 1000 [] d (← addThm (via [] d) (mkAppN (mkConst ``Via.root) #[E, tg, n, c0, d, T, h])) paths)

/-- `path_runs x E u paths` defines `x.ins` and, for path number k, `x.outs_k`, `x.s_k` and the theorem `x.runs_k`. -/
elab "path_runs " x:ident E:term:max u:term:max l:term:max : command => Elab.Command.liftTermElabM do
  noAsync
  let el (t : Syntax.Term) (ty : Lean.Expr) := do instantiateMVars (← Elab.Term.elabTermEnsuringType t ty <* Elab.Term.synthesizeSyntheticMVarsNoPostponing)
  let (E, u) := (← el E (mkConst ``Edge.Sym.Env), ← el u (mkConst ``Edge.Sym.Sum))
  let ty := toTypeExpr (List (List Bool))
  let l ← unsafe evalExpr (List (List Bool)) ty (← el l ty)
  let name := (← getCurrNamespace) ++ x.getId
  withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <| M.run do
    let (ins, r) ← unsafe provePaths E u l
    discard <| addPlain (name ++ `ins) (← inferType ins) ins
    for π in l, k in [0:l.length] do
      let some (_, outs, s, h) := r.find? (·.1 == π) | throwError "path"
      discard <| addPlain (name ++ .mkSimple s!"outs_{k}") (← inferType outs) outs
      discard <| addPlain (name ++ .mkSimple s!"s_{k}") (← inferType s) s
      addDecl <| .thmDecl { name := name ++ .mkSimple s!"runs_{k}", levelParams := [], type := ← inferType h, value := h }

end NistP.Kernel
