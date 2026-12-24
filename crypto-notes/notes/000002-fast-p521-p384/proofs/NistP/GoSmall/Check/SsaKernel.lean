import NistP.GoSmall.Check.SsaFast
/-!
# Runs, checked by the kernel (not trusted)

`follow x : P, s, d` (d = 0: all forks) defines the tree `x`, written out, and proves `x.follows : Follows P d s x`.  Compiled code runs ahead; the kernel checks each piece.
-/
namespace NistP.GoSmall.Trace.Ssa
open Lean Meta Elab Isa.Kernel

theorem Follows.iter {P d t} : ∀ {n s s'}, iter (goStep P) n s = some s' → Follows P d s' t → Follows P d s t
  | 0, _, _, e, h => by cases e; exact h
  | n + 1, s, _, e, h => by
    simp only [Isa.Kernel.iter, goStep] at e
    cases c : step P s <;> rw [c] at e <;> first | exact .go c (iter e h) | cases e
theorem Follows.fast {P d t n s s'} (e : fastK P n s = some s') (h : Follows P d s' t) : Follows P d s t := .iter (fastS_closed ▸ e) h
theorem Follows.ask' {P d s c c' h y n a b} (e : stepK P s = .ask c h y n) (r : c.reverse = c') (x : Follows P d y a) (z : Follows P d n b) :
    Follows P (d.map (· + 1)) s (.fork c' h a b) := r ▸ .ask (stepK_eq ▸ e) x z
theorem Follows.ret' {P d s c c' v} (e : stepK P s = .ret c v) (r : c.reverse = c') : Follows P d s (.ret c' v) := r ▸ .ret (stepK_eq ▸ e)

theorem Follows.more' {P d s} (e : stepK P s = .more) : Follows P d s .more := .more (stepK_eq ▸ e)

/-- The number of steps up to a fork or the end. -/
def ahead (P : Linked) (s : S) : IO Nat := do
  let mut (s, n) := (s, 0)
  repeat
    let .go t := step P s | break
    (s, n) := (t, n + 1)
  if let .stuck e := step P s then throw (.userError s!"stuck after {n} steps: {e} at {repr (s.now.code.take 1)}")
  pure n

/-- The states between the pieces of n steps, with their proofs. -/
unsafe def pieces (P : Expr) (p : Linked) (n : Nat) (s : Expr) (last : Option Expr := none) : Isa.Kernel.M (Array (Nat × Expr × Expr × Expr)) := do
  let σ := mkConst ``S
  let oTy := mkApp (mkConst ``Option [0]) σ
  let some' := mkApp2 (mkConst ``Option.some [0]) σ
  let mut (cur, o, done, most, out) := (s, (unsafeCast (← evalObj σ s) : S), 0, 1000, #[])
  while done < n do
    let m := min most (n - done)
    let some o' := iter (goStep p) m o | throwError "steps"
    progress s!"{m} steps from {done}"
    let lhs := mkApp3 (mkConst ``fastK) P (mkRawNatLit m) cur
    kernelCost.set 0
    let (stmt, prf) := (fun c => mkApp3 (mkConst ``Eq [1]) oTy lhs (some' c), fun c => mkApp2 (mkConst ``Eq.refl [1]) oTy (some' c))
    let (c, t) ← match last.filter fun _ => done + m == n with
      | some c => do pure (c, ← addThm (stmt c) (prf c))
      | none => writeOut σ (inSome σ lhs) (unsafeCast o') stmt prf
    most := max 100 (min (4 * most) (m * 15000000 / ((← kernelCost.get) + 1)))
    out := out.push (m, cur, c, t)
    (cur, o, done) := (c, o', done + m)
  pure out

def chain (P d t : Expr) (run : Array (Nat × Expr × Expr × Expr)) (h : Expr) : Expr :=
  run.foldr (fun (m, a, b, e) h => mkAppN (mkConst ``Follows.fast) #[P, d, t, mkRawNatLit m, a, b, e, h]) h

/-- Long runs are cut after 1, 1 + stretch, 1 + 2·stretch, … steps; `x.cut.PATH.i` is the state there and `x.cut.PATH.i.on` leads to the next. -/
def stretch := 200000
def cutName (x : Name) (path : String) (i : Nat) : Name := (x ++ `cut).str s!"p{path}_{i}"

unsafe def plan (x : Name) (p : Linked) : Nat → String → S → Isa.Kernel.M Unit
  | 0, _, _ => pure ()
  | depth + 1, path, s => do
    let n ← ahead p s
    let mut (s, done) := (s, 0)
    if stretch < n then
      for i in [0:(n - 1) / stretch + 1] do
        let m := if i == 0 then 1 else stretch
        let some t := iter (goStep p) m s | throwError "steps"
        discard <| addValue (cutName x path i) (mkConst ``S) (← quoteValue (mkConst ``S) (unsafeCast t)).1 (unsafeCast t)
        (s, done) := (t, done + m)
    let some t := iter (goStep p) (n - done) s | throwError "steps"
    if let .ask _ _ y z := step p t then plan x p depth (path ++ "y") y; plan x p depth (path ++ "n") z

/-- The tree and the proof; forks are followed `depth` deep. -/
unsafe def followAux (x : Name) (P : Expr) (p : Linked) (all : Bool) : Nat → String → Expr → Isa.Kernel.M (Expr × Expr)
  | 0, _, s => pure (mkConst ``Tree.more, mkApp2 (mkConst ``Follows.cut) P s)
  | depth + 1, path, s => do
    let σ := mkConst ``S
    let (d, d') := if all then (toExpr (none : Option Nat), toExpr (none : Option Nat)) else (toExpr (some (depth + 1)), toExpr (some depth))
    alignConsts s
    let n ← ahead p (unsafeCast (← evalObj σ s))
    let solve (e : Expr) (v : Expr) (how : MVarId → Isa.Kernel.M Unit) : Isa.Kernel.M (Expr × Expr) := do
      let g ← mkFreshExprMVar (← mkEq e v)
      how g.mvarId!
      let v ← instantiateMVars v
      pure (v, ← addThm (← mkEq e v) (← instantiateMVars g))
    let cuts := if (← getEnv).contains (cutName x path 0) then (n - 1) / stretch + 1 else 0
    let first ← if cuts == 0 then pure #[] else pieces P p 1 s (mkConst (cutName x path 0))
    let from' := if cuts == 0 then s else mkConst (cutName x path (cuts - 1))
    alignConsts from'
    let run ← pieces P p (n - if cuts == 0 then 0 else 1 + (cuts - 1) * stretch) from'
    let s' := (run.back?.map (·.2.2.1)).getD from'
    let ν := mkConst ``Next
    let (v, e) ← writeOut ν (fun _ => throwError "proof") (unsafeCast (step p (unsafeCast (← evalObj σ s'))))
      (fun c => mkApp3 (mkConst ``Eq [1]) ν (mkApp2 (mkConst ``stepK) P s') c) fun c => mkApp2 (mkConst ``Eq.refl [1]) ν c
    let w ← whnfD v
    let turn (c : Expr) := do solve (← mkAppM ``List.reverse #[c]) (← mkFreshExprMVar (← inferType c)) kernelDecide
    let (t, h) ← match w.getAppFnArgs with
      | (``Next.ask, #[c, h, y, z]) => do
        let (c', r) ← turn c
        let (a, u) ← followAux x P p all depth (path ++ "y") y
        let (b, z') ← followAux x P p all depth (path ++ "n") z
        pure (mkApp4 (mkConst ``Tree.fork) c' h a b, mkAppN (mkConst ``Follows.ask') #[P, d', s', c, c', h, y, z, a, b, e, r, u, z'])
      | (``Next.ret, #[c, u]) => do
        let (c', r) ← turn c
        pure (mkApp2 (mkConst ``Tree.ret) c' u, mkAppN (mkConst ``Follows.ret') #[P, d, s', c, c', u, e, r])
      | _ => pure (mkConst ``Tree.more, mkApp4 (mkConst ``Follows.more') P d s' e)
    let stmt := mkApp4 (mkConst ``Follows) P d s t
    pure (t, ← addThm stmt (chain P d t first ((List.range (cuts - 1)).foldr (fun i h => mkApp3 (mkConst (cutName x path i ++ `on)) d t h) (chain P d t run h))))

def withRun (x : Ident) (P s : Term) (k : Name → Expr → Linked → Expr → Isa.Kernel.M Unit) : Command.CommandElabM Unit := Command.liftTermElabM do
  noAsync
  let P ← instantiateMVars (← Term.elabTermEnsuringType P (mkConst ``Linked) <* Term.synthesizeSyntheticMVarsNoPostponing)
  let s ← instantiateMVars (← Term.elabTermEnsuringType s (mkConst ``S) <* Term.synthesizeSyntheticMVarsNoPostponing)
  Isa.Kernel.M.run do
    unsafe alignConsts P
    let p : Linked ← unsafe ((unsafeCast : Obj → Linked) <$> evalObj (mkConst ``Linked) P)
    k ((← getCurrNamespace) ++ x.getId) P p s

elab "follow " x:ident " : " P:term ", " s:term ", " d:num : command => withRun x P s fun name P p s => do
  let (t, h) ← unsafe followAux name P p (d.getNat == 0) (if d.getNat == 0 then 100 else d.getNat) "" s
  discard <| addPlain name (mkConst ``Tree) t
  addDecl <| .thmDecl { name := name ++ `follows, levelParams := [], type := mkApp4 (mkConst ``Follows) P (toExpr (if d.getNat == 0 then none else some d.getNat)) s (mkConst name), value := h }

elab "follow_plan " x:ident " : " P:term ", " s:term ", " d:num : command => withRun x P s fun name _ p s => do
  unsafe (evalObj (mkConst ``S) s >>= fun o => plan name p d.getNat "" (unsafeCast o))

/-- The stretches whose number is j modulo k. -/
elab "follow_part " x:ident " : " P:term ", " s:term ", " j:num ", " k:num : command => withRun x P s fun name P p _ => do
  let cuts := ((← getEnv).constants.fold (fun l c _ => if c.getPrefix == name ++ `cut then c :: l else l) []).toArray.qsort Name.lt
  for (c, at') in cuts.zipIdx do
    let [path, i] := c.getString!.splitOn "_" | throwError "name"
    let next := cutName name (path.drop 1).toString (i.toNat! + 1)
    if at' % k.getNat == j.getNat && cuts.contains next then
      unsafe alignConsts (mkConst c)
      let run ← unsafe pieces P p stretch (mkConst c) (mkConst next)
      withLocalDeclD `d (toTypeExpr (Option Nat)) fun d => withLocalDeclD `t (mkConst ``Tree) fun t => withLocalDeclD `h (mkApp4 (mkConst ``Follows) P d (mkConst next) t) fun h => do
        addDecl <| .thmDecl { name := c ++ `on, levelParams := [], type := ← mkForallFVars #[d, t, h] (mkApp4 (mkConst ``Follows) P d (mkConst c) t),
                              value := ← mkLambdaFVars #[d, t, h] (chain P d t run h) }

end NistP.GoSmall.Trace.Ssa
