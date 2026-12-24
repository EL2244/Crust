import NistP.GoSmall.Trace.Link.Fast
/-! # `tree_decide`: the checks on a tree that is written out, by the kernel (not trusted) -/
namespace NistP.GoSmall.Trace
open Lean Meta Elab NistP.Kernel Isa.Kernel

theorem and_of {a b : Bool} (x : a = true) (y : b = true) : (a && b) = true := by rw [x, y]; rfl

def curveOf (F : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let G ← whnfHeadPred F fun x => pure !(x.isAppOf ``forms384 || x.isAppOf ``forms521)
  pure (mkApp (mkConst ``Forms.ways) F, mkApp (mkConst (if G.isAppOf ``forms384 then ``right384 else ``right521)) G.appArg!)

/-- A proof of `e = true`. -/
unsafe def decideTree (e : Lean.Expr) : Isa.Kernel.M Lean.Expr := do
  let e := (← instantiateMVars e).headBeta
  let done (h : Lean.Expr) : Isa.Kernel.M Lean.Expr := do addThm (← mkEq e (mkConst ``true)) h
  let fast (L : Lean.Expr) (f eq : Name) : MetaM (Lean.Expr × Lean.Expr) := do
    let (W, right) ← curveOf L.appArg!
    pure (mkApp (mkConst f) W, ← mkAppM eq #[right])
  match e.getAppFnArgs with
  | (``and, #[a, b]) => done (← mkAppM ``and_of #[← decideTree a, ← decideTree b])
  | (``Tree.discreet, _) => done (← decideTree (← unfoldDefinition e))
  | (``Tree.guards, #[L, last, T, forks, t]) =>
    let (g, eq) ← fast L ``Secrets.fast ``fast_eq
    let (T, h) ← valueOf T
    let k (T : Lean.Expr) := mkAppN (mkConst ``Tree.guards) #[L, last, T, forks, t]
    let r ← match (← whnf forks).getAppFnArgs, ← node t with
      | (``List.nil, _), (``Tree.ret, #[a, v]) => do
        let (U, x) ← fold g T a
        pure (mkAppN (mkConst ``guards_ret) #[L, g, eq, last, T, a, v, U, x])
      | (``List.nil, _), (``Tree.fork, #[a, h, y, n]) => do pure (mkAppN (mkConst ``guards_last) #[L, last, T, a, h, y, n, ← decideTree (mkApp last t)])
      | (``List.cons, #[_, f, r]), (``Tree.fork, #[a, h, y, n]) => do
        let (free, turned) := (f == mkStrLit "" || f == mkStrLit "!", f == mkStrLit "!")
        let (U, x) ← fold g T a !free
        let w ← match ← node (if turned then n else y) with
          | (``Tree.ret, #[c, v]) => do
            let (V, w) ← fold g U c
            pure (mkAppN (mkConst ``refuses_ret) #[L, g, eq, U, c, v, V, ← holds (mkApp (mkConst ``refusal) v), w])
          | _ => mkEqRefl (mkConst ``true)
        let rest ← decideTree (mkAppN (mkConst ``Tree.guards) #[L, last, U, r, if turned then y else n])
        if free then
          pure (mkAppN (mkConst (if turned then ``guards_not else ``guards_free)) #[L, g, eq, last, T, r, a, h, y, n, U, x,
            ← holds (mkApp (mkConst ``not) (mkApp2 (mkConst ``Nat.testBit) (mkApp (mkConst ``Secrets.data) U) h)), w, rest])
        else
          pure (mkAppN (mkConst ``guards_asked) #[L, g, eq, last, T, f, r, a, h, y, n, U,
            ← holds (← mkAppM ``and #[← mkAppM ``bne #[f, mkStrLit ""], ← mkAppM ``bne #[f, mkStrLit "!"]]), x, ← holds (mkApp3 (mkConst ``asked) f a h), w, rest])
      | _, _ => throwError "the tree has another shape"
    done (← mkEqNDRec (← withLocalDeclD `T (mkConst ``Secrets) fun T => do mkLambdaFVars #[T] (← mkEq (k T) (mkConst ``true))) (← addThm (← mkEq (k T) (mkConst ``true)) r) (← mkEqSymm h))
  | (``Tree.blinded, #[L, T, t]) =>
    let (g, eq) ← fast L ``Secrets.fastBlind ``fastBlind_eq
    match ← node t with
    | (``Tree.ret, #[a, v]) =>
      let (U, x) ← fold g T a
      done (mkAppN (mkConst ``blinded_ret) #[L, g, eq, T, a, v, U, x])
    | (``Tree.fork, #[a, h, y, n]) =>
      let (U, x) ← fold g T a true
      done (mkAppN (mkConst ``blinded_fork) #[L, g, eq, T, a, h, y, n, U, x, ← decideTree (mkApp3 (mkConst ``Tree.blinded) L U y), ← decideTree (mkApp3 (mkConst ``Tree.blinded) L U n)])
    | _ => done (← mkEqRefl (mkConst ``true))
  | (``Tree.keeps, #[L, out, t]) =>
    unless out.isRawNatLit do
      let (v, h) ← valueOf out
      let v ← whnfD v
      let k (x : Lean.Expr) := do mkEq (mkApp3 (mkConst ``Tree.keeps) L x t) (mkConst ``true)
      return ← done (← mkEqNDRec (← withLocalDeclD `x (mkConst ``Nat) fun x => do mkLambdaFVars #[x] (← k x)) (← decideTree (mkApp3 (mkConst ``Tree.keeps) L v t)) (← mkEqSymm (← mkExpectedTypeHint h (← mkEq out v))))
    let list (a : Lean.Expr) := do
      let (W, right) ← curveOf L.appArg!
      let f := mkApp2 (mkConst ``keepsFast) W out
      let (u, x) ← fold (mkApp (mkConst ``test) f) (mkConst ``Unit.unit) a
      mkAppM ``keeps_of #[right, mkApp4 (mkConst ``all_of_fold) f a u x]
    match ← node t with
    | (``Tree.ret, #[a, _]) => done (← list a)
    | (``Tree.fork, #[a, h, y, n]) =>
      done (mkAppN (mkConst ``keeps_fork) #[L, out, a, h, y, n, ← list a, ← decideTree (mkApp3 (mkConst ``Tree.keeps) L out y), ← decideTree (mkApp3 (mkConst ``Tree.keeps) L out n)])
    | _ => done (← mkEqRefl (mkConst ``true))
  | (``Tree.spares, #[n, t, s, d]) =>
    let run (a : Lean.Expr) := do fold (mkApp (mkConst ``spare) n) (← mkAppM ``Prod.mk #[s, d]) a
    match ← node t with
    | (``Tree.ret, #[a, v]) =>
      let (u, x) ← run a
      done (mkAppN (mkConst ``spares_ret) #[n, a, v, s, d, u, x])
    | (``Tree.fork, #[a, h, y, z]) =>
      let (u, x) ← run a
      let below (t : Lean.Expr) := do decideTree (mkAppN (mkConst ``Tree.spares) #[n, t, ← mkAppM ``Prod.fst #[u], ← mkAppM ``Prod.snd #[u]])
      done (mkAppN (mkConst ``spares_fork) #[n, a, h, y, z, s, d, u, x, ← below y, ← below z])
    | _ => done (mkApp3 (mkConst ``spares_more) n s d)
  | (``List.all, #[_, l, g]) =>
    let (``Tree.calls, #[t]) := l.getAppFnArgs | holds e
    let (``Link.fine, #[c, F, lanes]) := (← whnfHeadPred g fun x => pure !x.isAppOf ``Link.fine).getAppFnArgs | throwError "not fine: {g}"
    let curve := mkConst (F.constName!.getPrefix ++ `paired)
    let f := mkApp3 (mkConst ``Link.fast) c F lanes
    let list (a : Lean.Expr) := do
      let (u, x) ← fold (mkApp (mkConst ``test) f) (mkConst ``Unit.unit) a
      pure (mkAppN (mkConst ``Link.calls_fine) #[c, F, lanes, curve, a, mkApp4 (mkConst ``all_of_fold) f a u x])
    let all (t : Lean.Expr) := do decideTree (← mkAppM ``List.all #[mkApp (mkConst ``Tree.calls) t, g])
    match ← node t with
    | (``Tree.ret, #[a, v]) => done (mkApp4 (mkConst ``Link.calls_ret) g a v (← list a))
    | (``Tree.fork, #[a, h, y, n]) => done (mkAppN (mkConst ``Link.calls_fork) #[g, a, h, y, n, ← list a, ← all y, ← all n])
    | _ => done (← mkEqRefl (mkConst ``true))
  | _ => holds e

elab "tree_decide" : tactic => do
  noAsync
  unfolded.set {}
  withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <| Tactic.liftMetaFinishingTactic fun g => do
    let t := (← instantiateMVars (← g.getType)).headBeta
    match t.getAppFnArgs with
    | (``And, #[m, c]) =>
      let (``Exists, #[_, b]) := c.getAppFnArgs | throwError "not ∃"
      let (x, y) := (← mkFreshExprMVar m, ← mkFreshExprMVar c)
      discard <| (Tactic.run x.mvarId! do Tactic.evalTactic (← `(tactic| first | exact ⟨_, .inl rfl⟩ | exact ⟨_, .inr rfl⟩))).run'
      M.run (unsafe proveCheck y.mvarId! b)
      g.assign (mkApp4 (mkConst ``And.intro) m c x y)
    | (``Eq, #[_, e, _]) => M.run do g.assign (← unsafe decideTree e)
    | _ => throwError "tree_decide: {t}"

set_option maxRecDepth 1000000 in
copies walk test Sym.step Sym.ends Sym.start Sym.knowing Forms.ways Book.oracle Book.turn Oracle.sig needed Secrets.fast Secrets.fastBlind keepsFast spare Link.fast Call.quiet asked refusal

end NistP.GoSmall.Trace
