import NistP.GoSmall.Check.TraceFind
import NistP.GoSmall.Check.TraceSecret
import Isa.Kernel.Eval
import NistP.Kernel.Ours
/-! # The checks on trees, in pieces for the kernel (not trusted) -/
namespace NistP.GoSmall.Trace
open Lean Meta Elab Isa.Kernel

-- These are not taken apart: they pass functions on, which cannot be written out.
initialize for f in [``Vector.act, `NistP.GoSmall.Trace.Link.fast] do handlers.modify (·.insert f fun _ g _ => do unsafe kernelRfl g; pure true)

def walk {σ α : Type} (g : σ → α → Option σ) : List α × σ → Option (List α × σ)
  | ([], _) => none
  | (c :: r, s) => match g s c with
    | some t => some (r, t)
    | none => none

theorem walk_fold {σ α : Type} {g : σ → α → Option σ} : ∀ {n l s x}, iter (walk g) n (l, s) = some x → ∃ a, l = a ++ x.1 ∧ a.foldlM g s = some x.2
  | 0, _, _, _, h => by cases h; exact ⟨[], rfl, rfl⟩
  | n + 1, [], _, _, h => by cases h
  | n + 1, c :: r, s, x, h => by
    simp only [iter, walk] at h
    cases e : g s c <;> rw [e] at h
    · cases h
    · obtain ⟨a, e1, e2⟩ := walk_fold h
      exact ⟨c :: a, by simp [e1], by simp [e, e2]⟩

theorem fold_all {σ α : Type} {g : σ → α → Option σ} {n l s x t} (h : iter (walk g) n (l, s) = some x) (e : x.1.isEmpty = true) (k : x.2 = t) : l.foldlM g s = some t := by
  obtain ⟨a, e1, e2⟩ := walk_fold h
  rw [e1, List.isEmpty_iff.1 e, List.append_nil, e2, k]
theorem fold_most {σ α : Type} {g : σ → α → Option σ} {n l s x t} (h : iter (walk g) n (l, s) = some x) (e : Nat.beq x.1.length 1 = true) (k : x.2 = t) : l.dropLast.foldlM g s = some t := by
  obtain ⟨a, e1, e2⟩ := walk_fold h
  obtain ⟨c, e⟩ := List.length_eq_one_iff.1 (Nat.eq_of_beq_eq_true e)
  rw [e1, e, List.dropLast_concat, e2, k]

theorem from_iter {T : Book} : ∀ {n x y}, iter T.turn n x = some y → T.from n x = true
  | 0, _, _, _ => rfl
  | n + 1, x, y, h => by
    simp only [iter, Book.from] at h ⊢
    cases e : T.turn x <;> rw [e] at h
    · cases h
    · exact from_iter h

variable {L : Ways} {O : Oracle} {keep : List Src}
theorem tree_more {t s} : Sym.tree L O keep t .more s = some s.next := by cases t <;> rfl
theorem tree_ret {calls vs k v s s' t} (e : s.knowing k 0 = s') (h : calls.foldlM (Sym.step L O) s' = some t) (z : t.ends L O keep vs v = true) :
    Sym.tree L O keep (.ret calls vs) (.ret k v) s = some t.next := by simp [Sym.tree, e, h, z]
theorem tree_fork {calls h a b k c x y s s' t n t' m} (e : s.knowing k 0 = s') (r : calls.foldlM (Sym.step L O) s' = some t) (z : (t.datum h).same c = true)
    (p : Sym.tree L O keep a x t = some n) (e' : t.knowing 0 n = t') (q : Sym.tree L O keep b y t' = some m) :
    Sym.tree L O keep (.fork calls h a b) (.fork k c x y) s = some m := by simp [Sym.tree, e, r, z, p, e', q]
theorem check_of {T : Book} {out inputs t E s X n y} (a : inputs.all (· < 1000) = true) (b : Nat.ble T.count 524288 = true) (c : iter T.turn T.count (0, 4096) = some y)
    (d : Sym.start L (T.oracle L.p) keep inputs = some s) (e : (E ((T.oracle L.p).sig L.p)).sets (T.oracle L.p) = X)
    (f : Sym.tree L (T.oracle L.p) out t X s = some n) : check L T keep out inputs t E = true := by
  simp only [check, Book.fine, a, b, from_iter c, d, e, f, Option.any_some, Option.isSome_some, Bool.and_self]

/-- The value of `e`, in the form `v`, and the proof. -/
unsafe def solve (e v : Expr) : Isa.Kernel.M (Expr × Expr) := do
  let g ← mkFreshExprMVar (← mkEq e v)
  kernelDecide g.mvarId!
  let v ← instantiateMVars v
  pure (v, ← addThm (← mkEq e v) (← instantiateMVars g))
unsafe def valueOf (e : Expr) : Isa.Kernel.M (Expr × Expr) := do solve e (← mkFreshExprMVar (← inferType e))
unsafe def someOf (e : Expr) : Isa.Kernel.M (Expr × Expr) := do
  let σ := (← whnfD (← inferType e)).appArg!
  let (v, h) ← solve e (mkApp2 (mkConst ``Option.some [0]) σ (← mkFreshExprMVar σ))
  pure (v.appArg!, h)
unsafe def holds (e : Expr) : Isa.Kernel.M Expr := (·.2) <$> solve e (mkConst ``true)

/-- `l.foldlM g s`, or without the last member. -/
unsafe def fold (g s l : Expr) (most := false) : Isa.Kernel.M (Expr × Expr) := do
  alignConsts l
  let n := (unsafeCast (← evalObj (← inferType l) l) : List NonScalar).length - most.toNat
  let (x, h) ← someOf (← mkAppM ``iter #[← mkAppM ``walk #[g], mkRawNatLit n, ← mkAppM ``Prod.mk #[l, s]])
  let rest ← mkAppM ``Prod.fst #[x]
  let e ← holds (← if most then mkAppM ``Nat.beq #[← mkAppM ``List.length #[rest], mkRawNatLit 1] else mkAppM ``List.isEmpty #[rest])
  let (t, k) ← valueOf (← mkAppM ``Prod.snd #[x])
  pure (t, ← mkAppM (if most then ``fold_most else ``fold_all) #[h, e, k])

partial def node (t : Expr) : MetaM (Name × Array Expr) := do
  let .const c _ := t.getAppFn | throwError "not written out: {t}"
  if t.isConst then if let some (.defnInfo d) := (← getEnv).find? c then return ← node d.value
  pure t.getAppFnArgs

unsafe def proveTree (L O out t X s : Expr) : Isa.Kernel.M (Expr × Expr) := do
  let knowing (s k n : Expr) := valueOf (mkApp3 (mkConst ``Sym.knowing) s k n)
  let zero := mkNatLit 0
  let step := mkApp2 (mkConst ``Sym.step) L O
  let (n, h) ← match ← node t, ← node X with
    | _, (``XTree.more, _) => pure (mkApp (mkConst ``Sym.next) s, mkAppN (mkConst ``tree_more) #[L, O, out, t, s])
    | (``Tree.ret, #[calls, vs]), (``XTree.ret, #[k, v]) => do
      let (s', e) ← knowing s k zero
      let (u, h) ← fold step s' calls
      let z ← holds (mkAppN (mkConst ``Sym.ends) #[L, O, u, out, vs, v])
      pure (mkApp (mkConst ``Sym.next) u, mkAppN (mkConst ``tree_ret) #[L, O, out, calls, vs, k, v, s, s', u, e, h, z])
    | (``Tree.fork, #[calls, h, a, b]), (``XTree.fork, #[k, c, x, y]) => do
      let (s', e) ← knowing s k zero
      let (u, r) ← fold step s' calls
      let z ← holds (mkApp2 (mkConst ``DT.same) (mkApp2 (mkConst ``Sym.datum) u h) c)
      let (n, p) ← proveTree L O out a x u
      let (u', e') ← knowing u zero n
      let (m, q) ← proveTree L O out b y u'
      pure (m, mkAppN (mkConst ``tree_fork) #[L, O, out, calls, h, a, b, k, c, x, y, s, s', u, n, u', m, e, r, z, p, e', q])
    | _, _ => throwError "the trees have other shapes"
  pure (n, ← addThm (← mkEq (mkAppN (mkConst ``Sym.tree) #[L, O, out, t, X, s]) (← mkAppM ``Option.some #[n])) h)

/-- `∃ T, check L T ..` -/
unsafe def proveCheck (g : MVarId) (b : Expr) : Isa.Kernel.M Unit := do
  let some (_, e, _) := b.bindingBody!.eq? | throwError "check"
  let #[L, _, keep, out, inputs, t, E] := e.getAppArgs | throwError "check"
  let find := mkAppN (mkConst ``findBook) #[L, keep, inputs, t, E]
  alignConsts find
  let found : IO Book := unsafeCast (← evalObj (← inferType find) find)
  let found ← found
  progress s!"{found.count} atoms"
  let ty := mkConst ``Book
  let T ← addValue (← freshName "tables") ty (← quoteValue ty (unsafeCast found)).1 (unsafeCast found)
  let p := mkRawNatLit (unsafeCast (← evalObj (mkConst ``Ways) L) : Ways).p
  let O := mkApp2 (mkConst ``Book.oracle) T p
  let count := mkApp (mkConst ``Book.count) T
  let (s, d) ← someOf (mkAppN (mkConst ``Sym.start) #[L, O, keep, inputs])
  progress "expected"
  let (X, e) ← valueOf (mkApp2 (mkConst ``RTree.sets) O (E.beta #[mkApp2 (mkConst ``Oracle.sig) O p]))
  progress "calls"
  let (n, f) ← proveTree L O out t X s
  progress "atoms"
  let (y, c) ← someOf (← mkAppM ``iter #[mkApp (mkConst ``Book.turn) T, count, ← mkAppM ``Prod.mk #[mkNatLit 0, mkNatLit 4096]])
  let (xs, _, _) ← forallMetaTelescope (← inferType (mkConst ``check_of))
  for (x, v) in xs.zip #[L, keep, T, out, inputs, t, E, s, X, n, y] do x.mvarId!.assign v
  let a ← holds (← instantiateMVars (← inferType xs[11]!)).appFn!.appArg!
  let k ← holds (mkApp2 (mkConst ``Nat.ble) count (mkNatLit 524288))
  let h ← addThm (b.beta #[T]) (mkAppN (mkConst ``check_of) #[L, keep, T, out, inputs, t, E, s, X, n, y, a, k, c, d, e, f])
  g.assign (mkApp4 (mkConst ``Exists.intro [1]) ty b T h)

elab "check_decide" : tactic => do
  noAsync
  unfolded.set {}
  withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <| Tactic.liftMetaFinishingTactic fun g => do
    let (``Exists, #[_, b]) := (← instantiateMVars (← g.getType)).getAppFnArgs | throwError "not ∃"
    M.run (unsafe proveCheck g b)

end NistP.GoSmall.Trace
