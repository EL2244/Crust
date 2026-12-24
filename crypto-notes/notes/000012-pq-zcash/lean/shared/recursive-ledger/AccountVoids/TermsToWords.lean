import Lean
import AccountVoids.LiteralVoids
/-! Terms to bytes, for code: a value on terms against a family of values on byte words, equal once finitely many terms keep apart. -/
namespace LedgerRules.LiteralVoids.TermBytesModel
/-- the operations on terms -/
class Src where
  lt : Term → Term → Bool
  s : Acct
  P : ChainCircuits.Par
def Src.o [S : Src] : Ops Term := symOps S.lt
def NS [S : Src] (p : Nat) : Prop := p ≠ S.s.1
abbrev Tag (g : Nat) : Prop := (g != 4 && g != 33) = true
variable [S : Src]
/-- a word type with a map from terms that commutes with hashes and numbers -/
structure Tgt : Type 1 where
  W : Type
  [dec : DecidableEq W]
  o : Ops W
  f : Term → W
  hH : ∀ g xs, f (S.o.H g xs) = o.H g ((tau g xs).map f)
  hn : ∀ k, f (S.o.num k) = o.num k
  inv : W → Term
  li : ∀ x, inv (f x) = x
  sd : W
  hs : f (.seed S.s.1) = o.H ChainCircuits.DomainTagNumber.key [sd]
  hz : ∀ j, f (nm S.s j) = (ChainCircuits.pak o ChainCircuits.box sd j).pk o S.P
  kn : List W → W → Bool
  hk : ∀ K x, kn (K.map f) (f x) = Term.known K x
attribute [instance] Tgt.dec
/-- the pairs in L keep apart and keep their order -/
def Good (t : Tgt) (L : List (Term × Term)) : Prop := ∀ y ∈ L, (t.f y.1 = t.f y.2 → y.1 = y.2) ∧ t.o.lt (t.f y.1) (t.f y.2) = S.o.lt y.1 y.2
/-- one finite list of pairs of terms, chosen before the word type -/
def Box (p : Tgt → Prop) : Prop := ∃ L, ∀ t, Good t L → p t
theorem Box.all {p} (h : ∀ t, p t) : Box p := ⟨[], fun t _ => h t⟩
theorem Box.mono {p q} (a : Box p) (h : ∀ t, p t → q t) : Box q := let ⟨L, a⟩ := a; ⟨L, fun t g => h t (a t g)⟩
theorem Box.and {p q} (a : Box p) (b : Box q) : Box fun t => p t ∧ q t := let ⟨L, a⟩ := a; let ⟨M, b⟩ := b
  ⟨L ++ M, fun t g => ⟨a t fun x u => g x (List.mem_append_left _ u), b t fun x u => g x (List.mem_append_right _ u)⟩⟩
theorem Box.list {α} {p : α → Tgt → Prop} (h : ∀ x, Box (p x)) : ∀ l : List α, Box fun t => ∀ x ∈ l, p x t
  | [] => .all fun _ => nofun | a :: l => ((h a).and (Box.list h l)).mono fun _ z => List.forall_mem_cons.2 z
class Mp (α : Type) (β : outParam (Tgt → Type)) where mp : ∀ t, α → β t
export Mp (mp)
class Cst (α : Type) [Mp α fun _ => α] : Prop where eq : ∀ t (x : α), mp t x = x
class Inj (α : Type) {β} [Mp α β] : Prop where inj : ∀ a b : α, Box fun t => mp t a = mp t b → a = b
def R {α β} [Mp α β] (x : α) (y : ∀ t, β t) : Prop := Box fun t => y t = mp t x
variable {α γ ε : Type} {β δ ζ : Tgt → Type}
theorem R.rfl [Mp α β] {x : α} : R x fun t => mp t x := .all fun _ => Eq.refl _
theorem R.cst [Mp α fun _ => α] [Cst α] {x : α} : R x fun _ => x := .all fun t => (Cst.eq t x).symm
theorem R.sub [Mp α β] [Mp γ δ] {e : γ} {a : α} {a'} (F : ∀ t, β t → δ t) (h : R a a') (k : R e fun t => F t (mp t a)) : R e fun t => F t (a' t) :=
  (Box.and h k).mono fun t z => (congrArg (F t) z.1).trans z.2
theorem R.subC [Mp α fun _ => α] [Cst α] [Mp γ δ] {e : γ} {a : α} {a'} (F : ∀ t, α → δ t) (h : R a a') (k : R e fun t => F t a) : R e fun t => F t (a' t) :=
  R.sub F h (by simpa only [Cst.eq] using k)
instance : Mp Term Tgt.W := ⟨Tgt.f⟩
instance : Inj Term := ⟨fun a b => ⟨[(a, b)], fun _ g => (g _ (.head _)).1⟩⟩
macro "atoms " ts:term,* : command => do
  let cs ← ts.getElems.mapM fun t => do
    let a ← `(instance : Mp $t fun _ => $t := ⟨fun _ x => x⟩); let b ← `(instance : Cst $t := ⟨fun _ _ => rfl⟩); pure #[a, b]
  return ⟨Lean.mkNullNode (cs.flatten.map (·.raw))⟩
atoms Nat, Int, Bool, UInt64, Prop, PUnit, Ordering, Ev, Role, NRef, INote, IForm, Rev, Pol, AggOp, Ext, ChainCircuits.Ck
instance (priority := low) [Mp α fun _ => α] [Cst α] : Inj α := ⟨fun _ _ => .all fun _ h => by simpa only [Cst.eq] using h⟩
instance [Mp α β] : Mp (List α) fun t => List (β t) := ⟨fun t => List.map (mp t)⟩
instance [Mp α β] : Mp (Option α) fun t => Option (β t) := ⟨fun t => Option.map (mp t)⟩
instance [Mp α β] : Mp (Except ChainCircuits.Ck α) fun t => Except ChainCircuits.Ck (β t) := ⟨fun t => Except.map (mp t)⟩
instance [Mp α β] [Mp γ δ] : Mp (α × γ) fun t => β t × δ t := ⟨fun t x => (mp t x.1, mp t x.2)⟩
instance : Mp (Doc Term) fun t => Doc t.W := ⟨fun t => Criterion.dmap t.f⟩
instance [Mp α fun _ => α] [Cst α] : Cst (List α) := ⟨fun t x => (List.map_congr_left fun a _ => Cst.eq t a).trans (List.map_id' x)⟩
instance [Mp α fun _ => α] [Cst α] : Cst (Option α) := ⟨fun t x => by cases x; rfl; exact congrArg some (Cst.eq t _)⟩
instance [Mp α fun _ => α] [Cst α] : Cst (Except ChainCircuits.Ck α) := ⟨fun t x => by cases x; rfl; exact congrArg _ (Cst.eq t _)⟩
instance [Mp α fun _ => α] [Cst α] [Mp γ fun _ => γ] [Cst γ] : Cst (α × γ) := ⟨fun t _ => Prod.ext (Cst.eq t _) (Cst.eq t _)⟩
instance [Mp α β] [Inj α] : Inj (List α) := ⟨fun a => by
  induction a with
  | nil => intro b; cases b; exact .all fun _ _ => rfl; exact .all fun _ => nofun
  | cons x a ih =>
    intro b; cases b with
    | nil => exact .all fun _ => nofun
    | cons y b => exact ((Inj.inj x y).and (ih b)).mono fun t z e => by injection e with u v; rw [z.1 u, z.2 v]⟩
instance [Mp α β] [Inj α] : Inj (Option α) := ⟨fun a b => by
  cases a <;> cases b
  · exact .all fun _ _ => rfl
  · exact .all fun _ => nofun
  · exact .all fun _ => nofun
  · exact (Inj.inj _ _).mono fun t z e => congrArg _ (z (Option.some.inj e))⟩
instance [Mp α β] [Inj α] [Mp γ δ] [Inj γ] : Inj (α × γ) := ⟨fun a b => ((Inj.inj a.1 b.1).and (Inj.inj a.2 b.2)).mono fun _ z e =>
  Prod.ext (z.1 (congrArg Prod.fst e)) (z.2 (congrArg Prod.snd e))⟩
instance : Inj (Doc Term) := ⟨fun a => by
  induction a with
  | w x => intro b; cases b <;> first | exact (Inj.inj x _).mono fun _ z e => congrArg _ (z (Doc.w.inj e)) | exact .all fun _ => nofun
  | n x => intro b; cases b <;> first | exact .all fun _ e => congrArg _ (Doc.n.inj e) | exact .all fun _ => nofun
  | nil => intro b; cases b <;> first | exact .all fun _ _ => rfl | exact .all fun _ => nofun
  | cons x y p q => intro b; cases b <;> first | exact ((p _).and (q _)).mono fun _ z e => congr (congrArg _ (z.1 (Doc.cons.inj e).1)) (z.2 (Doc.cons.inj e).2) | exact .all fun _ => nofun
  | set x p => intro b; cases b <;> first | exact (p _).mono fun _ z e => congrArg _ (z (Doc.set.inj e)) | exact .all fun _ => nofun⟩
theorem Inj.via [Mp α β] [Mp γ δ] [Inj γ] (g : α → γ) (g' : ∀ t, β t → δ t) (i : ∀ a b, g a = g b → a = b) (h : ∀ x, R (g x) fun t => g' t (mp t x)) : Inj α :=
  ⟨fun a b => ((Inj.inj (g a) (g b)).and (Box.and (h a) (h b))).mono fun _ z e => i _ _ (z.1 (z.2.1.symm.trans ((congrArg _ e).trans z.2.2)))⟩

open Lean Meta Elab Tactic
structure G where (S α β i e y : Expr)
def G.ty (g : G) : Expr := mkAppN (mkConst ``R) #[g.S, g.α, g.β, g.i, g.e, g.y]
def tgt (S : Expr) := mkApp (mkConst ``Tgt) S
/-- (β, instance, Cst instance) -/
def mpFor (S α : Expr) : MetaM (Option (Expr × Expr × Option Expr)) := do
  let s ← whnfD (← inferType α)
  unless s == mkSort 1 do return none
  if (← whnfR α).isForall then return none
  let β ← mkFreshExprMVar (← mkArrow (tgt S) (mkSort 1))
  let some i ← (try synthInstance? (mkApp3 (mkConst ``Mp) S α β) catch _ => pure none) | return none
  let β ← instantiateMVars β
  let c ← if β.isLambda && !β.bindingBody!.headBeta.hasLooseBVars || (← withNewMCtxDepth (isDefEq β (mkLambda `t .default (tgt S) α))) then
      (try synthInstance? (mkApp3 (mkConst ``Cst) S α i) catch _ => pure none) else pure none
  return some (β, i, c)
def mkMp (S α β i t a : Expr) := mkAppN (mkConst ``Mp.mp) #[S, α, β, i, t, a]
partial def chain (e : Expr) : MetaM Bool := do
  if e.isFVar then return true
  if let .proj _ _ s := e then return ← chain s
  if let .const c _ := e.getAppFn then
    if let some p := (← getEnv).getProjectionFnInfo? c then
      if !p.fromClass && e.getAppNumArgs == p.numParams + 1 then return ← chain e.appArg!
  return false
/-- put a (or its image) in place of a'; F rebuilds the right side. Returns the side goal, the main goal and the new right argument. -/
def subst1 (m : MVarId) (g : G) (t a a' : Expr) (F : Expr → Expr) (plain : Bool) : MetaM (Option (List MVarId × MVarId × Expr × (Expr → Expr))) := do
  let α ← instantiateMVars (← inferType a)
  let some (β, i, c) ← mpFor g.S α | return none
  let useC := plain && c.isSome
  let img (x : Expr) := if useC then x else mkMp g.S α β i t x
  if a' == img a then return some ([], m, a', img)
  let Fe ← withLocalDeclD `z (← inferType a') fun z => mkLambdaFVars #[t, z] (F z)
  let y' ← mkLambdaFVars #[t] (F (img a))
  let k ← m.withContext (mkFreshExprSyntheticOpaqueMVar ({ g with y := y' }).ty)
  if (← chain a) then
    if ← withNewMCtxDepth (isDefEq a' (img a)) then m.assign k; return some ([], k.mvarId!, img a, img)
  let a'l ← mkLambdaFVars #[t] a'
  let h ← m.withContext (mkFreshExprSyntheticOpaqueMVar (G.ty ⟨g.S, α, β, i, a, a'l⟩))
  m.assign (if useC then mkAppN (mkConst ``R.subC) #[g.S, α, g.α, g.β, i, c.get!, g.i, g.e, a, a'l, Fe, h, k]
    else mkAppN (mkConst ``R.sub) #[g.S, α, g.α, β, g.β, i, g.i, g.e, a, a'l, Fe, h, k])
  return some ([h.mvarId!], k.mvarId!, img a, img)
def getG (m : MVarId) : MetaM (Option G) := do
  let ty := (← instantiateMVars (← m.getType)).headBeta.consumeMData
  if ty.isAppOfArity ``R 6 then let a := ty.getAppArgs; return some ⟨a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!⟩ else return none
partial def tidy (e : Expr) : Expr := let e' := e.consumeMData.headBeta
  if e' == e then e else tidy e'
def reGoal (m : MVarId) (g : G) (t e e' : Expr) : MetaM MVarId := do m.replaceTargetDefEq ({ g with e, y := ← mkLambdaFVars #[t] e' }).ty
/-- normalise the arguments at the positions ps; gen: also generalise them. -/
def normArgs (m : MVarId) (g : G) (t f f' : Expr) (as as' : Array Expr) (ps : List Nat) (plain gen : Bool) : MetaM (List MVarId × MVarId × List FVarId) := do
  let mut side := []; let mut m := m; let mut as' := as'; let mut gs : Array (Nat × (Expr → Expr)) := #[]
  for p in ps do
    let cur := as'
    if let some (s, k, n, img) ← subst1 m g t as[p]! as'[p]! (fun z => mkAppN f' (cur.set! p z)) plain then
      side := side ++ s; m := k; as' := as'.set! p n
      if gen && !as[p]!.isFVar then gs := gs.push (p, img)
  if gs.isEmpty then return (side, m, [])
  let decls ← gs.mapM fun (p, _) => do let ty ← inferType as[p]!; pure (`x, fun (_ : Array Expr) => pure ty)
  let ty ← withLocalDeclsD decls fun xs => do
    let mut a := as; let mut a' := as'
    for (x, (p, img)) in xs.zip gs do a := a.set! p x; a' := a'.set! p (img x)
    mkForallFVars xs (← (xs.zip gs).foldrM (fun (x, (p, _)) b => do mkArrow (← mkEq as[p]! x) b) ({ g with e := mkAppN f a, y := ← mkLambdaFVars #[t] (mkAppN f' a') }).ty)
  let k ← m.withContext (mkFreshExprSyntheticOpaqueMVar ty)
  m.assign (mkAppN (mkAppN k (gs.map fun (p, _) => as[p]!)) (← gs.mapM fun (p, _) => mkEqRefl as[p]!))
  let (xs, k) ← k.mvarId!.introN (2 * gs.size)
  return (side, k, xs.toList)
def closeRfl (m : MVarId) : MetaM Bool := m.withContext do
  let some g ← getG m | return false
  let r ← withLocalDeclD `t (tgt g.S) fun t => do
    let e' := (mkApp g.y t).headBeta
    if let some (_, _, some c) ← mpFor g.S g.α then
      if ← isDefEq e' g.e then return some (mkAppN (mkConst ``R.cst) #[g.S, g.α, g.i, c, g.e])
    if ← isDefEq e' (mkMp g.S g.α g.β g.i t g.e) then return some (mkAppN (mkConst ``R.rfl) #[g.S, g.α, g.β, g.i, g.e])
    return none
  if let some p := r then m.assign p; return true else return false
def dataPos (f : Expr) (n : Nat) : MetaM (List Nat) := do
  let i ← getFunInfoNArgs f n
  return (List.range n).filter fun p => match i.paramInfo[p]? with | some q => !q.hasFwdDeps && !q.isInstImplicit | none => true
/-- case on pattern variables until the left match reduces, then reduce both sides -/
partial def splitM (m : MVarId) (fuel : Nat := 12) : MetaM (List MVarId) := m.withContext do
  let some g ← getG m | return [m]
  match ← withTransparency .all (withAtLeastTransparency .default (reduceMatcher? g.e)) with
  | .reduced e => withLocalDeclD `t (tgt g.S) fun t => do
    match ← withDefault (reduceMatcher? (mkApp g.y t).headBeta) with
    | .reduced e' => return [← reGoal m g t e e']
    | _ => throwError "right match stuck{indentExpr (mkApp g.y t).headBeta}"
  | .stuck v =>
    let mut x := none
    for a in v.getAppArgs do
      if x.isNone && a.isFVar then
        let ty ← whnfD (← inferType a)
        if let .const c _ := ty.getAppFn then
          if (← getConstInfo c).isInductive && c != ``Core && c != ``Src then x := some a.fvarId!
    let some x' := x | throwError "stuck match{indentExpr v}"
    if fuel == 0 then throwError "fuel"
    let gs ← m.cases x'
    return (← gs.toList.mapM fun s => splitM s.mvarId (fuel - 1)).flatten
  | _ => throwError "not a match"
def opens : List Lean.Name := [`LedgerRules.ChainCircuits.val, `LedgerRules.ChainCircuits.hGap, `LedgerRules.ChainCircuits.hQuad, `LedgerRules.ChainCircuits.box, `LedgerRules.ChainCircuits.Virt.empty]
def okUnfold (c : Lean.Name) : Bool := (`LedgerRules).isPrefixOf c || [``Function.comp, ``id, ``Prod.map, ``bne, ``Ne, ``Option.join, ``List.idxOf, ``List.headD,
  ``List.getD, ``List.contains, ``Option.filter, ``Option.bind, ``Option.map, ``Option.getD, ``Option.all, ``Option.any, ``Option.toList, ``Option.isSome, ``Option.isNone,
  ``List.isEmpty, ``List.head?, ``List.tail, ``Except.toOption, ``List.flatMap, ``Except.bind, ``Option.orElse, ``List.count].contains c
def tryHyps (m : MVarId) (f : Expr) : MetaM (Option (List MVarId)) := m.withContext do
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if d.isImplementationDetail then continue
    let b := (← instantiateMVars d.type).getForallBody
    if b.isAppOfArity ``R 6 && b.appFn!.appArg!.headBeta.getAppFn == f then
      if let some r ← observing? (m.apply d.toExpr) then return some r
  return none
def hasHyp (f : Expr) : MetaM Bool := do
  for d in (← getLCtx).decls.toList.filterMap id do
    if d.isImplementationDetail then continue
    let b := (← instantiateMVars d.type).getForallBody
    if b.isAppOfArity ``R 6 && b.appFn!.appArg!.headBeta.getAppFn == f then return true
  return false
/-- one step; none: stuck -/
def stepR (m : MVarId) : MetaM (Option (List MVarId)) := m.withContext do
  let ty := (← instantiateMVars (← m.getType)).headBeta
  if ty.isForall then return some [(← m.intro1).2]
  let some g ← getG m | (do if ← m.assumptionCore then return some [] else return none)
  let r ← withLocalDeclD `t (tgt g.S) fun t => do
    let e := tidy g.e; let e' := tidy (mkApp g.y t)
    let g := { g with e }
    let m ← reGoal m g t e e'
    if e.isFVar || (e == e') || (e'.isAppOfArity ``Mp.mp 6 && e'.appArg! == e) || (← chain e) then
      if ← closeRfl m then return some []
    let lt (e : Expr) : Option (Expr × Expr × Expr) := match e with
      | .letE _ ty v b _ => some (ty, v, b) | _ => none
    if let (some (ty, v, b), some (ty', v', b')) := (lt e, lt e') then
      if (← mpFor g.S ty).isNone || (← chain v) || !(← isTypeCorrect (mkLambda `x .default ty b)) then return some [← reGoal m g t (b.instantiate1 v) (b'.instantiate1 v')]
      let f := mkLambda `x .default ty b; let f' := mkLambda `x .default ty' b'
      let m ← reGoal m g t (mkApp f v) (mkApp f' v')
      let (s, k, _) ← normArgs m { g with e := mkApp f v } t f f' #[v] #[v'] [0] true true
      return some (s ++ [k])
    if let (.proj n i s, .proj _ _ s') := (e, e') then
      let some (sd, k, _, _) ← subst1 m g t s s' (fun z => .proj n i z) false | return none
      if ← closeRfl k then return some sd else return none
    let f := e.getAppFn; let f' := e'.getAppFn; let as := e.getAppArgs; let as' := e'.getAppArgs
    if f.isFVar then
      let f' := mkAppN f' (as'.extract 0 (as'.size - as.size)); let as' := as'.extract (as'.size - as.size) as'.size
      if f == f' then
        let (s, k, _) ← normArgs m g t f f' as as' (List.range as.size) true false
        if ← closeRfl k then return some s else return none
      let (s, k, _) ← normArgs m g t f f' as as' (List.range as.size) false false
      return (← tryHyps k f).map (s ++ ·)
    let .const c _ := f | return none
    unless f'.isConstOf c && as.size == as'.size do
      if ← closeRfl m then return some [] else return none
    if let some mi ← getMatcherInfo? c then
      let ps := (List.range mi.numDiscrs).map (· + mi.getFirstDiscrPos)
      let (s, k, _) ← normArgs m g t f f' as as' ps true true
      return some (s ++ (← splitM k))
    let env ← getEnv
    let pi := env.getProjectionFnInfo? c
    if let some p := pi then
      if let some s := as[p.numParams]? then
        if opens.any s.isAppOf then
          let red (as : Array Expr) : MetaM Expr := do
            let some u ← unfoldDefinition? as[p.numParams]! | throwError "open"
            let some v ← projectCore? (← whnfCore u) p.i | throwError "open2"
            return (mkAppN v (as.extract (p.numParams + 1) as.size)).headBeta
          return some [← reGoal m g t (← red as) (← red as')]
        if let (some v, some v') := (← projectCore? s p.i, ← projectCore? as'[p.numParams]! p.i) then
          if !p.fromClass then return some [← reGoal m g t (mkAppN v (as.extract (p.numParams + 1) as.size)) (mkAppN v' (as'.extract (p.numParams + 1) as.size))]
    let ps ← dataPos f as.size
    if ← hasHyp f then
      if let some r ← observing? (do
        let (s, k, _) ← normArgs m g t f f' as as' ps false false
        let some r ← tryHyps k f | failure
        return s ++ r) then return some r
    let q := `LedgerRules.LiteralVoids.TermBytesModel.CoreTerms ++ c
    if env.contains q then
      if let some r ← observing? (do m.apply (← mkConstWithFreshMVarLevels q)) then return some r
    -- a function on closed types
    let rest := (List.range as.size).filter (!ps.contains ·)
    if rest.all (fun p => as[p]! == as'[p]!) then
      if ← ps.allM (fun p => do
        if as[p]! == as'[p]! then return true
        return ((← mpFor g.S (← instantiateMVars (← inferType as[p]!))).bind (·.2.2)).isSome) then
        let (s, k, _) ← normArgs m g t f f' as as' ps true false
        if ← closeRfl k then return some s else return none
    let n := `LedgerRules.LiteralVoids.TermBytesModel.LibMirrorModel ++ c
    if env.contains n then
      let (s, k, _) ← normArgs m g t f f' as as' ps false false
      for n in [n, n.appendAfter "_2", n.appendAfter "_3"] do
        if env.contains n then
          if let some r ← observing? (k.apply (← mkConstWithFreshMVarLevels n)) then return some (s ++ r)
      discard <| k.apply (← mkConstWithFreshMVarLevels n)
      return none
    if (← getConstInfo c).isCtor || (pi.any (!·.fromClass)) then
      let (s, k, _) ← normArgs m g t f f' as as' ps ((`LedgerRules).isPrefixOf c) false
      if ← closeRfl k then return some s else return none
    if okUnfold c then
      let (s, k, _) ← normArgs m g t f f' as as' ps true true
      let k ← k.withContext do
        let some g ← getG k | failure
        withLocalDeclD `t (tgt g.S) fun t => do
          let (some u, some u') := (← unfoldDefinition? g.e, ← unfoldDefinition? (mkApp g.y t).headBeta) | throwError "cannot unfold {c}"
          reGoal k g t u u'
      return some (s ++ [k])
    return none
  return r
partial def parLoop (m : MVarId) : MetaM (List MVarId) := do
  if ← m.isAssigned then return []
  let s ← saveState
  match ← (try stepR m catch ex => do logInfo m!"par: {ex.toMessageData}"; pure none) with
  | some gs => return (← gs.mapM parLoop).flatten
  | none => s.restore; return [m]
elab "par0" : tactic => liftMetaTactic parLoop
macro "par" : tactic => `(tactic| (par0 <;> try (show Tag _; first | decide | ((repeat' split) <;> decide))))
/-- unfold the head on both sides -/
elab "unf" : tactic => liftMetaTactic1 fun m => m.withContext do
  let some g ← getG m | failure
  withLocalDeclD `t (tgt g.S) fun t => do
    let some u ← unfoldDefinition? (tidy g.e) | throwError "unf: left"
    let some u' ← unfoldDefinition? (tidy (mkApp g.y t)) | throwError "unf: right"
    reGoal m g t u u'
macro "ind " x:ident : tactic => `(tactic| (induction $x:ident <;> intros <;> unf <;> par))
end LedgerRules.LiteralVoids.TermBytesModel
