import NistP.Models.Link.ReplaySound
import NistP.Models.Link.Record
import NistP.Models.Link.Fast
import NistP.Models.Link.Write
/-!
# Checks of steps and points in Lean's kernel

* `for_replay foo` copies a theorem `foo` about a check that calls `Job.accepts` or `Spec.check`, and the definitions and theorems
  between them, with `Job.passes` and `Spec.passes` in their place.  The copy of `x` is `x.replay`, private to the module.
* `link_replay` proves `e = true` for such a copy `e`.  Compiled code finds the commands (`Record.lean`) and the states between pieces of
  them; these are written out, and the kernel evaluates each piece.  The pieces depend on the commands alone.

Nothing here is trusted: the kernel checks the copies and all pieces.
-/
namespace NistP.Link
open NistP.Sched NistP.Arith.Net

theorem Reach.piece' {c c₀ : Cfg} {t a t₁ t' l} (k : List Bool) (r : List Cmd) (e : Fast.NistP.Link.Cfg.only.k c k = c₀)
    (h : Fast.NistP.Link.Run.cmds.k c₀ r t = some t₁) (rest : Reach c t₁ a l t') :
    Reach c t a (Fast.NistP.Link.stepsOf.k r ++ l) t' := by
  rw [Fast.NistP.Link.Cfg.only.k_eq] at e
  rw [Fast.NistP.Link.Run.cmds.k_eq, ← e] at h
  rw [Fast.NistP.Link.stepsOf.k_eq]
  exact .piece k r h rest

theorem Reach.move' {c : Cfg} {t a t₁ a₁ t' l} (w : Move) (h : Fast.NistP.Link.Run.move.k c.m t a w = some (t₁, a₁))
    (rest : Reach c t₁ a₁ l t') : Reach c t a l t' :=
  .move w (Fast.NistP.Link.Run.move.k_eq ▸ h) rest

theorem Job.passes_of {j : Job} {c c' cE : Cfg} {more sc fs res lo hi ranges α β E t₀ l t i S} (hc : c = c')
    (hd : Derived c' more) (he : c'.ext more = cE) (h0 : Fast.NistP.Link.Job.start.k j cE = t₀) (h : Reach cE t₀ .empty l t)
    (hl : l = fs) (hS : Fast.NistP.Link.Job.finish.k j cE res t.s i = some S)
    (safe : Fast.NistP.Link.safeOn.k S cE.n lo hi ranges α β E = true) :
    j.passes c sc fs res lo hi ranges α β E = true := by
  subst hc he h0 hl
  rw [Fast.NistP.Link.Job.start.k_eq] at h
  rw [Fast.NistP.Link.Job.finish.k_eq] at hS
  rw [Fast.NistP.Link.safeOn.k_eq, safeOn, Bool.and_eq_true, List.all_eq_true] at safe
  exact @decide_eq_true _ (Classical.propDecidable _) ⟨more, t, i, S, hd, h, hS, safe⟩

theorem Spec.passes_of {sp : Spec} {c c' cE : Cfg} {more sc first last fs res t₀ l t h at'} (hc : c = c')
    (hd : Derived c' more) (he : { c'.ext more with name := false } = cE)
    (h0 : Fast.NistP.Link.Spec.start.k sp cE = t₀) (r : Reach cE t₀ .empty l t) (hl : l = fs)
    (e : Fast.NistP.Link.Spec.finish.k sp cE res t.s h at' = true) : sp.passes c sc first last fs res = true := by
  subst hc he h0 hl
  rw [Fast.NistP.Link.Spec.start.k_eq] at r
  rw [Fast.NistP.Link.Spec.finish.k_eq] at e
  exact @decide_eq_true _ (Classical.propDecidable _) ⟨more, hd, t, h, at', r, e⟩

theorem derived_nil (c : Cfg) : Derived c [] := nofun

theorem derived_cons {c cN c₀ : Cfg} {id : Nat} {sp : Spec} {more t₀ cmds t at' k} (ha : sp.abs = true)
    (hc : { c with name := false } = cN) (ho : Fast.NistP.Link.Cfg.only.k cN k = c₀)
    (h0 : Fast.NistP.Link.Spec.start.k sp cN = t₀) (h : Fast.NistP.Link.Run.cmds.k c₀ cmds t₀ = some t)
    (hl : Fast.NistP.Link.stepsOf.k cmds ++ [] = aloneAt id sp.nArg sp.nOut)
    (e : Fast.NistP.Link.Spec.finish.k sp cN (outsOf sp.nArg sp.nOut) t.s [] at' = true) (rest : Derived c more) :
    Derived c ((id, sp) :: more) := by
  subst hc h0
  rw [Fast.NistP.Link.Spec.start.k_eq] at h
  rw [Fast.NistP.Link.Spec.finish.k_eq] at e
  refine List.forall_mem_cons.2 ⟨⟨ha, t, [], at', ?_, e⟩, rest⟩
  rw [← hl]
  exact Reach.piece' k cmds ho h (.done _ _)

theorem and_of {a b : Bool} (h : a = true) (k : b = true) : (a && b) = true := by rw [h, k]; rfl
theorem all_cons {α : Type} {p : α → Bool} {a l} (h : p a = true) (k : List.all l p = true) : List.all (a :: l) p = true :=
  and_of h k
theorem forall_bool {p : Bool → Prop} (a : p false) (b : p true) : ∀ x, p x | false => a | true => b
theorem at_value {α : Type} {a b : α} (k : α → Bool) (h : a = b) (e : k b = true) : k a = true := h ▸ e

open Lean Meta Elab Write

register_option link.size : Nat := { defValue := 600, descr := "the cost of one piece of commands" }
register_option link.progress : Bool := { defValue := false, descr := "report each piece" }
register_option link.profile : Bool := { defValue := false, descr := "report what the kernel unfolds most" }
register_option link.show : Nat := { defValue := 0, descr := "report the commands of this piece" }
register_option link.trial : Bool := { defValue := false, descr := "only find the commands, and fail" }

/-! ## Copies -/

def replaced : List (Name × Name) :=
  [(``Job.accepts, ``Job.passes), (``Job.accepts_sound, ``Job.passes_sound), (``Spec.check, ``Spec.passes),
    (``Spec.check_sound, ``Spec.passes_sound)]

/-- The constant is a definition that calls the checker, or a theorem that speaks of one. -/
partial def calls (c : Name) : StateRefT (NameMap Bool) MetaM Bool := do
  if (replaced.lookup c).isSome then return true
  if let some b := (← get).find? c then return b
  unless (`NistP).isPrefixOf (privateToUserName c) do return false
  modify (·.insert c false)
  let i ← getConstInfo c
  let b ← i.type.getUsedConstants.anyM calls <||> match i with
    | .defnInfo d => d.value.getUsedConstants.anyM calls
    | _ => pure false
  modify (·.insert c b)
  return b

/-- The copies that the modules before this one made, by the names that they stand for. -/
initialize madeBefore : IO.Ref (Option (NameMap Name)) ← IO.mkRef none

def copiesBefore : MetaM (NameMap Name) := do
  if let some m ← madeBefore.get then return m
  let m := (← getEnv).constants.map₁.fold (init := {}) fun m n _ =>
    match n with
    | .str _ "replay" => if isPrivateName n then m.insert (privateToUserName n) n else m
    | _ => m
  madeBefore.set (some m)
  return m

/-- The copy of `c`, private to the module, so that two modules that make it can be imported together; a copy that an imported
module has made is taken over. -/
partial def copy (c : Name) : StateRefT (NameMap Bool) MetaM Name := do
  if let some n := replaced.lookup c then return n
  unless ← calls c do return c
  let name := mkPrivateName (← getEnv) (c ++ `replay)
  if (← getEnv).contains name then return name
  if let some k := (← copiesBefore).find? (c ++ `replay) then
    match ← getConstInfo k with
    | .defnInfo d => addDecl <| .defnDecl { d with name, all := [name], value := .const k (d.levelParams.map .param), hints := .abbrev }
    | .thmInfo d => addDecl <| .thmDecl { d with name, all := [name], value := .const k (d.levelParams.map .param) }
    | _ => throwError "cannot take over {k}"
    modifyEnv (addNoncomputable · name)
    return name
  let turn (e : Lean.Expr) : StateRefT (NameMap Bool) MetaM Lean.Expr := do
    let mut m : NameMap Name := {}
    for x in e.getUsedConstants do m := m.insert x (← copy x)
    return e.replace fun | .const x us => (m.find? x).map (.const · us) | _ => none
  match ← getConstInfo c with
  | .defnInfo d =>
    let value ← turn d.value
    addDecl <| .defnDecl { d with name, all := [name], type := ← turn d.type, value, hints := .regular (getMaxHeight (← getEnv) value + 1) }
    modifyEnv (addNoncomputable · name)
  | .thmInfo d => addDecl <| .thmDecl { d with name, all := [name], type := ← turn d.type, value := ← turn d.value }
  | _ => throwError "cannot copy {c}"
  return name

elab "for_replay " fs:ident* : command => Command.liftTermElabM do
  for f in fs do discard <| (copy (← realizeGlobalConstNoOverloadWithInfo f)).run' {}

/-! ## Pieces -/

def report (s : String) : CoreM Unit := do
  if link.progress.get (← getOptions) then (← IO.FS.Handle.mk "/dev/stderr" .append).putStrLn s

def checked (what : String) (type value : Lean.Expr) : M Lean.Expr := do
  let name ← freshName "step"
  let (h, t) := (← IO.getNumHeartbeats, ← IO.monoMsNow)
  let prof := link.profile.get (← getOptions)
  if prof then modifyEnv fun env => Kernel.resetDiag (Kernel.enableDiag env true)
  withOptions (fun o => maxHeartbeats.set (diagnostics.set (maxRecDepth.set o 1000000) prof) 0) <|
    addDecl <| .thmDecl { name, levelParams := [], type, value }
  if prof then report s!"unfolded {((Kernel.getDiagnostics (← getEnv)).unfoldCounter.toArray.qsort (·.2 > ·.2)).extract 0 45}"
  report s!"{what}: {(← IO.monoMsNow) - t} ms, {((← IO.getNumHeartbeats) - h) / 1000}k"
  return mkConst name

/-- `a = b`, by evaluation. -/
def byRfl (what : String) (a b : Lean.Expr) : M Lean.Expr := do
  let ty ← inferType a
  let u ← getLevel ty
  if link.trial.get (← getOptions) then return ← mkSorry (mkApp3 (.const ``Eq [u]) ty a b) true
  checked what (mkApp3 (.const ``Eq [u]) ty a b) (mkApp2 (.const ``Eq.refl [u]) ty b)

/-- The same, but not a second time. -/
def once (what : String) (a b : Lean.Expr) : M Lean.Expr := do
  if let some h := (← (← read).get).checked[a]? then
    if (← getEnv).contains h.constName! then report s!"{what}: again"; return h
  let h ← byRfl what a b
  if h.isConst then (← read).modify fun s => { s with checked := s.checked.insert a h }
  return h

/-- The value of `e`, written out, and the proof that it is. -/
unsafe def valueOf (e : Lean.Expr) : M (Lean.Expr × Lean.Expr) := do
  let v ← write (← inferType e) (← eval Obj e)
  return (v, ← once "value" e v)

unsafe def sameSteps (l fs : Lean.Expr) : M Lean.Expr := do
  let (v, h) ← valueOf (← withTransparency .instances (whnf fs))
  let ty ← inferType fs
  return mkApp6 (mkConst ``Eq.trans [1]) ty l v fs (← byRfl "steps" l v) (mkApp4 (mkConst ``Eq.symm [1]) ty fs v h)

/-- `Derived c more` for the rules that the record found. -/
unsafe def derivations (c : Lean.Expr) (r : Record.Result) : M (Lean.Expr × Lean.Expr) := do
  let cfg ← eval Cfg c
  let cN ← write (mkConst ``Cfg) { cfg with name := false }
  let hc ← byRfl "rules" (mkApp7 (mkConst ``Cfg.mk) (mkApp (mkConst ``Cfg.m) c) (mkApp (mkConst ``Cfg.n) c) (mkApp (mkConst ``Cfg.rules) c)
    (mkApp (mkConst ``Cfg.progs) c) (mkApp (mkConst ``Cfg.fin) c) (mkApp (mkConst ``Cfg.tables) c) (mkConst ``false)) cN
  let pair := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Spec)
  let mut more := mkApp (mkConst ``List.nil [0]) pair
  let mut prf := mkApp (mkConst ``derived_nil) c
  let state := mkConst ``Run
  for mc in r.macros.reverse do
    let sp ← write (mkConst ``Spec) mc.sp
    let id := mkRawNatLit mc.id
    let rules := mc.cmds.filterMap fun | .use k .. => some k | _ => none
    let k ← write (mkApp (mkConst ``List [0]) (mkConst ``Bool)) ((List.range cfg.rules.length).map rules.contains)
    let c₀ ← write (mkConst ``Cfg) ({ cfg with name := false }.only ((List.range cfg.rules.length).map rules.contains))
    let ho ← once "rules" (mkApp2 (mkConst ``Fast.NistP.Link.Cfg.only.k) cN k) c₀
    let t₀ ← write state (Spec.start mc.sp { cfg with name := false })
    let h0 ← once "start" (mkApp2 (mkConst ``Fast.NistP.Link.Spec.start.k) sp cN) t₀
    let cmds ← write (mkApp (mkConst ``List [0]) (mkConst ``Cmd)) mc.cmds
    let t ← write state mc.stop
    let h ← once "step rule" (mkApp3 (mkConst ``Fast.NistP.Link.Run.cmds.k) c₀ cmds t₀) (← mkSome state t)
    let nArg := mkApp (mkConst ``Spec.nArg) sp
    let nOut := mkApp (mkConst ``Spec.nOut) sp
    let steps ← mkAppM ``HAppend.hAppend #[mkApp (mkConst ``Fast.NistP.Link.stepsOf.k) cmds, mkApp (mkConst ``List.nil [0]) (mkConst ``FStep)]
    let hl ← once "steps" steps (mkApp3 (mkConst ``aloneAt) id nArg nOut)
    let at' := toExpr mc.at'
    let e ← once "end" (mkAppN (mkConst ``Fast.NistP.Link.Spec.finish.k) #[sp, cN, mkApp2 (mkConst ``outsOf) nArg nOut,
      mkApp (mkConst ``Run.s) t, mkApp (mkConst ``List.nil [0]) (mkConst ``FPoly.Terms), at']) (mkConst ``true)
    let ha ← once "absolute" (mkApp (mkConst ``Spec.abs) sp) (mkConst ``true)
    prf := mkAppN (mkConst ``derived_cons) #[c, cN, c₀, id, sp, more, t₀, cmds, t, at', k, ha, hc, ho, h0, h, hl, e, prf]
    more := mkApp3 (mkConst ``List.cons [0]) pair (← mkAppM ``Prod.mk #[id, sp]) more
  return (more, prf)

/-- The last state, the steps, and the proof of `Reach` from `t₀`. -/
unsafe def pieces (c t₀ : Lean.Expr) (r : Record.Result) : M (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let (state, step) := (mkConst ``Run, mkConst ``FStep)
  let store := mkApp (mkConst ``Isa.Sym.Trie) (mkConst ``Filed)
  let list (n : Name) := mkApp (mkConst ``List [0]) (mkConst n)
  let cfg ← eval Cfg c
  let m ← write (mkConst ``Nat) cfg.m
  let mut cur := t₀
  let mut aside := mkApp (mkConst ``Isa.Sym.Trie.empty) (mkConst ``Filed)
  let mut done := #[]
  for p in r.pieces do
    let (w, t, a) := (← write (mkConst ``Move) p.move, ← write state p.start, ← write store p.aside)
    let moved ← once "move" (mkApp4 (mkConst ``Fast.NistP.Link.Run.move.k) m cur aside w)
      (← mkSome (← mkAppM ``Prod #[state, store]) (← mkAppM ``Prod.mk #[t, a]))
    let k ← write (list ``Bool) p.rules
    let c₀ ← write (mkConst ``Cfg) (cfg.only p.rules)
    let only ← once "rules" (mkApp2 (mkConst ``Fast.NistP.Link.Cfg.only.k) c k) c₀
    let (l, t') := (← write (list ``Cmd) p.cmds, ← write state p.stop)
    let h ← once "piece" (mkApp3 (mkConst ``Fast.NistP.Link.Run.cmds.k) c₀ l t) (← mkSome state t')
    done := done.push (cur, aside, w, t, a, moved, c₀, k, l, t', only, h)
    (cur, aside) := (t', a)
  let mut steps := mkApp (mkConst ``List.nil [0]) step
  let mut prf := mkApp3 (mkConst ``Reach.done) c cur aside
  for (t₁, a₁, w, t, a, moved, c₀, k, l, t', only, h) in done.reverse do
    prf := mkAppN (mkConst ``Reach.piece') #[c, c₀, t, a, t', cur, steps, k, l, only, h, prf]
    steps ← mkAppM ``HAppend.hAppend #[mkApp (mkConst ``Fast.NistP.Link.stepsOf.k) l, steps]
    prf := mkAppN (mkConst ``Reach.move') #[c, t₁, a₁, t, a, cur, steps, w, moved, prf]
  return (cur, steps, prf)

unsafe def recorded (e : Lean.Expr) : M Record.Result := do
  let t ← IO.monoMsNow
  match ← eval (Except String Record.Result) e with
  | .error s => throwError "link_replay: {s}"
  | .ok r =>
    report s!"record: {(← IO.monoMsNow) - t} ms; {r.log}"
    return r

initialize counted : IO.Ref (Std.HashSet (USize × USize)) ← IO.mkRef {}

unsafe def count (r : Record.Result) : M Unit := do
  let mut marks := ""
  for p in r.pieces do
    let old ← counted.get
    let (a, b) := (ptrAddrUnsafe p.cmds, ptrAddrUnsafe p.start)
    marks := marks ++ if old.contains (a, b) then "=" else if old.contains (0, b) then "s" else if old.contains (a, 0) then "c" else "."
    counted.set (old.insertMany [(a, b), (0, b), (a, 0)])
  report marks

def isCopy : Name → Bool
  | .str _ "replay" => true
  | c => c == ``Job.passes || c == ``Spec.passes

/-- A proof of `e = true`. -/
unsafe def prove (e : Lean.Expr) : M Lean.Expr := do
  let tt := mkConst ``true
  let trial := link.trial.get (← getOptions)
  let goal := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e tt
  let e' := e.consumeMData.headBeta
  if let .letE _ _ v b _ := e' then return ← mkExpectedTypeHint (← prove (b.instantiate1 v)) goal
  if e' != e then return ← mkExpectedTypeHint (← prove e') goal
  if (e.find? fun x => x.constName?.any isCopy).isNone then return ← byRfl "test" e tt
  let size := mkRawNatLit (link.size.get (← getOptions))
  let at' (a : Lean.Expr) (k : Lean.Expr → MetaM Lean.Expr) : M Lean.Expr := do
    let (v, h) ← valueOf a
    let ty ← inferType a
    let f ← withLocalDeclD `x ty fun x => do mkLambdaFVars #[x] (← k x)
    return mkAppN (mkConst ``at_value) #[ty, a, v, f, h, ← prove (f.beta #[v])]
  let plain (a : Lean.Expr) : MetaM Bool := do
    return a.isConst && scope.isPrefixOf a.constName! || a.isLit || (← isConstructorApp a)
  match e.getAppFnArgs with
  | (``and, #[a, b]) => return mkApp4 (mkConst ``and_of) a b (← prove a) (← prove b)
  | (``List.all, #[α, l, p]) =>
    unless ← plain l do return ← at' l fun x => pure (mkApp3 e.getAppFn α x p)
    match (← whnfD l).getAppFnArgs with
    | (``List.cons, #[_, a, r]) =>
      mkExpectedTypeHint (mkAppN (mkConst ``all_cons) #[α, p, a, r, ← prove (mkApp p a), ← prove (mkApp3 e.getAppFn α r p)]) goal
    | _ => mkExpectedTypeHint (← mkEqRefl tt) goal
  | (``Job.passes, #[j, c, sc, fs, res, lo, hi, ranges, α, β, E]) =>
    let (c₁, hc) ← valueOf c
    let r ← recorded (mkAppN (mkConst ``Record.job) #[j, c₁, sc, fs, res, size])
    if let some p := r.pieces[link.show.get (← getOptions)]? then
      if link.show.get (← getOptions) > 0 then report s!"move {(repr p.move).pretty.take 3000}\ncmds {(repr p.cmds).pretty.take 6000}"
    if trial then count r; return ← mkSorry goal true
    let (more, hd) ← derivations c₁ r
    let (c', he) ← valueOf (mkApp2 (mkConst ``Cfg.ext) c₁ more)
    let t₀ ← write (mkConst ``Run) (← eval Run (mkApp2 (mkConst ``Job.start) j c'))
    let (t, l, h) ← pieces c' t₀ r
    let i := mkRawNatLit (r.at'.headD 0)
    let s := mkApp (mkConst ``Run.s) t
    let ty := mkConst ``Schedule
    let some S ← eval (Option Schedule) (mkApp5 (mkConst ``Job.finish) j c' res s i)
      | throwError "link_replay: no schedule"
    let S ← write ty S
    checked "job" goal <| mkAppN (mkConst ``Job.passes_of) #[j, c, c₁, c', more, sc, fs, res, lo, hi, ranges, α, β, E, t₀, l, t, i, S, hc, hd, he,
      ← byRfl "start" (mkApp2 (mkConst ``Fast.NistP.Link.Job.start.k) j c') t₀, h, ← sameSteps l fs,
      ← byRfl "end" (mkApp5 (mkConst ``Fast.NistP.Link.Job.finish.k) j c' res s i) (mkApp2 (mkConst ``Option.some [0]) ty S),
      ← once "schedule" (mkAppN (mkConst ``Fast.NistP.Link.safeOn.k) #[S, mkApp (mkConst ``Cfg.n) c', lo, hi, ranges, α, β, E]) tt]
  | (``Spec.passes, #[sp, c, sc, first, last, fs, res]) =>
    let (c₁, hc) ← valueOf c
    let r ← recorded (mkAppN (mkConst ``Record.spec) #[sp, c₁, sc, first, last, fs, res, size])
    let (more, hd) ← derivations c₁ r
    let e := mkApp2 (mkConst ``Cfg.ext) c₁ more
    let f (n : Name) := mkApp (mkConst (``Cfg ++ n)) e
    let (c', he) ← valueOf (mkAppN (mkConst ``Cfg.mk) #[f `m, f `n, f `rules, f `progs, f `fin, f `tables, mkConst ``false])
    if trial then count r; return ← mkSorry goal true
    let t₀ ← write (mkConst ``Run) (← eval Run (mkApp2 (mkConst ``Spec.start) sp c'))
    let (t, l, h) ← pieces c' t₀ r
    let hs ← write (mkApp (mkConst ``List [0]) (mkConst ``FPoly.Terms)) r.h
    let places := toExpr r.at'
    checked "rule" goal <| mkAppN (mkConst ``Spec.passes_of) #[sp, c, c₁, c', more, sc, first, last, fs, res, t₀, l, t, hs, places, hc, hd, he,
      ← byRfl "start" (mkApp2 (mkConst ``Fast.NistP.Link.Spec.start.k) sp c') t₀, h, ← sameSteps l fs,
      ← byRfl "end" (mkAppN (mkConst ``Fast.NistP.Link.Spec.finish.k) #[sp, c', res, mkApp (mkConst ``Run.s) t, hs, places]) tt]
  | (f, args) =>
    if isCopy f then
      let some b ← withTransparency .all (unfoldDefinition? e) | throwError "link_replay: cannot unfold {f}"
      return ← mkExpectedTypeHint (← prove b) goal
    let info ← getMatcherInfo? f
    let some places := if f == ``cond then some #[1] else info.map fun m => (Array.range m.numDiscrs).map (m.numParams + 1 + ·)
      | let some b ← withTransparency .all (unfoldDefinition? e) | throwError "link_replay: cannot take apart{indentExpr e}"
        mkExpectedTypeHint (← prove b) goal
    for i in places do
      unless ← plain args[i]! do return ← at' args[i]! fun x => pure (mkAppN e.getAppFn (args.set! i x))
    let args ← args.mapIdxM fun i a => if places.contains i then whnfD a else pure a
    let e' := mkAppN e.getAppFn args
    let b ← if f == ``cond then pure (if args[1]!.isConstOf ``true then args[2]! else args[3]!) else
      match ← withTransparency .all (reduceMatcher? e') with
      | .reduced b => pure b
      | _ => throwError "link_replay: cannot take apart{indentExpr e}"
    mkExpectedTypeHint (← prove b) goal

unsafe def proveAll (t : Lean.Expr) : M Lean.Expr := do
  if let .forallE n (.const ``Bool _) b _ := t then
    return mkApp3 (mkConst ``forall_bool) (.lam n (mkConst ``Bool) b .default)
      (← proveAll (b.instantiate1 (mkConst ``false))) (← proveAll (b.instantiate1 (mkConst ``true)))
  let some (_, e, _) := t.eq? | throwError "link_replay: not an equation"
  prove e

elab "link_replay" : tactic => do
  if Elab.async.get (← getOptions) then throwError "set_option Elab.async false is needed"
  Tactic.liftMetaFinishingTactic fun g => do
    g.assign (← M.run (unsafe proveAll (← instantiateMVars (← g.getType)).cleanupAnnotations))

end NistP.Link
