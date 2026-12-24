import NistP.Arith.CertElab
import Isa.Sym.KernelCheck
import Isa.Word.Text
/-!
# Checking a certificate in the kernel, piece by piece

`cert_kernel name "file" m inp out calls f` defines `name : Cert` and proves
`name.words : check ⟨m, inp, out, name.prog⟩ calls f name.cmds name.final = true` by evaluation in the
kernel.  The commands are cut into pieces; after each piece what is no longer used is forgotten, and the
state reached is written down as a term.
-/
namespace NistP.Arith
open Lean Elab Command Isa

theorem run_append {cx : Ctx} : ∀ {a b : List Cmd} {s t : St} {r : Option St},
    run cx a s = some t → run cx b t = r → run cx (a ++ b) s = r
  | [], _, _, _, _, h, k => by cases h; exact k
  | c :: a, b, s, t, r, h, k => by
    simp only [run, List.cons_append] at h ⊢
    cases e : step cx s c with
    | none => rw [e] at h; cases h
    | some u => rw [e] at h; exact run_append h k

def shapeOk (f : Fn) : Bool := wfBody f.nIn f.body && endNode f.nIn f.body ≤ vbase && f.outs.all (·.lt vbase)

def ends (cx : Ctx) (f : Fn) (r : Option St) (h : Final) : Bool :=
  match r with
  | some s => finish cx f s h
  | none => false

theorem check_of_run {spec : Spec} {calls : List (Nat × Spec)} {f : Fn} {cert : List Cmd} {h : Final} {r : Option St}
    (h1 : shapeOk f = true) (h2 : run ⟨spec, f.nIn, calls⟩ cert (initSt spec f) = r)
    (h3 : ends ⟨spec, f.nIn, calls⟩ f r h = true) : check spec calls f cert h = true := by
  subst h2
  exact (Bool.and_eq_true _ _).mpr ⟨h1, h3⟩

kernelize run
kernelize ends
kernelize shapeOk

theorem run_of_k {cx : Ctx} {a : List Cmd} {s : St} {r : Option St} (h : run.k cx a s = r) : run cx a s = r :=
  run.k_eq ▸ h
theorem shapeOk_of_k {f : Fn} (h : shapeOk.k f = true) : shapeOk f = true := shapeOk.k_eq ▸ h
theorem ends_of_k {cx : Ctx} {f : Fn} {a : List Cmd} {s : St} {h : Final} (e : ends.k cx f (run.k cx a s) h = true) :
    ends cx f (run cx a s) h = true := run.k_eq ▸ ends.k_eq ▸ e

theorem Cert.check_of_words {c : Cert} {m : Nat} {i o : Side} {calls : List (Nat × Spec)} {f : Fn} {t : Chain}
    (h1 : Arith.check ⟨m, i, o, c.prog⟩ calls f c.cmds c.final = true)
    (h2 : (i.elems.length == c.prog.nIn && slpEquiv m c.prog t c.equiv) = true) : c.check m i o calls f t = true := by
  simp only [Cert.check, h1, Bool.true_and]; exact h2

/-! ## What is used later (not trusted) -/

def Trie.toList {α : Type} : Trie α → List (Nat × α) → List (Nat × α)
  | .gap .., acc => acc
  | .val k v, acc => (k, v) :: acc
  | .node _ l r, acc => l.toList (r.toList acc)

partial def monoVars (m : Nat) (acc : Std.HashSet Nat) : Std.HashSet Nat :=
  if m = 0 then acc else monoVars (m / monoBase) (acc.insert (m % monoBase))

def Poly.vars : Poly → Std.HashSet Nat → Std.HashSet Nat
  | .nil, acc => acc
  | .cons _ m r, acc => r.vars (monoVars m acc)

partial def jsonNums (j : Json) (acc : Array Nat) : Array Nat :=
  match j with
  | .num n => if n.mantissa ≥ 0 then acc.push n.mantissa.toNat else acc
  | .arr a => a.foldl (fun acc x => jsonNums x acc) acc
  | .obj o => o.foldl (fun acc _ x => jsonNums x acc) acc
  | _ => acc

def exprVars : NistP.Expr → List Nat → List Nat
  | .var i, acc => i :: acc
  | .const _, acc => acc
  | .add a b, acc | .sub a b, acc | .mul a b, acc => exprVars a (exprVars b acc)
  | .neg a, acc | .smul _ a, acc | .sq a, acc => exprVars a acc

def cofIds (z : Cof) : List Nat := z.map (·.2)
def cofVars (z : Cof) : List Nat := (z.foldl (fun acc (e : Poly × Nat) => e.1.vars acc) {}).toList

/-- Facts, nodes, atoms, multiples and variables that a command names. -/
def Cmd.uses : Cmd → List Nat × List Nat × List Nat × List Nat × List Nat
  | .input _ | .inSum _ | .inRel _ | .inMult _ | .skip _ | .bool | .nonzero | .assert | .line | .skipLine | .feIn _
  | .appWord _ | .appSum _ | .appRel _ | .appMult _ | .appElem _ | .prune .. => ([], [], [], [], [])
  | .havoc n _ => ([], [n], [], [], [])
  | .lin _ l _ => (l.map (·.2), [], [], [], [])
  | .mul i j => ([i, j], [], [], [], [])
  | .split i _ | .div i _ | .atomise i | .boolSq i | .cong i _ _ | .raw i | .sext i | .andLe i | .disj _ i
  | .inDvd _ i | .appDvd _ i => ([i], [], [], [], [])
  | .reexp i z => (i :: cofIds z, [], cofVars z, [], [])
  | .refine i _ l => (i :: l.map (·.2), [], [], [], [])
  | .refineCases i a h => (i :: h.flatMap (·.flatMap (·.2.map (·.2))), [], a, [], [])
  | .tighten a i => ([i], [], [a], [], [])
  | .renode n j z => (j :: cofIds z, [n], cofVars z, [], [])
  | .alias i c => ([i, c], [], [], [], [])
  | .prodHi a b l h => ([a, b, l, h], [], [], [], [])
  | .prodLo a b l | .sar a b l => ([a, b, l], [], [], [], [])
  | .carry a b c l h => ([a, b, c, l, h], [], [], [], [])
  | .cat ps _ => (ps.flatMap fun p => [p.l, p.m], [], [], [], [])
  | .cases a r => ([], [], a ++ (r.vars {}).toList, [], [])
  | .multComb z mz => (cofIds z, [], cofVars z ++ cofVars mz, cofIds mz, [])
  | .cut j g l z mz => (l.map (·.2) ++ cofIds z, [], (g.vars {}).toList ++ cofVars z ++ cofVars mz, cofIds mz, [j])
  | c => let l := (jsonNums (toJson c) #[]).toList
      let l := l ++ l.map (· - 1)
      (l, l, l ++ (l.foldl (fun acc m => monoVars m acc) {}).toList, l, l)

def needsCall : Cmd → Bool
  | .appWord _ | .appSum _ | .appRel _ | .appMult _ | .appElem _ | .appDvd .. => true
  | _ => false

def needsInputs : Cmd → Bool
  | .inSum _ | .inRel _ | .inMult _ | .inDvd .. | .feIn _ => true
  | _ => false

def Poly.size : Poly → Nat
  | .nil => 0
  | .cons _ _ r => r.size + 1

/-- The middle one first, and so on. -/
partial def middleFirst (a : Array Nat) : List Nat :=
  if a.size ≤ 2 then a.toList else
    let l := middleFirst (a.extract 0 (a.size / 2))
    let r := middleFirst (a.extract (a.size / 2) a.size)
    l.head! :: r.head! :: (l.tail ++ r.tail)

def isField : Cmd → Bool
  | .line | .skipLine | .cut .. => true
  | _ => false

/-- Runs the commands on the program as early as possible, and drops refinements that change nothing. -/
def tidy (cx : Ctx) (f : Fn) (cmds : Array Cmd) : Except String (Array Cmd) := do
  let lastIn := (List.range cmds.size).foldl (fun acc i => match cmds[i]! with | .feIn _ => i | _ => acc) 0
  let field := (cmds.zipIdx.filter fun (c, i) => isField c && i > lastIn).map (·.1)
  let mut k := 0
  let mut s := initSt cx.spec f
  let mut res := #[]
  for h : i in [0:cmds.size] do
    let c := cmds[i]
    let due := isField c && i > lastIn
    unless due do
      let some t := step cx s c | throw s!"command {i} is refused"
      let idle : Bool := match c with
        | .refine j .. | .refineCases j .. | .cong j .. => (s.facts.get j).map (·.r) == (t.facts.get j).map (·.r)
        | _ => false
      unless idle do res := res.push c
      s := t
    while i ≥ lastIn ∧ k < field.size do
      let (a, _, _, d, _) := field[k]!.uses
      unless due || a.isEmpty || res.size % 8 == 0 do break
      unless a.all (· < s.nF) && d.all (· < s.nM) do break
      let some t := step cx s field[k]! | break
      s := t
      res := res.push field[k]!
      k := k + 1
  unless k = field.size do throw "a command on the program is refused"
  pure res

/-- The pieces, each with the state after it. -/
def pieces (cx : Ctx) (f : Fn) (cmds : Array Cmd) (fin : Final) (size : Nat) : Except String (Array (Array Cmd × St)) := do
  let cmds ← tidy cx f cmds
  let n := cmds.size
  -- the last command that names each number
  let mut last : Array (Std.HashMap Nat Nat) := .replicate 5 {}
  let mut lastIn := 0
  for h : i in [0:n] do
    let (a, b, c, d, e) := cmds[i].uses
    for (k, l) in [(0, a), (1, b.map (· % vbase)), (2, c), (3, d), (4, e)] do
      last := last.modify k fun m => l.foldl (fun m x => m.insert x i) m
    if needsInputs cmds[i] then lastIn := i
  let fl := (jsonNums (toJson fin) #[]).toList
  let fl := fl ++ fl.map (· - 1)
  for (k, l) in [(0, fl), (2, (fl.foldl (fun acc m => monoVars m acc) {}).toList), (3, fl), (4, cx.spec.prog.outs),
      (1, f.outs.filterMap fun | .n i => some i | _ => none)] do
    last := last.modify k fun m => l.foldl (fun m x => m.insert x n) m
  let mut callOpen := Array.replicate (n + 1) false   -- results of the last call are still to be read
  for j in [0:n] do
    let i := n - 1 - j
    callOpen := callOpen.set! i (needsCall cmds[i]! || match cmds[i]! with | .app .. => false | _ => callOpen[i + 1]!)
  let mut res := #[]
  let mut cur := #[]
  let mut s := initSt cx.spec f
  let mut cost := 0
  for h : i in [0:n] do
    let nF := s.nF
    let some t := step cx s cmds[i] | throw s!"command {i} is refused"
    s := t
    cur := cur.push cmds[i]
    cost := cost + 20 + (match cmds[i] with
      | .line => 8 * ((s.fe.get (s.nV - 1)).map (·.size)).getD 0
      | .cut _ _ _ z _ => 8 * (z.map fun e => ((s.facts.get e.2).map (·.p.size)).getD 0).sum
      | _ => 0) + ((List.range (s.nF - nF)).map fun j => ((s.facts.get (nF + j)).map (·.p.size)).getD 0).sum
    if cost ≥ 20 * size ∧ i + 1 < n ∧ !callOpen[i + 1]! then
      let later := fun (k x : Nat) => (last[k]!.getD x 0) > i
      let used : Std.HashSet Nat := s.body.foldl (fun acc st => st.atoms.foldl
        (fun acc a => match a with | .n j => acc.insert j | _ => acc) acc) {}
      let liveNode := fun (x : Nat) => used.contains (x % vbase) || later 1 (x % vbase) || (lastIn > i && x % vbase < f.nIn)
      let reps := (s.rep.toList []).filter (liveNode ·.1)
      let wides := (s.wide.toList []).filter (liveNode ·.1)
      let bound : Std.HashSet Nat := .ofList (reps.map (·.2) ++ wides.map (·.2.2))
      let facts := (s.facts.toList []).filter fun e => later 0 e.1 || bound.contains e.1
      let mults := (s.mults.toList []).filter (later 3 ·.1)
      let lineVars : Std.HashSet Nat := .ofList (s.lines.foldr exprVars [])
      let fes := (s.fe.toList []).filter fun e => later 4 e.1 || lineVars.contains e.1
      let vars := (facts.map (·.2.p) ++ mults.map (·.2) ++ fes.map (·.2)).foldl (fun acc p => p.vars acc) {}
      let atoms := (s.atoms.toList []).filter fun e => vars.contains e.1 || later 2 e.1
      let ord := fun (l : List Nat) => middleFirst (l.toArray.qsort (· < ·))
      let c := Cmd.prune (ord (facts.map (·.1))) (ord ((reps.map (·.1) ++ wides.map (·.1)).eraseDups)) (ord (atoms.map (·.1)))
        (ord (mults.map (·.1))) (ord (fes.map (·.1)))
      let some t := step cx s c | throw "prune"
      s := t
      res := res.push (cur.push c, s)
      cur := #[]
      cost := 0
  unless finish cx f s fin do throw "the final check fails"
  pure (res.push (cur, s))

local instance (priority := high) : ToExpr Nat := rawNat
local instance (priority := high) : ToExpr Int := rawInt
deriving instance ToExpr for Rng
deriving instance ToExpr for Fact
deriving instance ToExpr for Trie

def addThm (name : Name) (type value : Lean.Expr) : CoreM Unit :=
  addDecl <| .thmDecl { name, levelParams := [], type, value }

unsafe def evalAs (α : Type) (ty e : Lean.Expr) : TermElabM α := Meta.evalExpr α ty e

elab "cert_kernel " name:ident file:str m:term:max i:term:max o:term:max calls:term:max f:term:max
    size:(num)? : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let c := Cert.ofText (← IO.FS.readFile (dir / file.getString))
  let base := (← getCurrNamespace) ++ name.getId
  liftTermElabM <| withOptions (maxRecDepth.set · 100000) do
    let el := fun (t : Term) (ty : Lean.Expr) => do instantiateMVars (← Term.elabTermEnsuringType t ty <* Term.synthesizeSyntheticMVarsNoPostponing)
    let ls ← addPieces (base ++ `lines) c.prog.lines.toArray true
    addPlain (base ++ `prog) (mkConst ``Slp) (mkApp3 (mkConst ``Slp.mk) (toExpr c.prog.nIn) ls (toExpr c.prog.outs)) true
    let specE := mkApp4 (mkConst ``Spec.mk) (← el m (mkConst ``Nat)) (← el i (mkConst ``Side)) (← el o (mkConst ``Side))
      (mkConst (base ++ `prog))
    let callsTy ← Term.elabType (← `(List (Nat × Spec)))
    let callsE ← el calls callsTy
    let fE ← el f (mkConst ``Fn)
    let spec ← unsafe evalAs Spec (mkConst ``Spec) specE
    let cs ← unsafe evalAs (List (Nat × Spec)) callsTy callsE
    let fn ← unsafe evalAs Fn (mkConst ``Fn) fE
    let ps ← IO.ofExcept (pieces ⟨spec, fn.nIn, cs⟩ fn c.cmds.toArray c.final ((size.map (·.getNat)).getD 1000))
    let cxE := mkApp3 (mkConst ``Ctx.mk) specE (mkApp (mkConst ``Fn.nIn) fE) callsE
    let cmdTy := mkConst ``Cmd
    let lTy := mkApp (mkConst ``List [0]) cmdTy
    let stTy := mkConst ``St
    let oTy := mkApp (mkConst ``Option [0]) stTy
    let some' := mkApp2 (mkConst ``Option.some [0]) stTy
    let eqn := fun ty a b => mkApp3 (mkConst ``Eq [1]) ty a b
    let refl := fun ty a => mkApp2 (mkConst ``Eq.refl [1]) ty a
    let drop := fun ty k l => mkApp3 (mkConst ``List.drop [0]) ty (mkRawNatLit k) l
    let init := mkApp2 (mkConst ``initSt) specE fE
    let run' := mkApp3 (mkConst ``run) cxE
    let fin := toExpr c.final
    -- the statements that are left at each cut, as terms that continue one another
    let stmtTy := mkConst ``Stmt
    let mut rests := Array.replicate ps.size (mkApp (mkConst ``List.nil [0]) stmtTy)
    for j in [1:ps.size] do
      let k := ps.size - 1 - j
      let left := if j = 1 then 0 else ps[k + 1]!.2.body.length
      let l := ps[k]!.2.body.take (ps[k]!.2.body.length - left)
      let nm := base ++ Name.mkSimple s!"rest{k}"
      addPlain nm (mkApp (mkConst ``List [0]) stmtTy) (Isa.Word.listExpr stmtTy (l.map Isa.Word.stmtExpr) rests[k + 1]!)
      rests := rests.set! k (mkConst nm)
    let mut prev := init
    let mut steps := #[]
    for k in [0:ps.size - 1] do
      let (cmds, s) := ps[k]!
      let cn := base ++ Name.mkSimple s!"cmds{k}"
      addPlain cn lTy (toExpr cmds.toList)
      let sn := base ++ Name.mkSimple s!"state{k}"
      addPlain sn stTy <| mkAppN (mkConst ``St.mk) #[toExpr s.nA, toExpr s.atoms, toExpr s.nF, toExpr s.facts, toExpr s.rep,
        toExpr s.nM, toExpr s.mults, toExpr s.cur,
        rests[k]!,
        mkApp (mkConst ``Option.none [0]) (mkConst ``Call), toExpr s.nV,
        drop (mkConst ``NistP.Expr) (c.prog.lines.length - s.lines.length) ls, toExpr s.fe, toExpr s.wide, toExpr s.guess]
      let tn := base ++ Name.mkSimple s!"run{k}"
      addThm tn (eqn oTy (run' (mkConst cn) prev) (some' (mkConst sn))) 
        (mkApp5 (mkConst ``run_of_k) cxE (mkConst cn) prev (some' (mkConst sn)) (refl oTy (some' (mkConst sn))))
      steps := steps.push (mkConst cn, prev, mkConst sn, mkConst tn)
      prev := mkConst sn
    -- the last piece is checked together with the end
    let lastC := base ++ `cmdsLast
    addPlain lastC lTy (toExpr ps.back!.1.toList)
    let bool := mkConst ``Bool
    let tru := mkConst ``true
    let r := run' (mkConst lastC) prev
    addThm (base ++ `ends) (eqn bool (mkApp4 (mkConst `NistP.Arith.ends) cxE fE r fin) tru)
      (mkApp6 (mkConst ``ends_of_k) cxE fE (mkConst lastC) prev fin (refl bool tru))
    addThm (base ++ `shape) (eqn bool (mkApp (mkConst ``shapeOk) fE) tru) (mkApp2 (mkConst ``shapeOk_of_k) fE (refl bool tru))
    let mut all := mkConst lastC
    let mut prf := refl oTy r
    for (cn, s, t, h) in steps.reverse do
      prf := mkAppN (mkConst ``run_append) #[cxE, cn, all, s, t, r, h, prf]
      all := mkApp3 (mkConst ``List.append [0]) cmdTy cn all
    let hs ← addPieces (base ++ `hints) c.equiv.lines.toArray
    addPlain base (mkConst ``Cert) (mkApp4 (mkConst ``Cert.mk) (mkConst (base ++ `prog)) all fin
      (mkApp3 (mkConst ``EquivHints.mk) (toExpr c.equiv.keep) hs (toExpr c.equiv.outs)))
    let proj := fun n => mkApp (mkConst n) (mkConst base)
    addThm (base ++ `words) (eqn bool (mkApp5 (mkConst ``check) specE callsE fE (proj ``Cert.cmds) (proj ``Cert.final)) tru)
      (mkAppN (mkConst `NistP.Arith.check_of_run) #[specE, callsE, fE, all, fin, r, mkConst (base ++ `shape), prf,
        mkConst (base ++ `ends)])

end NistP.Arith
