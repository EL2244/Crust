import Proof.Routine.Later
import Proof.Keccak.Wanted
import Proof.Keccak.Find
import Proof.Routine.Extract
/-!
# Commands

* keccak_function A p "label" runs an inner function, and keccak_loop A p "symbol" "entry" "head" sig (after L)? the loop with that head,
  from its entry to its end and from the constants that the routine has there.
* keccak_library L A p "symbol" sig want (after L')? finds the summary of the piece A from its calls in the routine, and adds it to a library.
* keccak_routine N p "symbol" sig want (after A)? proves N.holds: the results of the routine are the terms want.
* keccak_masks_find N p "symbol" w a leaves four theorems to `kernel_part`, and keccak_masks_end proves N.holds : Seeds p "symbol" w a.
-/
namespace PQ.Keccak
open Isa Isa.Core Isa.X86 Isa.Sym Lean Elab Command Meta
open Isa.Word (atomExpr wordExpr)

def atomsE (l : List Atom) : Expr := listE (mkConst ``Atom) (l.map atomExpr)

def descE : Desc → Expr
  | .load l => mkApp (mkConst ``Desc.load) (atomsE l)
  | .absorb s l => mkApp2 (mkConst ``Desc.absorb) (natE s) (atomsE l)
  | .round s c => mkApp2 (mkConst ``Desc.round) (natE s) (atomExpr c)
  | .view s => mkApp (mkConst ``Desc.view) (natE s)

def nameE : Name → Expr
  | .atom a => mkApp (mkConst ``Name.atom) (atomExpr a)
  | .lane s k => mkApp2 (mkConst ``Name.lane) (natE s) (natE k)
  | .form s k => mkApp2 (mkConst ``Name.form) (natE s) (natE k)

def vE : V → Expr
  | .c w => mkApp (mkConst ``V.c) (wordExpr w)
  | .nm n r c => mkApp3 (mkConst ``V.nm) (nameE n) (natE r) (wordExpr c)
  | .lin t l c => mkApp3 (mkConst ``V.lin) (natE t)
      (listE (prodT (mkConst ``W) natT) (l.map fun e => pairE (mkConst ``W) natT (wordExpr e.1) (natE e.2))) (wordExpr c)
  | .none => mkConst ``V.none

def hintE (h : Hint) : Expr :=
  mkApp6 (mkConst ``Hint.mk) (natE h.step) (natE h.q) (natE h.r) (natE h.lane) (natE h.by_) (listE natT (h.states.map natE))

def tt : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

def evalC (α : Type) (ty n : Lean.Name) : MetaM α := unsafe evalExpr α (mkConst ty) (mkConst n)

/-- The library after the piece A: its size, functions, table, contracts and proof. -/
structure Lib where
  n : Nat := 0
  F : Expr := mkConst ``noCalls
  T : Expr := listE (prodT natT (mkConst ``Summary)) []
  uses : List Lean.Name := []
  proof : Option Expr := none
  fns : List (Nat × Fn) := []
  table : List (Nat × Summary) := []

def libOf : Option Lean.Name → MetaM Lib
  | none => pure {}
  | some A => do
    let names ← unsafe evalExpr (List Lean.Name) (toTypeExpr (List Lean.Name)) (mkConst (A ++ `pieces))
    let fns ← names.mapM fun B => do pure ((← evalC Use ``Use (B ++ `use)).f, ← evalC Fn ``Fn (B ++ `fn))
    let table ← names.mapM fun B => do pure ((← evalC Use ``Use (B ++ `use)).f, ← evalC Summary ``Summary (B ++ `summary))
    pure ⟨names.length, mkConst (A ++ `calls), mkConst (A ++ `table), names.map (· ++ `use), mkConst (A ++ `library), fns, table⟩

def Lib.term (L : Lib) (p : Lean.Name) : Expr := L.proof.getD (mkApp (mkConst ``Library.nil) (mkConst p))

def start (want : List Out) (frames : List Term) : Search × Std.HashMap Term Nat :=
  (frames ++ want.filterMap fun | .lane t _ => some t | _ => none).foldl (fun x t => (Search.term x t).1) ({}, {})

def short {α} [Repr α] (a : α) : String := ((((repr a).pretty 1000000).replace "PQ.Keccak." "").replace "Isa." "").take 1500 |>.toString

def report (lost : List (Nat × Stmt × List V)) : String := s!"{lost.length} statements lost, first {short (lost.take 3)}"

def addChecked (N : Lean.Name) (T S fn : Expr) (hs : List Hint) : MetaM Expr := do
  let h ← addChained (N ++ `hints) (mkConst ``Hint) (hs.map hintE)
  addRefl (N ++ `checked) (mkConst ``Bool) (mkApp4 (mkConst ``check.k) T S fn h) (mkConst ``Bool.true)
  pure (mkConst (N ++ `checked))

def closing (p : Program) (e : Nat) : Nat :=
  ((p.code.zipIdx.drop e).find? fun (i, _) => ((sem i).any fun μ => μ.next matches .branch ..) &&
    i.ops.any fun | .label (.code j) => j == e | _ => false).map (·.2) |>.getD e

syntax afterLib := " after " ident

def afterOf (a : Option (TSyntax ``afterLib)) : TermElabM (Option Lean.Name) :=
  a.mapM fun (a : TSyntax ``afterLib) => do
    pure (← realizeGlobalConstNoOverload (mkIdentFrom a.raw (a.raw[1].getId ++ `library))).getPrefix

def evalWant (w : Lean.Term) : TermElabM (Expr × List Out) := do
  let ty := listT (mkConst ``Out)
  let e ← instantiateMVars (← Term.elabTermEnsuringType w ty)
  pure (e, ← unsafe evalExpr (List Out) ty e)

/-- The piece gets the number n among those of its routine. -/
def addPiece (N p : Lean.Name) (n : Nat) (rq : Req) : TermElabM Unit := do
  let found ← ofExcept (infer (← evalC Program ``Program p) rq)
  discard <| addSegment N p found.job rq.stop []
  addUse (N ++ `use) n (N ++ `c) (N ++ `fn) found.fn.outs.length

elab "keccak_function " A:ident p:ident l:str a:(&" framed")? : command => liftTermElabM do
  let p ← realizeGlobalConstNoOverload p
  addPiece ((← getCurrNamespace) ++ A.getId) p 0
    { entry := ← entryOf p l.getString, alignAt := if a.isSome then [(A64.spLoc, 16, 0)] else [] }

elab "keccak_loop " A:ident p:ident s:str l:str top:str g:term:max a:(afterLib)? : command => liftTermElabM do
  let p ← realizeGlobalConstNoOverload p
  let pv ← evalC Program ``Program p
  let L ← libOf (← afterOf a)
  let e ← entryOf p l.getString
  let gv ← unsafe Term.evalTerm Sig (mkConst ``Sig) g
  let j := { gv.job pv.data.length (← entryOf p s.getString) with uses := ← L.uses.mapM fun u => evalC Use ``Use u, outs := [] }
  let j := { j with steps := ← ofExcept (countSteps pv j (.at e (L.n + 1))) }
  let some (like, _) := Sym.check pv j | throwError "the way to the loop is refused"
  let lanes := (List.range 32).flatMap fun n => [Place.reg (Loc.v n 0), .reg (Loc.v n 1)]
  let like : Contract := { like with post := like.post.map fun e => if lanes.contains e.1 then (e.1, .any) else e }
  addPiece ((← getCurrNamespace) ++ A.getId) p L.n
    { entry := e, stop := .at (closing pv (← entryOf p top.getString) + 1), like, keepOnly := false }

elab "keccak_library " B:ident A:ident p:ident s:str g:term:max w:term:max a:(afterLib)? : command => liftTermElabM do
  let N := (← getCurrNamespace) ++ B.getId
  let A := (← realizeGlobalConstNoOverload (mkIdentFrom A (A.getId ++ `use))).getPrefix
  let p ← realizeGlobalConstNoOverload p
  let pv ← evalC Program ``Program p
  let L ← libOf (← afterOf a)
  let us ← ((A ++ `use) :: L.uses).mapM fun u => evalC Use ``Use u
  let fn ← evalC Fn ``Fn (A ++ `fn)
  addDef (N ++ `use) (mkConst ``Use) (mkConst (A ++ `use))
  addDef (N ++ `fn) (mkConst ``Fn) (mkConst (A ++ `fn))
  let gv ← unsafe Term.evalTerm Sig (mkConst ``Sig) g
  let j := { gv.job pv.data.length (← entryOf p s.getString) with uses := us }
  let j := { j with steps := ← ofExcept (countSteps pv j .ret) }
  let some (_, top) := Sym.check pv j | throwError "refused at the end: {explain pv j}"
  let (_, want) ← evalWant w
  let r := { (start want []).1 with summaries := L.table }.walk (tables ()) ((L.n, fn) :: L.fns) top (inputs [] gv.size)
  let (some S, some (hs, lost)) := (r.x.summaries.lookup L.n, r.x.proofs.lookup L.n) | throwError "the loop is not called"
  unless check L.table S fn hs do throwError "refused"
  addDef (N ++ `summary) (mkConst ``Summary) (mkApp3 (mkConst ``Summary.mk) (listE (mkConst ``Desc) (S.prog.map descE))
    (listE (mkConst ``V) (S.ins.map vE)) (listE (mkConst ``V) (S.outs.map vE)))
  let (Se, fe) := (mkConst (N ++ `summary), mkConst (A ++ `fn))
  let h ← addChecked N L.T Se fe hs
  addDef (N ++ `pieces) (toTypeExpr (List Lean.Name)) (toExpr (N :: L.uses.map (·.getPrefix)))
  addDef (N ++ `calls) (mkConst ``Calls) (mkApp3 (mkConst ``extend) L.F (natE L.n) fe)
  let ty := prodT natT (mkConst ``Summary)
  addDef (N ++ `table) (listT ty) (mkApp3 (mkConst ``List.cons [0]) ty (pairE natT (mkConst ``Summary) (natE L.n) Se) L.T)
  let usesE (l : List Lean.Name) := listE (mkConst ``Use) (l.map mkConst)
  addDeep <| .thmDecl
    { name := N ++ `library, levelParams := []
      type := mkApp5 (mkConst ``Library) (mkConst p) (natE (L.n + 1)) (mkConst (N ++ `calls)) (mkConst (N ++ `table))
        (usesE ((N ++ `use) :: L.uses))
      value := mkAppN (mkConst ``Library.add) #[mkConst p, natE L.n, L.F, L.T, usesE L.uses, mkConst (A ++ `job),
        mkConst (A ++ `c), fe, Se, mkConst (N ++ `hints), natE fn.outs.length, L.term p, mkConst (A ++ `ok),
        ← mkEqRefl (usesE []), tt, h] }

/-- Proves N.claim for the inputs with the given values. -/
def addClaim (N R p : Lean.Name) (L : Lib) (g we : Expr) (want : List Out) (frames : List Term) (fixed : List (Nat × W)) : MetaM Unit := do
  let fn ← evalC Fn ``Fn (R ++ `fn)
  let gv ← unsafe evalExpr Sig (mkConst ``Sig) g
  let (x, ids) := start want frames
  let r := { x with summaries := L.table }.walk (tables ()) L.fns fn (inputs fixed gv.size)
  let outs := want.map (named ids)
  unless check L.table ⟨r.x.prog, inputs fixed gv.size, outs⟩ fn r.hints do
    let bad := (outs.zip r.outs).zipIdx.filter fun ((u, v), _) => !agrees r.x.P u v
    throwError "refused: {report r.lost}; {bad.length} results differ, first (wanted, found, number) {short (bad.take 3)}"
  let prog ← addChained (N ++ `prog) (mkConst ``Desc) (r.x.prog.map descE)
  let os ← addChained (N ++ `outs) (mkConst ``V) (outs.map vE)
  let fx := listE (prodT natT (mkConst ``W)) (fixed.map fun e => pairE natT (mkConst ``W) (natE e.1) (wordExpr e.2))
  let fe := mkConst (R ++ `fn)
  let h ← addChecked N L.T (mkApp3 (mkConst ``Summary.mk) prog (mkApp2 (mkConst ``inputs) fx (mkApp (mkConst ``Sig.size) g)) os) fe r.hints
  let c := mkAppN (mkConst ``Library.claim) #[mkConst p, natE L.n, L.F, L.T, listE (mkConst ``Use) (L.uses.map mkConst),
    mkConst (R ++ `job), mkConst (R ++ `c), fe, mkConst (N ++ `hints), prog, fx, os, g, we, L.term p, mkConst (R ++ `ok), tt, h, tt]
  let rfl1 (c : Expr) : MetaM Expr := do
    let .forallE _ t _ _ ← inferType c | throwError "claim"
    pure (mkApp c (← mkEqRefl t.appArg!))
  let c ← rfl1 (← rfl1 c)
  addDeep <| .thmDecl { name := N ++ `claim, levelParams := [], type := ← inferType c, value := c }

elab "keccak_routine " N:ident p:ident s:str g:term:max w:term:max a:(afterLib)? : command => do
  let A ← liftTermElabM (afterOf a)
  let L ← liftTermElabM (libOf A)
  let us := L.uses.toArray.map fun n => mkIdent (`_root_ ++ n)
  if us.isEmpty then elabCommand (← `(routine $N $p $s $g)) else elabCommand (← `(routine $N $p $s $g using [$us,*]))
  let R := (← getCurrNamespace) ++ N.getId
  liftTermElabM do
    let (we, want) ← evalWant w
    addClaim R R (← realizeGlobalConstNoOverload p) L (← instantiateMVars (← Term.elabTermEnsuringType g (mkConst ``Sig))) we want [] []
  let id (x : Lean.Name) := mkIdent (`_root_ ++ R ++ x)
  let head ← match A with
    | none => `($(id `routine))
    | some A => `($(id `routine) (Library.valid $(mkIdent (`_root_ ++ A ++ `library))))
  elabCommand (← `(theorem $(id `holds) : Routine $p $s $g (fun _ => True) fun x y => y = List.map (Out.eval (x.getD · 0)) $w :=
    $head fun x _ => $(id `claim) x fun _ h => nomatch h))

def addMasks (R : Lean.Name) (w a rate : Nat) : MetaM Unit := do
  let N := R ++ .mkSimple s!"rate{rate}"
  let fn ← evalC Fn ``Fn (R ++ `fn)
  let ins (m : Nat) := inputs [(25 * w, maskWord rate m)] (seedSig w a).size
  let outs (m : Nat) := (seedWant w a rate m).map plainly
  let lh := listT (mkConst ``Hint)
  let mut prog := []
  let mut hs := mkLambda `m .default natT (mkApp3 (mkConst ``List.replicate [0]) (mkConst ``Hint) (natE fn.body.length) (hintE blank))
  unless [0, 1, 5, 2 ^ w - 1].all fun m => check [] ⟨[], ins m, outs m⟩ fn (List.replicate fn.body.length blank) do
    let T := tables ()
    let mut x := (start [] (seedFrames w a)).1
    let mut all := #[]
    for m in [0:2 ^ w] do
      let r := x.walk T [] fn (ins m)
      x := r.x
      unless check [] ⟨x.prog, ins m, outs m⟩ fn r.hints do
        let bad := ((outs m).zip r.outs).zipIdx.filter fun ((u, v), _) => !agrees r.x.P u v
        throwError "mask {m} refused: {report r.lost}; first (wanted, found, number) {short (bad.take 3)}"
      all := all.push (← addChained (N ++ .mkSimple s!"hints{m}") (mkConst ``Hint) (r.hints.map hintE))
    prog := x.prog
    hs := mkLambda `m .default natT (mkApp4 (mkConst ``List.getD [0]) lh (listE lh all.toList) (.bvar 0) (listE (mkConst ``Hint) []))
  let pe ← addChained (N ++ `prog) (mkConst ``Desc) (prog.map descE)
  let size := mkApp (mkConst ``Sig.size) (mkApp2 (mkConst ``seedSig) (toExpr w) (toExpr a))
  let args := #[pe, mkConst (R ++ `fn), size, toExpr w, toExpr a, toExpr rate, ← addPlain (N ++ `hints) (← mkArrow natT lh) hs]
  let upTo (k : Nat) := mkAppN (mkConst ``Masks) (args.push (toExpr k))
  let mut all := mkConst ``True.intro
  for i in [0:(2 ^ w + 15) / 16] do
    let h ← later (N ++ .mkSimple s!"part{i}") (mkAppN (mkConst ``checkMasks.k) (args.push (toExpr i))) (mkConst ``Bool.true)
    all := mkApp4 (mkConst ``And.intro) (← inferType h) (upTo i) h all
  assuming (N ++ `checked) (upTo ((2 ^ w + 15) / 16)) all

elab "keccak_masks_find " N:ident p:ident s:str w:num a:num : command => do
  elabCommand (← `(routine $N $p $s (seedSig $w $a)))
  for rate in [0, 72, 136, 168] do liftTermElabM (addMasks ((← getCurrNamespace) ++ N.getId) w.getNat a.getNat rate)

elab "keccak_masks_end " N:ident p:ident s:str w:num a:num : command => do
  let R := (← getCurrNamespace) ++ N.getId
  let id (x : Lean.Name) := mkIdent (`_root_ ++ R ++ x)
  for x in [`rate0, `rate72, `rate136, `rate168] do elabCommand (← `(kernel_join $(mkIdent (N.getId ++ x ++ `checked))))
  let one (x : Lean.Name) := `(masks_sound $(id `ok) (by kernel_rfl) $(id x) (by kernel_rfl) (by kernel_rfl) (by decide +kernel) x)
  elabCommand (← `(theorem $(id `holds) : Seeds $p $s $w $a :=
    $(id `routine) (F := noCalls) fun x _ => ⟨pre_below (id := 0) (fun _ _ => trivial) (by kernel_rfl) x, by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨$(← one `rate0.checked), $(← one `rate72.checked), $(← one `rate136.checked), $(← one `rate168.checked)⟩⟩))

end PQ.Keccak
