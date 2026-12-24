import NistP.Cores.Glue.Sound
import NistP.Cores.Glue.Search
import Isa.Sym.Extract
import NistP.Machine.Compiled
/-!
# The command `glue`

`glue N m stages i o fn` defines `N.cert`, `N.steps : List FStep`, `N.res : List Lin` and the theorem
`N.meets : (∀ id g, stages[id]? = some g → Meets m g.i g.o (g.src.fn F) (R id)) →
  Meets m i o (fn.eval F) (Rel (withPick R) N.steps N.res)`.
With `at l`, the parts named in `l : List (Nat × Occ)` are taken at the given places (see `cutOut`).
-/
namespace NistP.Arith.Glue
open Isa Isa.Sym NistP.Arith.Net NistP.Word Isa.Word Std

open Lean Elab Command Term Meta

instance : ToExpr Atom := ⟨atomExpr, mkConst ``Atom⟩
instance : ToExpr Lin := ⟨fun l => mkApp2 (mkConst ``Lin.mk) (toExpr l.terms) (toExpr l.c), mkConst ``Lin⟩
instance : ToExpr FStep := ⟨fun s => mkApp4 (mkConst ``FStep.mk) (mkRawNatLit s.id) (toExpr s.args) (mkRawNatLit s.base)
  (mkRawNatLit s.n), mkConst ``FStep⟩
instance : ToExpr Occ := ⟨fun s => mkApp3 (mkConst ``Occ.mk) (mkRawNatLit s.id) (atomsExpr s.ins)
  (listExpr (mkConst ``Nat) (s.pos.map mkRawNatLit)), mkConst ``Occ⟩
instance : ToExpr Cmd := ⟨fun
  | .walk n => mkApp (mkConst ``Cmd.walk) (mkRawNatLit n)
  | .call s => mkApp (mkConst ``Cmd.call) (toExpr s)
  | .part s p => mkApp2 (mkConst ``Cmd.part) (toExpr s) (toExpr p)
  | .pick s l => mkApp2 (mkConst ``Cmd.pick) (toExpr s) (toExpr l), mkConst ``Cmd⟩

def addChunks {α : Type} [ToExpr α] (name : Name) (l : List α) : CoreM Unit := do
  let ty := toTypeExpr α
  let lty := mkApp (mkConst ``List [0]) ty
  let a := l.toArray
  let n := (a.size + 15) / 16
  let mut tail := mkApp (mkConst ``List.nil [0]) ty
  for j in [0:n] do
    let i := n - 1 - j
    let nm := name ++ Name.mkSimple s!"part{i}"
    addDef nm lty (listExpr ty ((a.extract (i * 16) ((i + 1) * 16)).toList.map toExpr) tail)
    tail := mkConst nm
  addDef name lty tail

theorem meets_of {m : Nat} {gs i o fn cert res steps} {F : Calls} {R : Nat → List (ZMod m) → List (ZMod m) → Prop}
    (h : (check m gs i o fn cert res && cert.filterMap Cmd.fact == steps) = true)
    (hm : ∀ (id : Nat) (g : Stage), gs[id]? = some g → Meets m g.i g.o (g.src.fn F) (R id)) :
    Meets m i o (fn.eval F) (Rel (withPick R) steps res) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2 ▸ check_sound h.1 hm

def elabGlue (n : Ident) (m gs i o fn given : Term) (tables := false) : CommandElabM Unit := do
  let base := (← getCurrNamespace) ++ n.getId
  let phase := extract.phase.get (← getOptions)
  unless phase == 2 do
    let r ← liftTermElabM do
      let e ← elabTermAndSynthesize (← `(find $m $gs $i $o $fn $given $(quote tables))) none
      unsafe evalExpr (Except String (List Cmd × List Lin)) (← inferType e) e
    let (cert, res) ← ofExcept r
    liftCoreM do
      addChunks (base ++ `cert) cert
      addChunks (base ++ `steps) (cert.filterMap Cmd.fact)
      addChunks (base ++ `res) res
  if phase == 1 then return
  let id (s : Name) := mkIdent (`_root_ ++ base ++ s)
  elabCommand (← `(command| theorem $(id `meets) {F : Calls} {R : Nat → List (ZMod $m) → List (ZMod $m) → Prop}
    (hm : ∀ (id : Nat) (g : Stage), ($gs)[id]? = some g → Meets $m g.i g.o (g.src.fn F) (R id)) :
    Meets $m $i $o (Fn.eval F $fn) (Rel (withPick R) $(id `steps) $(id `res)) :=
      meets_of (cert := $(id `cert)) (by cert_decide) hm))

elab "glue " n:ident m:term:max gs:term:max i:term:max o:term:max fn:term:max : command => do
  elabGlue n m gs i o fn (← `([]))

elab "glue " n:ident m:term:max gs:term:max i:term:max o:term:max fn:term:max " at " given:term:max : command =>
  elabGlue n m gs i o fn given

/-- The same for a function that selects the limbs of elements among constants. -/
elab "glue_tables " n:ident m:term:max gs:term:max i:term:max o:term:max fn:term:max : command => do
  elabGlue n m gs i o fn (← `([])) true

end NistP.Arith.Glue
