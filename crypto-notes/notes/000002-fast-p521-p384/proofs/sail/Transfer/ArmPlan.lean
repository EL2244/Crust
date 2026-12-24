import Transfer.Signs
import NistP.Small.A64.Only.Text
/-! # Where machine_aarch64.S signs -/
namespace Compose.Arm
open Isa Isa.Core NistP.Small.A64

/-! ## Statements (trusted) -/

def nopAt (p : Program) (i : ℕ) : Bool := p.code[i]? == some { mn := .a .nop }
/-- A routine is a call of a nop; its autiasp is the first nop in front of a return. -/
def sitesOf (p : Program) : List Site := p.code.zipIdx.filterMap fun
  | ({ mn := .a .bl, ops := [.label (.code j)], .. }, i) => if nopAt p j then
      let r := p.code.drop j; some ⟨j, j + (r.zip r.tail).findIdx (fun x => x.1.mn == .a .nop && x.2.mn == .a .ret), i + 1⟩ else none
  | _ => none
def planOf (p : Program) : List ℕ := let at' l := (p.labels.lookup l).getD 0
  [at' "Lm_enter", authAt p] ++ ["neon384", "words384", "sve384", "sve521", "neon521"].map (at' <| "Lm_run_" ++ ·) ++ (sitesOf p).flatMap fun z => [z.pac, z.aut, z.back]
def triples : List ℕ → List Site | a :: b :: c :: r => ⟨a, b, c⟩ :: triples r | _ => []
open Lean Meta Elab Term in
elab "numbers% " t:term : term => do
  let l ← unsafe evalExpr (List Nat) (toTypeExpr (List Nat)) (← instantiateMVars (← elabTerm t none))
  mkListLit (mkConst ``Nat) (l.map mkRawNatLit)
def places : List ℕ := numbers% planOf machine
/-- The frame of the interpreter has 640 bytes. -/
def plan : Plan := ⟨(places.drop 2).take 5, places.getD 0 0, places.getD 1 0, triples (places.drop 7), 640⟩

end Compose.Arm
