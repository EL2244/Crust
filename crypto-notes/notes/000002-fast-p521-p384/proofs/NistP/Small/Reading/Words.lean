import NistP.Small.Witness
import Isa.Include
import NistP.Kernel.All
/-! # Texts of numbers, as words (part of the statements of Reading/Dump*) -/
namespace NistP.Small.Reading
open Isa Isa.Core Isa.X86 Lean Elab

def tokens (text : String) : List (List String) := (text.splitOn "\n").map (·.splitOn " ")

/-- `text_words x "file"` defines x, the words of the lines of the file. -/
elab "text_words " n:ident f:str : command => do
  let l := tokens (← Isa.readSource f.getString)
  Command.liftTermElabM do
    let x := (← getCurrNamespace) ++ n.getId
    let list (x : Name) (ty : Lean.Expr) (l : List Lean.Expr) : MetaM Lean.Expr := do
      let mut r := mkApp (mkConst ``List.nil [0]) ty
      for (c, i) in (chunks 200 l).zipIdx.reverse do
        r ← Isa.Kernel.addPlain (x ++ .mkSimple s!"from{i}") (mkApp (mkConst ``List [0]) ty) (c.foldr (mkApp3 (mkConst ``List.cons [0]) ty) r)
      return r
    let lines ← l.zipIdx.mapM fun (w, i) => if w.length ≤ 200 then pure (toExpr w) else list (x ++ .mkSimple s!"line{i}") (mkConst ``String) (w.map toExpr)
    discard <| Isa.Kernel.addPlain x (toTypeExpr (List (List String))) (← list x (toTypeExpr (List String)) lines)

def dump (l : List (List String)) : Dump := l.foldl Dump.line {}
def image (l : List (List String)) : List W := (l.filter (·.head? == some "image")).flatMap (·.tail.map fun s => .ofNat 64 (hex s))
def residues (l : List (List String)) : List ℕ := (l.filter (·.head? == some "residue")).map (·.tail.foldr (hex · + 2 ^ 64 * ·) 0)
def numbers (l : List (List String)) : List (List ℕ) := l.map (·.map hex)
/-- For each key, the rest of the line that begins with its name, and the line after it -/
def pairs {α : Type} (keys : List (α × String)) (l : List (List String)) : List (α × List ℕ × List ℕ) := keys.map fun k =>
  let i := l.findIdx (·.head? == some k.2)
  (k.1, (l[i]!.drop 1).map hex, l[i + 1]!.map hex)

/-- STATUS: these are the parsers that write the values, after the text is split. -/
theorem parsers (t : String) : Dump.parse t = dump (tokens t) ∧ imageOf t = (image (tokens t), residues (tokens t)) ∧
    (t.splitOn "\n").map (fun l => (l.splitOn " ").map hex) = numbers (tokens t) := by
  refine ⟨?_, rfl, by simp [numbers, tokens]⟩
  unfold dump tokens Dump.parse; rw [List.foldl_map]

deriving instance DecidableEq for Form, Comb, Event, Dump

end NistP.Small.Reading
