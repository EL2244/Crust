import Isa.Kernel.Executor
/-! # The tables of a long program, in parts that build side by side

`program_tables` in steps with the same constants: `program_trie p`, then `program_listed p`, `program_data p` and `program_part p i` for i below 8 in modules of their own, then `program_sems p`. -/
namespace NistP.Kernel
open Lean Meta Isa Isa.Kernel Isa.Core Isa.X86
open Isa.Sym (Trie SMem SV meaning)

theorem meanings_node {v : Option Instr} {l r : Trie Instr} {m : Option (Mn × Micro)} {a b : Trie (Mn × Micro)}
    (h : m = v.bind meaning) (ha : a = l.meanings) (hb : b = r.meanings) : Trie.node m a b = (Trie.node v l r).meanings := by
  subst h ha hb; rfl

def instrs : Expr := mkConst ``Instr
def micros : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Mn) (mkConst ``Micro)
def trieOf (α : Expr) : Expr := Lean.mkApp (mkConst ``Trie) α
def optionOf (α : Expr) : Expr := Lean.mkApp (mkConst ``Option [0]) α
def nodeOf (α v l r : Expr) : Expr := mkApp4 (mkConst ``Trie.node) α v l r
def means (t : Expr) : Expr := Lean.mkApp (mkConst ``Trie.meanings) t
def sub (p : Name) (kind : String) (key : Nat) : Name := p ++ Name.mkSimple s!"{kind}{key}"

/-- The nodes of the first levels; those of level `depth` are the constants `name key`. -/
unsafe def top (α : Expr) (leaf : Nat → Trie Obj → M Expr) : Nat → Nat → Trie Obj → M Expr
  | 0, key, t => leaf key t
  | _, _, .nil => return Lean.mkApp (mkConst ``Trie.nil) α
  | d + 1, key, .node v l r => return nodeOf α (← quoteValue (optionOf α) (unsafeCast v)).1 (← top α leaf d (2 * key) l) (← top α leaf d (2 * key + 1) r)

unsafe def programTrie (p : Name) : M Unit := do
  let v : Isa.Core.Program := unsafeCast (← constValue p)
  let write (depth : Nat) (more : Nat → Trie Obj → M Expr) (key : Nat) (t : Trie Obj) : M Expr := do addPlain (sub p "table" key) (trieOf instrs) (← top instrs more depth key t)
  let last (key : Nat) (t : Trie Obj) : M Expr := do addPlain (sub p "table" key) (trieOf instrs) (← quoteValue (trieOf instrs) (unsafeCast t)).1
  discard <| addPlain (p ++ `trie) (trieOf instrs) (← top instrs (write 4 last) 3 1 (unsafeCast (Trie.ofList v.code)))

unsafe def programListed (p : Name) : M Unit := do
  let t := mkConst (p ++ `trie)
  let h ← addThm (← mkEq t (mkApp2 (mkConst ``Trie.ofList) instrs (Lean.mkApp (mkConst ``Isa.Core.Program.code) (mkConst p)))) (← mkEqRefl t)
  addDecl <| .thmDecl { name := p ++ `trie_eq, levelParams := [], type := ← inferType h, value := h }

unsafe def programData (p : Name) : M Unit := do
  let v : Isa.Core.Program := unsafeCast (← constValue p)
  let m := SMem.init v.data
  let cellsTy := trieOf (mkApp2 (mkConst ``Prod [0, 0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``SV) (Lean.mkApp (mkConst ``List [0]) (mkConst ``Nat))) (mkConst ``Bool))
  for b in [0:v.data.length] do
    discard <| addPlain (p ++ `mem ++ Name.mkSimple s!"block{b}") cellsTy (← quoteValue cellsTy (unsafeCast ((m.cells.get b).getD .nil))).1
  let e ← addPlain (p ++ `mem) (mkConst ``SMem) (Isa.Sym.memE p v.data.length m)
  let h ← addThm (← mkEq e (Lean.mkApp (mkConst ``SMem.init) (Lean.mkApp (mkConst ``Isa.Core.Program.data) (mkConst p)))) (← mkEqRefl e)
  addDecl <| .thmDecl { name := p ++ `mem_eq, levelParams := [], type := ← inferType h, value := h }

/-- The meanings of the term `t` of the first levels and the proof; `leaf` gives them for its constants. -/
unsafe def joined (leaf : Expr → M (Expr × Expr)) (t : Expr) : M (Expr × Expr) := do
  match t.getAppFnArgs with
  | (``Trie.node, #[_, v, l, r]) =>
    let o : Option Instr := unsafeCast (← unquote v)
    let m := (← quoteValue (optionOf micros) (unsafeCast (o.bind meaning))).1
    let ((a, ha), (b, hb)) := (← joined leaf l, ← joined leaf r)
    return (nodeOf micros m a b, mkApp9 (mkConst ``meanings_node) v l r m a b (← mkEqRefl m) ha hb)
  | (``Trie.nil, _) => let e := Lean.mkApp (mkConst ``Trie.nil) micros; return (e, ← mkEqRefl e)
  | _ => leaf t

def valueOf (c : Name) : MetaM Expr := return (← getConstInfoDefn c).value

unsafe def named (name eq : Name) (t : Name) (x : Expr × Expr) : M Unit := do
  let c ← addPlain name (trieOf micros) x.1
  let h ← addThm (← mkEq c (means (mkConst t))) x.2
  addDecl <| .thmDecl { name := eq, levelParams := [], type := ← inferType h, value := h }

unsafe def programPart (p : Name) (i : Nat) : M Unit := do
  let t := sub p "table" (8 + i)
  named (t ++ `sems) (t ++ `sems_eq) t <| ← joined (fun c => do
    let x : Trie Instr := unsafeCast (← constValue c.constName!)
    let e ← addPlain (c.constName! ++ `sems) (trieOf micros) (← quoteValue (trieOf micros) (unsafeCast x.meanings)).1
    return (e, ← addThm (← mkEq e (means c)) (← mkEqRefl e))) (← valueOf t)

unsafe def programSems (p : Name) : M Unit := do
  named (p ++ `sems) (p ++ `sems_eq) (p ++ `trie) <| ← joined (fun c => return (mkConst (c.constName! ++ `sems), mkConst (c.constName! ++ `sems_eq))) (← valueOf (p ++ `trie))

def const (p : Ident) : Elab.Term.TermElabM Name := Elab.realizeGlobalConstNoOverloadWithInfo p
elab "program_trie " p:ident : command => Elab.Command.liftTermElabM do M.run (unsafe programTrie (← const p))
elab "program_listed " p:ident : command => Elab.Command.liftTermElabM do M.run (unsafe programListed (← const p))
elab "program_data " p:ident : command => Elab.Command.liftTermElabM do M.run (unsafe programData (← const p))
elab "program_part " p:ident i:num : command => Elab.Command.liftTermElabM do M.run (unsafe programPart (← const p) i.getNat)
elab "program_sems " p:ident : command => Elab.Command.liftTermElabM do M.run (unsafe programSems (← const p))

end NistP.Kernel
