import NistP.Kernel.Tables
/-! # The tables of a program with more code behind it, from those of the program -/
namespace NistP.Kernel
open Lean Meta Isa Isa.Kernel Isa.Core Isa.X86
open Isa.Sym (Trie SMem meaning)

def meaningsFrom (t : Trie (Mn × Micro)) : Nat → List Instr → Trie (Mn × Micro)
  | _, [] => t
  | k, x :: r => meaningsFrom (Trie.setR (meaning x) t (Nat.succ k)) (k + 1) r

theorem meanings_path (o : Option Instr) : ∀ f k, (Trie.pathC o f k).meanings = Trie.pathC (o.bind meaning) f k
  | 0, _ => rfl
  | f + 1, k => by
    simp only [Trie.pathC]
    cases Nat.beq k 1 <;> cases Nat.beq (Nat.land k 1) 0 <;> simp [Trie.meanings, meanings_path o f]

theorem meanings_set (o : Option Instr) : ∀ (t : Trie Instr) k, (Trie.setC o t k).meanings = Trie.setC (o.bind meaning) t.meanings k
  | .nil, k => meanings_path o k k
  | .node v l r, k => by
    simp only [Trie.setC, Trie.meanings]
    cases Nat.beq k 1 <;> cases Nat.beq (Nat.land k 1) 0 <;> simp [Trie.meanings, meanings_set o l, meanings_set o r]

theorem meanings_list : ∀ (b : List Instr) (t : Trie Instr) k, (t.setList k b).meanings = meaningsFrom t.meanings k b
  | [], _, _ => rfl
  | x :: r, t, k => by rw [Trie.setList, meanings_list r, meaningsFrom, Trie.set, Trie.setR_eq, meanings_set]; rfl

theorem list_append {α : Type} (b : List α) : ∀ (a : List α) (t : Trie α) k, t.setList k (a ++ b) = (t.setList k a).setList (k + a.length) b
  | [], _, _ => rfl
  | x :: a, t, k => by rw [List.cons_append, Trie.setList, list_append b a, Trie.setList, List.length_cons, Nat.add_right_comm, Nat.add_assoc]

theorem more_trie {t t' : Trie Instr} {a b n} (ht : t = .ofList a) (hn : a.length = n) (h : t' = t.setList n b) : t' = .ofList (List.append a b) := by
  subst ht hn h; exact ((list_append b a .nil 0).trans (by rw [Nat.zero_add]; rfl)).symm

theorem more_sems {t t' : Trie Instr} {ms ms' b n} (hm : ms = t.meanings) (h : t' = t.setList n b) (hs : ms' = meaningsFrom ms n b) : ms' = t'.meanings := by
  subst hm h hs; exact (meanings_list ..).symm

def state (name : Name) (type proof : Expr) : M Unit := do
  let h ← addThm type proof
  addDecl <| .thmDecl { name, levelParams := [], type, value := h }

unsafe def programSize (p : Name) : M Unit := do
  let v : Isa.Core.Program := unsafeCast (← constValue p)
  let ty ← mkEq (mkApp2 (mkConst ``List.length [0]) instrs (Lean.mkApp (mkConst ``Isa.Core.Program.code) (mkConst p))) (mkRawNatLit v.code.length)
  state (p ++ `size_eq) ty (← mkEqRefl ty.appArg!)

/-- p has the code of q, then b, and the data of q. -/
unsafe def programMore (p q b : Name) : M Unit := do
  let some (_, _, n) := (← getConstInfo (q ++ `size_eq)).type.eq? | throwError "no size"
  let more : List Instr := unsafeCast (← constValue b)
  let (t, ms) := (mkConst (q ++ `trie), mkConst (q ++ `sems))
  let t' ← addPlain (p ++ `trie) (trieOf instrs) (← quoteValue (trieOf instrs) (unsafeCast (Trie.setList (unsafeCast (← constValue (q ++ `trie))) n.rawNatLit?.get! more))).1
  let h ← addThm (← mkEq t' (mkApp4 (mkConst ``Trie.setList) instrs t n (mkConst b))) (← mkEqRefl t')
  let code (p : Name) := Lean.mkApp (mkConst ``Isa.Core.Program.code) (mkConst p)
  state (p ++ `trie_eq) (← mkEq t' (mkApp2 (mkConst ``Trie.ofList) instrs (code p)))
    (mkAppN (mkConst ``more_trie) #[t, t', code q, mkConst b, n, mkConst (q ++ `trie_eq), mkConst (q ++ `size_eq), h])
  let ms' ← addPlain (p ++ `sems) (trieOf micros) (← quoteValue (trieOf micros) (unsafeCast (meaningsFrom (unsafeCast (← constValue (q ++ `sems))) n.rawNatLit?.get! more))).1
  let hs ← addThm (← mkEq ms' (mkApp3 (mkConst ``meaningsFrom) ms n (mkConst b))) (← mkEqRefl ms')
  state (p ++ `sems_eq) (← mkEq ms' (means t')) (mkAppN (mkConst ``more_sems) #[t, t', ms, ms', mkConst b, n, mkConst (q ++ `sems_eq), h, hs])
  let e ← addPlain (p ++ `mem) (mkConst ``SMem) (← valueOf (q ++ `mem))
  state (p ++ `mem_eq) (← mkEq e (Lean.mkApp (mkConst ``SMem.init) (Lean.mkApp (mkConst ``Isa.Core.Program.data) (mkConst p)))) (mkConst (q ++ `mem_eq))

elab "program_size " p:ident : command => Elab.Command.liftTermElabM do M.run (unsafe programSize (← const p))
elab "program_more " p:ident q:ident b:ident : command => Elab.Command.liftTermElabM do M.run (unsafe programMore (← const p) (← const q) (← const b))

end NistP.Kernel
