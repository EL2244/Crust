import Isa.Include
import Mathlib.Tactic.Common
import Batteries.Data.String.Lemmas
import Std.Data.String.ToNat
/-! # The parsers of instructions, for the kernel

The kernel cannot run hash tables and some functions on strings, so copies of the parsers are made in which these are replaced by functions on lists,
with a proof that nothing changes. -/
namespace Isa.X86.Twins
open Core
open Lean Meta Elab

set_option maxRecDepth 100000

def assoc {β} (k : Str) : List (Str × β) → Option β
  | [] => none
  | e :: r => bif e.1 == k then some e.2 else assoc k r

/-- L has the entries of l from the last to the first. -/
theorem ofList_get {β} {l : List (String × β)} {L : List (Str × β)} (h : l.reverse = L.map fun e => (String.ofList e.1, e.2)) (k : String) :
    (Std.HashMap.ofList l)[k]? = assoc k.toList L := by
  rw [Std.HashMap.ofList_eq_insertMany_empty, Std.HashMap.getElem?_insertMany_list, List.findSomeRev?_eq_findSome?_reverse, h]
  clear h
  induction L with
  | nil => simp [assoc]
  | cons e r ih =>
    rw [List.map_cons, List.findSome?_cons, assoc]
    by_cases c : e.1 = k.toList
    · simp [c]
    · have : String.ofList e.1 ≠ k := fun q => c (by simp [← q])
      simpa [c, this, beq_false_of_ne c] using ih

/-- The entries of a table, with the keys as lists. -/
elab "entries% " t:ident : term => do
  let .app _ l := (← getConstInfoDefn (← realizeGlobalConstNoOverload t)).value | throwError "not a table"
  let ty ← whnf (← inferType l)
  let β := ty.appArg!.appArg!
  let go (α : Type) [ToExpr α] : TermElabM Lean.Expr := do
    return toExpr ((← unsafe evalExpr (List (String × α)) ty l).reverse.map fun e => (e.1.toList, e.2))
  if β.isConstOf ``Operand then go Operand else if β.isConstOf ``SMn then go SMn else go VMn

def regList : List (Str × Operand) := entries% regTable
def scalarList : List (Str × SMn) := entries% scalarTable
def vectorList : List (Str × VMn) := entries% vectorTable
theorem reg_get (k : String) : regTable[k]? = assoc k.toList regList := ofList_get (by decide +kernel) k
theorem reg_has (k : String) : regTable.contains k = (assoc k.toList regList).isSome := by rw [← reg_get, Std.HashMap.contains_eq_isSome_getElem?]
theorem scalar_get (k : String) : scalarTable[k]? = assoc k.toList scalarList := ofList_get (by decide +kernel) k
theorem vector_get (k : String) : vectorTable[k]? = assoc k.toList vectorList := ofList_get (by decide +kernel) k
theorem str_list (l : Str) : l.str.toList = l := String.toList_ofList

open String in
theorem splitOnAux_char (c : Char) : ∀ (r l m : List Char) (acc : List String),
    splitOnAux (ofList (l ++ m ++ r)) (ofList [c]) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m⟩ 0 acc =
      acc.reverse ++ (List.splitOnPPrepend (· == c) r m.reverse).map ofList
  | [], l, m, acc => by
    unfold splitOnAux
    rw [if_pos (by simp [-ofList_append, atEnd_iff, rawEndPos_ofList, utf8Len_append, Pos.Raw.mk_le_mk])]
    simpa using extract_of_valid l m []
  | a :: r, l, m, acc => by
    unfold splitOnAux
    have pos := a.utf8Size_pos
    have g := get_of_valid (l ++ m) (a :: r)
    have n := next_of_valid (l ++ m) a r
    have g0 : Pos.Raw.get (ofList [c]) 0 = c := by simpa using get_of_valid [] [c]
    have n0 : Pos.Raw.next (ofList [c]) 0 = ⟨c.utf8Size⟩ := by simpa using next_of_valid [] c []
    simp only [utf8Len_append, List.headD_cons] at g n
    rw [if_neg (by simp [-ofList_append, atEnd_iff, rawEndPos_ofList, utf8Len_append, Pos.Raw.mk_le_mk]; omega), g, g0]
    dsimp only
    split
    · rename_i h
      obtain rfl : a = c := by simpa using h
      rw [n, n0, if_pos (by rw [atEnd_iff, rawEndPos_ofList]; simp [Pos.Raw.mk_le_mk])]
      have e := extract_of_valid l m (a :: r)
      have := splitOnAux_char a r (l ++ m ++ [a]) [] (ofList m :: acc)
      simp only [List.append_assoc, List.append_nil, utf8Len_append, utf8Len_cons, utf8Len_nil, Nat.zero_add, Nat.add_zero, List.singleton_append] at this e ⊢
      rw [show (⟨utf8Len l + utf8Len m + a.utf8Size⟩ : Pos.Raw).unoffsetBy ⟨a.utf8Size⟩ = ⟨utf8Len l + utf8Len m⟩ by simp [Pos.Raw.unoffsetBy], e, Nat.add_assoc, this]
      simp [List.splitOnPPrepend_cons_eq_if]
    · rename_i h
      have := splitOnAux_char c r l (m ++ [a]) acc
      simp only [List.append_assoc, utf8Len_append, utf8Len_cons, utf8Len_nil, Nat.zero_add, List.singleton_append] at this n ⊢
      rw [show (⟨utf8Len l + utf8Len m⟩ : Pos.Raw).unoffsetBy 0 = ⟨utf8Len l + utf8Len m⟩ by simp [Pos.Raw.unoffsetBy], n, Nat.add_assoc, this]
      simp [List.splitOnPPrepend_cons_eq_if, h]

def splitChar (s : String) (c : Char) : List String := (List.splitOnP (· == c) s.toList).map String.ofList

theorem splitOn_char (c : Char) (s : String) : s.splitOn (String.ofList [c]) = splitChar s c := by
  rw [String.splitOn, if_neg (by simp [← String.toList_inj])]
  simpa [splitChar] using splitOnAux_char c s.toList [] [] []

theorem split1 (s : String) : s.splitOn "." = splitChar s '.' := splitOn_char '.' s
theorem split2 (s : String) : s.splitOn "[" = splitChar s '[' := splitOn_char '[' s
theorem split3 (s : String) : s.splitOn "/" = splitChar s '/' := splitOn_char '/' s
theorem split4 (s : String) : s.splitOn " " = splitChar s ' ' := splitOn_char ' ' s
theorem split5 (s : String) : s.splitOn "-" = splitChar s '-' := splitOn_char '-' s

def natOf (s : String) : Option Nat :=
  if s ≠ "" ∧ (∀ c ∈ s.toList, c.isDigit ∨ c = '_') ∧ ¬ ['_', '_'] <:+: s.toList ∧ s.toList.head? ≠ some '_' ∧ s.toList.getLast? ≠ some '_' then
    some (Nat.ofDigitChars 10 (s.toList.filter (· != '_')) 0) else none

theorem toNat_list (s : String) : s.toNat? = natOf s := by
  unfold natOf
  split
  · exact String.toNat?_eq_some_ofDigitChars (String.isNat_iff.2 ‹_›)
  · exact String.toNat?_eq_none (Bool.eq_false_iff.2 fun h => ‹¬ _› (String.isNat_iff.1 h))

/-- `twin f using l..` defines f.t, the body of f rewritten with the equations and definitions l, and proves f.t_eq : f = f.t. -/
elab "twin " f:ident " using " ls:ident* : command => Command.liftTermElabM do
  let c ← realizeGlobalConstNoOverload f
  let v ← Core.transform (← getConstInfoDefn c).value (pre := fun      -- names for strings are put in place
    | .letE _ (.const ``String _) x b _ => return .visit (b.instantiate1 x)
    | _ => return .continue)
  let mut s : SimpTheorems := {}
  for l in ls do
    let n ← realizeGlobalConstNoOverload l
    s ← if (← getConstInfo n) matches .thmInfo _ then s.addConst n else s.addDeclToUnfold n
  let (r, _) ← simp v (← Simp.mkContext { zeta := false, beta := false, eta := false, iota := false, proj := false, dsimp := false, maxSteps := 10000000 } #[s]
    (← getSimpCongrTheorems))
  addAndCompile <| .defnDecl { name := c ++ `t, levelParams := [], type := ← inferType v, value := ← instantiateMVars r.expr, hints := .regular 1000, safety := .safe }
  addDecl <| .thmDecl { name := c ++ `t_eq, levelParams := [], type := ← mkEq (mkConst c) (mkConst (c ++ `t)), value := ← instantiateMVars (← r.getProof) }

set_option maxHeartbeats 0
set_option Elab.async false

twin addrReg using reg_get str_list
twin attOperand using reg_get str_list addrReg.t_eq
twin intelOperand using reg_get reg_has str_list addrReg.t_eq
twin parseRaw using scalar_get vector_get str_list attOperand.t_eq intelOperand.t_eq
twin A64.regNum using toNat_list
twin A64.gpr using A64.regNum.t_eq
twin A64.vreg using A64.regNum.t_eq toNat_list split1 split2
twin A64.zreg using A64.regNum.t_eq toNat_list split1 split2 split3
twin A64.parseAddr using A64.gpr.t_eq A64.zreg.t_eq split4
twin A64.operand using A64.parseAddr.t_eq A64.gpr.t_eq A64.vreg.t_eq A64.zreg.t_eq split4 split5
twin A64.parseSve using toNat_list
twin A64.parseA64 using A64.parseSve.t_eq
twin A64.parseRaw using A64.operand.t_eq A64.gpr.t_eq A64.parseA64.t_eq

end Isa.X86.Twins
