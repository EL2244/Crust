import Small.TopDef
/-! Entries that leave pub and sec in memory: patterns, leakage, checks. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

section
variable (T : Target)
/-- As entryOut, without the wipes of sec and pub. -/
def keepOut (w w' b sp work : Nat) : List (Pat × List Nat) :=
  pops T [6] sp ++ [(.op (.lea 7 (at0 6 w)), []), (.op (.lea 7 (at0 7 w')), []), (.clear 32, []), (.clear 0, []),
    (.wipe 16 6 7 32, [work, work + (w + w')])] ++
  pops T [7, 6] (sp + pace T) ++ pops T [7, 6] (sp + 3 * pace T) ++
  pops T (saved T).reverse (sp + 5 * pace T) ++ wipes (T.free.filter fun r => !(saved T).contains r) ++
  [(.op (.get 4 7 (.imm b)), []), (.burn T.sp (pace T) (if T.pushes then 0 else 32) 7, [sp + pace T * (stored T).length, b]),
   (.op (.lea T.sp (at0 T.sp (pace T * b / 4096 * 4096))), []), (.op (.lea T.sp (at0 T.sp (pace T * b % 4096))), []),
   (.op (.cmp 0 (.imm 0)), []), back T (sp + pace T * (stored T).length)]
/-- The operations before and after the call of the body. -/
def keeper (ns w w' b : Nat) : List Pat × List Pat :=
  ((entryIn T ns (fun _ => 0) 0 0).map (·.1), (keepOut T w w' b 0 0).map (·.1))
def isKeep (ns w w' b body pc : Nat) (L : Ops) : Bool :=
  match eats (keeper T ns w w' b).1 pc L with
  | some (pc, (.call sp (.imm off), n) :: l) =>
    sp == (if T.pushes then some T.sp else none) && target (pc + n) off == body && (eats (keeper T ns w w' b).2 (pc + n) l).isSome
  | _ => false
/-- Flags, registers, stack and workspace at the return. -/
def sweptAt (P : Place) (w stack : Nat) : List Nat :=
  let v := Lang.rd P.regs
  0 :: 0 :: ((List.range 64).map fun r => if r = T.sp then v r + over T else if r ∈ T.free ∧ r ∉ saved T then 0 else v r) ++
    .replicate stack 0 ++ .replicate w 0
/-- What the entry shows after its body, up to the return. -/
def keepEnd (P : Place) (ns w w' stack pc : Nat) (L : Ops) : List (List Nat) :=
  let (q, n, l) := entryMid T ns pc L
  shows P.code (keepOut T w w' (burnt T stack) (Lang.rd P.regs T.sp - pace T * (stored T).length) P.work) (q + n) l
def keepLeak (P : Place) (ns w w' stack pc : Nat) (L : Ops) (body : Nat → Nat → Nat → Processor.K Unit) : Tr :=
  let v := Lang.rd P.regs
  let sp := v T.sp - pace T * (stored T).length
  let (q, n, _) := entryMid T ns pc L
  (do
    puts (shows P.code (entryIn T ns v (v T.sp) P.work) pc L)
    K.put ((P.code + q) :: if T.pushes then [sp - 8, P.code + (q + n)] else [])
    body P.work (sp - over T) (P.code + (q + n))
    puts (keepEnd T P ns w w' stack pc L ++ [sweptAt T P (w + w') stack]) : Processor.K Unit) fun _ => .done
end

/-! The memory at the end holds the last commit. a, n, b, m: the variables with address and length of pub and sec. -/
/-- The code writes none of the variables xs. -/
def spares (xs : List Nat) : Code → Bool
  | .seq x y | .ite _ _ _ x y => spares xs x && spares xs y
  | .loop _ _ _ x => spares xs x
  | .ins i => i.dst.all (!xs.contains ·)
  | .call _ _ d => d.all (!xs.contains ·)
  | _ => true
def isCommit (a n b m : Nat) : Code → Code → Bool
  | .ins (.lea p ⟨some a', none, 0, 0⟩), .seq (.ins (.lea p' ⟨some b', none, 0, 0⟩))
      (.call 1 [.var _, .var x, .var n', .var x', .var m'] none) =>
    a' == a && b' == b && n' == n && m' == m && x == p && x' == p' && p != p'
  | _, _ => false
/-- From whether memory holds the last commit before the code, whether it does after it. none: not at an exit. -/
def after (a n b m : Nat) : Code → Bool → Option Bool
  | .skip, k => some k
  | .seq x y, k => if isCommit a n b m x y then some true else (after a n b m x k).bind (after a n b m y)
  | .ins i, k => some (k && i.dst.isSome)
  | .ite _ _ _ x y, k => (after a n b m x k).bind fun p => (after a n b m y k).map (p && ·)
  | .loop _ _ _ x, _ => (after a n b m x false).map fun _ => false
  | .zero .., _ => some false
  | .call f .., k => some (k && f == 3)
  | .exit, k => if k then some true else none
def ends (q : Fn) : Bool :=
  match q.ps with
  | z :: a :: n :: b :: m :: _ => decide [z, a, n, b, m].Nodup && spares [a, n, b, m] q.body && after a n b m q.body false == some true
  | _ => false
/-- Commits stand in the entry only, and name the arrays 0 and 1. -/
def onStore (top : Bool) : Stmt → Bool
  | .seq x y | .ite _ x y => onStore top x && onStore top y
  | .for _ _ _ x => onStore top x
  | .call _ x .. => onStore false x
  | .commit y _ z => top && y.a == 0 && z == 1
  | _ => true

/-! The data of the binary, with a second list of entries. -/
variable (D : Data) (keeps : List (Nat × EntryInfo)) (vec : Proc → Option (Fn × (Dyn → Processor.K Unit))) (S : Source)
def Data.keep (h : Head) : Option (EntryInfo × Nat × Ops) := do
  let g ← keeps.lookup (key h.name)
  pure (g, ← D.ops g.part g.count)
def Data.keepOk (p : Proc) : Bool :=
  match D.tbl (key p.head.name), D.keep keeps p.head with
  | some i, some (g, a, L) => isKeep D.T (onStack D.T p.head) g.w g.w' (burnt D.T D.stack) i.at_ a L && (D.image.hooks.lookup a).isNone &&
      i.room ≤ g.w + g.w' && (g.w + g.w') % 16 == 0 && g.w + g.w' < 2 ^ 32
  | _, _ => false
/-- The entry p ends each path with a commit. -/
def Data.endsOk (p : Proc) : Bool := (lowFn (D.cfg vec) true p).any fun x => ends x.1
def Data.keeping {ε : Type} (code : ε → Proc) : Binary ε :=
  ⟨D.T, D.image, fun e => ((D.keep keeps (code e).head).map fun g => (g.2.1, g.1.w + g.1.w')).getD (0, 0)⟩
/-- The leakage of the machine from what the entry p shows. -/
def Data.held (p : Proc) (P : Place) (lens : List Nat) : Tr :=
  match lowFn (D.cfg vec) true p, frameOf (D.cfg vec) true p.head p.body, D.tbl (key p.head.name), D.keep keeps p.head with
  | some (_, flow), some (y, _), some i, some (g, a, ops) =>
    (flow (Dyn.enter ⟨P.code, P.io, 0, [], lens, fun _ => true⟩ P.work y P.arr) 0 fun _ => .done).comp
      (keepLeak D.T P (onStack D.T p.head) g.w g.w' D.stack a ops
        (leaks D.T P.code (D.frags vec S) (D.outs P) (i.deep + 1) (key p.head.name) .done))
  | _, _, _, _ => .done

end Small
