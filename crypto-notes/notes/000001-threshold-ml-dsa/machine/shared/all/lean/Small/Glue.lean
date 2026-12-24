import Small.Walk
/-! The fixed code around the checked functions: the entry and the three calls of the calling program, as patterns of operations,
with the words that each shows. -/
namespace Small
open Threshold Threshold.Processor

inductive Pat
  | op (m : Mop)
  /-- register r becomes zero -/
  | clear (r : Nat)
  /-- cmp u v; jump ge to the end; then put k [u] z; lea u [u + k]; cmp u v; jump lt back to the put -/
  | wipe (k u v z : Nat)
  /-- the comparison a; jump c to the end; m -/
  | unless (a : Mop) (c : Cond) (m : Mop)
  /-- push z; lea n [n - 1]; cmp n 0; jump ne back to the push -/
  | burn (sp k z n : Nat)
  deriving Repr
def at0 (r d : Nat) : Adr := ⟨r, none, 0, d⟩
def clears (r : Nat) (m : Mop) : Bool :=
  if r < 32 then m == .alu .xor 32 r r (.reg r) || m == .get 8 r (.imm 0) else m == .vec .xor 64 r r (.reg r)
abbrev Ops := List (Mop × Nat)
/-- The pattern stands at pc: the place and the operations after it. -/
def Pat.eat : Pat → Nat → Ops → Option (Nat × Ops)
  | .op m, pc, (m', n) :: l => if m' = m then some (pc + n, l) else none
  | .clear r, pc, (m, n) :: l => if clears r m then some (pc + n, l) else none
  | .wipe k u v z, pc, (a, n1) :: (.jump (some .ge) o, n2) :: (b, n3) :: (c, n4) :: (d, n5) :: (.jump (some .lt) o', n6) :: l =>
    if a = .cmp u (.reg v) ∧ b = .put k (at0 u 0) z ∧ c = .lea u (at0 u k) ∧ d = a ∧
        target (pc + n1 + n2) o = pc + n1 + n2 + n3 + n4 + n5 + n6 ∧ target (pc + n1 + n2 + n3 + n4 + n5 + n6) o' = pc + n1 + n2
    then some (pc + n1 + n2 + n3 + n4 + n5 + n6, l) else none
  | .unless a c m, pc, (a', n1) :: (.jump (some c') o, n2) :: (m', n3) :: l =>
    if a' = a ∧ c' = c ∧ m' = m ∧ target (pc + n1 + n2) o = pc + n1 + n2 + n3 then some (pc + n1 + n2 + n3, l) else none
  | .burn sp k z r, pc, (a, n1) :: (b, n2) :: (c, n3) :: (.jump (some .ne) o, n4) :: l =>
    if a = .push sp k z ∧ b = .lea r (at0 r (2 ^ 64 - 1)) ∧ c = .cmp r (.imm 0) ∧ target (pc + n1 + n2 + n3 + n4) o = pc
    then some (pc + n1 + n2 + n3 + n4, l) else none
  | _, _, _ => none
def eats : List Pat → Nat → Ops → Option (Nat × Ops)
  | [], pc, l => some (pc, l)
  | p :: ps, pc, l => match p.eat pc l with
    | some (pc, l) => force pc fun pc => eats ps pc l
    | none => none
/-- What the pattern at address a shows; w: the words of an operation, start and end of a range, or 0 if the jump is not
taken and the words of the last operation, or sp and the number of pushes. -/
def Pat.shows (a : Nat) (w : List Nat) : Pat → Ops → List (List Nat)
  | .wipe k .., (_, n1) :: (_, n2) :: (_, n3) :: (_, n4) :: (_, n5) :: _ =>
    let n := (w.getD 1 0 - w.getD 0 0) / k
    [a] :: [a + n1, if n = 0 then 1 else 0] :: (List.range n).flatMap fun j =>
      [[a + n1 + n2, w.getD 0 0 + k * j], [a + n1 + n2 + n3], [a + n1 + n2 + n3 + n4], [a + n1 + n2 + n3 + n4 + n5, if j + 1 < n then 1 else 0]]
  | .unless .., (_, n1) :: (_, n2) :: _ => [a] :: [a + n1, w.headD 0] :: if w.headD 0 = 0 then [(a + n1 + n2) :: w.drop 1] else []
  | .burn _ k .., (_, n1) :: (_, n2) :: (_, n3) :: _ => (List.range (w.getD 1 0)).flatMap fun j =>
      [[a, w.getD 0 0 - k * (j + 1), 0], [a + n1], [a + n1 + n2], [a + n1 + n2 + n3, if j + 1 < w.getD 1 0 then 1 else 0]]
  | _, _ => [a :: w]
def shows (base : Nat) : List (Pat × List Nat) → Nat → Ops → List (List Nat)
  | [], _, _ => []
  | (p, w) :: ps, pc, l => p.shows (base + pc) w l ++ match p.eat pc l with
    | some (pc, l) => shows base ps pc l
    | none => []

variable (T : Target)
def arg (j : Nat) : Nat := T.args.getD j 0
/-- The bytes by which a push moves sp. -/
def pace : Nat := if T.pushes then 8 else 16
def wipes (rs : List Nat) : List (Pat × List Nat) := rs.map fun r => (.clear r, [])
/-- Pushes rs from sp on down; v gives the values. -/
def pushes (v : Nat → Nat) : List Nat → Nat → List (Pat × List Nat)
  | [], _ => []
  | r :: rs, sp => (.op (.push T.sp (pace T) r), [sp - pace T, v r]) :: pushes v rs (sp - pace T)
def pops : List Nat → Nat → List (Pat × List Nat)
  | [], _ => []
  | r :: rs, sp => (.op (.pop T.sp (pace T) r), [sp]) :: pops rs (sp + pace T)
def back (sp : Nat) : Pat × List Nat := if T.pushes then (.op (.ret (some T.sp)), [sp]) else (.op (.ret none), [])

/-! The call of function k of the calling program. Register via takes its address. On x86-64 register 3 keeps sp, and a push aligns
it. After a commit that fails, the stub returns for its caller. -/
def via : Nat := if T.pushes then 0 else 9
def arity (k : Nat) : Nat := if k = 2 then 4 else 5
def spare (k : Nat) : List Nat := (T.free ++ T.own).filter fun r =>
  !(r == via T || (T.args.take (arity k)).contains r || if T.pushes then r == 3 || r == 10 else r == 30)
def stubIn (k io fp sp ra : Nat) : List (Pat × List Nat) :=
  (if T.pushes then [] else pushes T (fun _ => ra) [30] sp) ++
  [(.op (.get 8 (via T) (.mem (at0 T.fp 0))), [fp]), (.op (.get 8 (arg T 0) (.mem (at0 (via T) 0))), [io]),
   (.op (.get 8 (via T) (.mem (at0 (via T) (8 * k)))), [io + 8 * k])] ++
  ((List.range (arity k - 1)).map fun j => (.op (.get 8 (arg T (j + 1)) (.mem (at0 T.fp (8 * j + 8)))), [fp + (8 * j + 8)])) ++
  wipes (spare T k) ++
  if T.pushes then [(.op (.get 8 3 (.reg T.sp)), []), (.op (.get 8 10 (.reg T.sp)), []), (.op (.alu .and 32 10 10 (.imm 8)), []),
    (.unless (.cmp 10 (.imm 0)) .eq (.push T.sp 8 10), [if sp % 16 = 0 then 1 else 0, sp - 8, 8])]
  else [(.op (.cmp T.fp (.imm 0)), [])]
def stubCall : Mop := .call (if T.pushes then some T.sp else none) (.reg (via T))
/-- ok: 1, or 0 after a commit that failed. -/
def stubOut (k sp ok : Nat) : List (Pat × List Nat) :=
  (if T.pushes then [(.op (.get 8 T.sp (.reg 3)), [])] else []) ++
  (if k = 1 then [(.op (.get 4 0 (.reg 0)), []),
    (.unless (.cmp 0 (.imm 1)) .eq (.pop T.sp (pace T) (if T.pushes then 0 else 30)), [ok, sp - (16 - 2 * over T)])] else []) ++
  (if T.pushes then [] else pops T [30] (sp - 16 * ok)) ++ [back T (sp + 8 * (1 - ok))]
/-- All operations of the stub, for the assembler and the check. -/
def stub (k : Nat) : List Pat := (stubIn T k 0 0 0 0).map (·.1) ++ .op (stubCall T) :: (stubOut T k 0 1).map (·.1)

/-! The entry, with ns arguments on the stack and w + w' bytes of workspace; b pushes of zero clear the stack. -/
def saved : List Nat := T.fp :: T.own ++ if T.pushes then [] else [30]
def stored : List Nat := saved T ++ [arg T 2, arg T 3, arg T 4, arg T 5, arg T 1]
/-- v: the registers at the call; top: sp at the call. -/
def entryIn (ns : Nat) (v : Nat → Nat) (top work : Nat) : List (Pat × List Nat) :=
  (.op (.jump none 0), []) :: pushes T v (stored T) top ++ [(.op (.get 8 T.fp (.reg (arg T 1))), []), (.op (.put 8 (at0 T.fp 0) (arg T 0)), [work])] ++
  ((T.args.drop 2).zipIdx.map fun (r, j) => (.op (.put 8 (at0 T.fp (8 * j + 8)) r), [work + (8 * j + 8)])) ++
  (List.range ns).flatMap fun j =>
    [(.op (.get 8 0 (.mem (at0 T.sp (pace T * (stored T).length + over T + 8 * j)))), [top + over T + 8 * j]),
     (.op (.put 8 (at0 T.fp (8 * (T.args.length - 1 + j))) 0), [work + 8 * (T.args.length - 1 + j)])]
/-- Zeros for the n bytes from p on, with p in register 6 and n in register 7; registers 0 and 32 are zero. -/
def range0 (p n : Nat) : List (Pat × List Nat) :=
  [(.op (.lea 1 ⟨6, some 7, 0, 0⟩), []), (.op (.alu .shr 64 7 7 (.imm 4)), [4]), (.op (.alu .shl 64 7 7 (.imm 4)), [4]),
   (.op (.lea 7 ⟨6, some 7, 0, 0⟩), []), (.wipe 16 6 7 32, [p, p + n / 16 * 16]), (.wipe 1 6 1 0, [p + n / 16 * 16, p + n])]
/-- sp: after the pushes. -/
def entryOut (w w' b sp work pub np sec ns : Nat) : List (Pat × List Nat) :=
  pops T [6] sp ++ [(.op (.lea 7 (at0 6 w)), []), (.op (.lea 7 (at0 7 w')), []), (.clear 32, []), (.clear 0, []),
    (.wipe 16 6 7 32, [work, work + (w + w')])] ++
  pops T [7, 6] (sp + pace T) ++ range0 sec ns ++
  pops T [7, 6] (sp + 3 * pace T) ++ [(.op (.get 8 2 (.reg 6)), [])] ++ range0 pub np ++
  [(.op (.get 4 8 (.imm 255)), []), (.unless (.cmp 2 (.reg 1)) .ge (.put 1 (at0 2 0) 8), [if np = 0 then 1 else 0, pub])] ++
  pops T (saved T).reverse (sp + 5 * pace T) ++ wipes (T.free.filter fun r => !(saved T).contains r) ++
  [(.op (.get 4 7 (.imm b)), []), (.burn T.sp (pace T) (if T.pushes then 0 else 32) 7, [sp + pace T * (stored T).length, b]),
   (.op (.lea T.sp (at0 T.sp (pace T * b / 4096 * 4096))), []), (.op (.lea T.sp (at0 T.sp (pace T * b % 4096))), []),
   (.op (.cmp 0 (.imm 0)), []), back T (sp + pace T * (stored T).length)]
/-- The operations before and after the call of the body. -/
def entry (ns w w' b : Nat) : List Pat × List Pat :=
  ((entryIn T ns (fun _ => 0) 0 0).map (·.1), (entryOut T w w' b 0 0 0 0 0 0).map (·.1))

/-- The operations L at pc are the stub for function k. -/
def isStub (k pc : Nat) (L : Ops) : Bool := (eats (stub T k) pc L).isSome
/-- The operations L at pc are the entry, and it calls the place body. -/
def isEntry (ns w w' b body pc : Nat) (L : Ops) : Bool :=
  match eats (entry T ns w w' b).1 pc L with
  | some (pc, (.call sp (.imm off), n) :: l) =>
    sp == (if T.pushes then some T.sp else none) && target (pc + n) off == body && (eats (entry T ns w w' b).2 (pc + n) l).isSome
  | _ => false

/-- Flags and registers as function k of the calling program finds them; v: at the call of the entry; next: the place after the
call. -/
def stubRegs (k : Nat) (v : Nat → Nat) (caller vs : List Nat) (fp sp next : Nat) : List Nat :=
  (if T.pushes then sp % 16 else fp) :: 0 :: (List.range 64).map fun r =>
  if r = T.sp then (if T.pushes then sp / 16 * 16 - 8 else sp - 16) else if r = T.fp then fp
  else if r = via T then caller.getD k 0 else if r = arg T 0 then caller.getD 0 0
  else if r ∈ T.args.take (arity k) then vs.getD (T.args.idxOf r) 0
  else if T.pushes ∧ r = 3 then sp else if T.pushes ∧ r = 10 then sp % 16 else if !T.pushes ∧ r = 30 then next
  else if r ∈ T.free ++ T.own then 0 else v r
def puts : List (List Nat) → K Unit
  | [] => pure ()
  | l :: ls => do K.put l; puts ls
/-- The place of the call in the stub, its length, and the operations after it. -/
def stubMid (k pc : Nat) (L : Ops) : Nat × Nat × Ops :=
  match eats ((stubIn T k 0 0 0 0).map (·.1)) pc L with
  | some (pc, (_, n) :: l) => (pc, n, l)
  | _ => (0, 0, [])
/-- The leakage of the stub at pc. -/
def stubLeak (P : Place) (k pc : Nat) (L : Ops) (ex : Tr) (fp sp ra : Nat) : K Unit := do
  let vs ← K.get
  let (q, n, l) := stubMid T k pc L
  puts (shows P.code (stubIn T k P.io fp sp ra) pc L)
  K.put ((P.code + q) :: if T.pushes then [sp / 16 * 16 - 8, P.code + (q + n)] else [])
  K.put (P.caller.getD k 0 :: stubRegs T k (Lang.rd P.regs) P.caller vs fp sp (P.code + (q + n)))
  fun κ => .get fun
    | some _ => puts (shows P.code (stubOut T k sp 0) (q + n) l) fun _ => ex
    | none => puts (shows P.code (stubOut T k sp 1) (q + n) l) κ
/-- The leakage of a hash function as an oracle. -/
def hookLeak (base pc fp sp ra : Nat) : K Unit := do
  let vs ← K.get
  K.put ((base + pc) :: ra :: fp :: sp :: vs)
  let _ ← K.get
/-- The place of the call in the entry, its length, and the operations after it. -/
def entryMid (ns pc : Nat) (L : Ops) : Nat × Nat × Ops :=
  match eats (entry T ns 0 0 0).1 pc L with
  | some (pc, (_, n) :: l) => (pc, n, l)
  | _ => (0, 0, [])
def burnt (stack : Nat) : Nat := stack / pace T
end Small
