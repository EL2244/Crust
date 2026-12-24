import NistP.Small.Check.Shim
import NistP.Small.Check.Over
import NistP.Small.Check.Pace
/-! # What stands for a machine while the text around it is checked -/
namespace NistP.Small.Across
open NistP.Edge

def u64 : Ty := ⟨64, false, true⟩
def i32 : Ty := ⟨32, true, false⟩
def seqs (l : List Code) : Code := l.foldr .seq .unset
def calls (f : String) (l : List Code) : Code := .call (.fn f) (l.foldr .arg .nil)
/-- k bytes behind the pointer in variable x -/
def at' (x k : Nat) : Code := .step 1 u64 (.get x) (.num k)
def word (x k : Nat) : Code := .load 8 (at' x (8 * k))
def must (c : Code) : Code := .ite c .unset .stop
/-- n bytes from byte j of y to byte i of x -/
def move (x i y j n : Nat) : Code := if n = 0 then .unset else .copy false (at' x i) (at' y j) (.num n)
def u8 : Ty := ⟨8, false, true⟩
/-- The first k bytes from byte j of y on, as a number -/
def packed (y j : Nat) : Nat → Code
  | 0 => .num 0
  | k + 1 => .bin .or u64 (packed y j k) (.bin .shl u64 (.cast u8 u64 (.load 1 (at' y (j + k)))) (.num (8 * k)))
/-- n bytes of y into the words of x from word i on -/
def pack (x i y n : Nat) : Code := seqs ((List.range (cellsOf n)).map fun c => .store 8 (at' x (8 * (i + c))) (packed y (8 * c) (min 8 (n - 8 * c))))
def unpack (x y n : Nat) : Code := seqs ((List.range n).map fun i => .store 1 (at' x i) (.cast u64 u8 (.bin .shr u64 (word y (i / 8)) (.num (8 * (i % 8))))))
def touch (x n : Nat) : Code := if n = 0 then .unset else .probe 1 (.get x)
def apart (x n y k : Nat) : Code := if n = 0 ∨ k = 0 then .unset else .apart (.get x) (.num n) (.get y) (.num k)

/-- The cells that a run leaves as they were: those that it keeps and, if it is on public data, PACE (119) and the constants that it asks for. -/
def kept (r : Run) (free : List Nat) : List Nat :=
  (List.range memoryWords).filter ((r.keeps ++ if r.secret then [] else 119 :: (r.consts.map (·.1)).filter (!free.contains ·)).foldl (fun s k => s ||| 1 <<< k) 0).testBit
def plain (D : Dump) (prog : List Nat) : Run := { prog, consts := D.constants.zipIdx.map (·.swap) }

/-- The values of PACE at which a run may be started; the pieces of writers have theirs in common. -/
class Paces where
  of : Run → List Nat
  piece : List Nat
  some : ∀ r, of r ≠ []
  pieces : ∀ D l, of (plain D l) = piece
  beyond : List Nat := []      -- the numbers of further runs
  small : ∀ i ∈ beyond, i < 100 := by simp
  even : List Nat → Bool → Nat → Bool      -- program, on secrets or not, and output of the runs whose stack the program and the output tell
  wipes : even [256] true 0
  cells : ∀ l, even l false 0

/-- Signing, the runs for digests and END 1 alone -/
def paired (r : Run) : Bool := r.secret && (r.out == 0 && r.memOut.length ≤ 9 || 0 < r.out && r.out == 2 * r.in1 && r.in1 ≤ 66)
instance (priority := low) Paces.low : Paces := ⟨fun r => pacesOf (if paired r then 2 else 0), List.range 16, fun r => by split <;> decide, fun _ _ => rfl, [], nofun,
  fun l s _ => !s || (decode (l.getLastD 0)).n < 2, by decide, fun _ => rfl⟩

/-- The word k behind x is one of these numbers. -/
def among (x k : Nat) (l : List Nat) : Code := l.foldr (fun z c => .ite (.bin .eq u64 (word x k) (.num z)) .unset c) .stop

variable [Paces]
def asked (r : Run) (free : List Nat) : List (Nat × Nat) := r.consts.filter (!(119 :: free).contains ·.1)
/-- Spans of cells with the place of the first among them all -/
def placed : List (Nat × Nat) → Nat → List (Nat × Nat × Nat)
  | [], _ => []
  | (c, n) :: l, k => (c, k, n) :: placed l (k + n)

/-! Variables: program, memory, tables, in0, in1, out; a seventh argument; then the words handed over, the results, the new memory, the status. -/

/-- What the call asks of its arguments. -/
def demands (r : Run) (free : List Nat) : Code := seqs (
  [touch 2 r.tables, touch 3 r.in0, touch 4 r.in1, touch 5 r.out, apart 1 (8 * memoryWords) 0 (8 * r.prog.length), apart 1 (8 * memoryWords) 2 (8 * r.tables), apart 1 (8 * memoryWords) 3 r.in0, apart 1 (8 * memoryWords) 4 r.in1,
    apart 1 (8 * memoryWords) 5 r.out, apart 5 r.out 0 (8 * r.prog.length), apart 5 r.out 2 (8 * r.tables), among 1 119 (Paces.of r)] ++
  (asked r free).map fun e => must (.bin .eq u64 (word 1 e.1) (.num e.2)))

/-- All words on which the call depends, in the order of `Call`. -/
def gathers (r : Run) : Code := seqs (
  (placed (Text.spans r.memIn) 0).map (fun e => move 7 (8 * e.2.1) 1 (8 * e.1) (8 * e.2.2)) ++
  [move 7 (8 * r.tableAt) 2 0 (8 * r.tables), pack 7 r.in0At 3 r.in0, pack 7 r.in1At 4 r.in1, .store 8 (at' 7 (8 * r.nArg)) (calls "fastp_control" []),
    move 7 (8 * (r.nArg + 1)) 1 0 (8 * memoryWords), pack 7 (r.nArg + 1 + memoryWords) 5 r.out])

def within (r : Run) (c : Code) : Code :=
  .scope 7 (.num (8 * (r.nArg + 1 + memoryWords + cellsOf r.out))) 8 <| .scope 8 (.num (8 * (cellsOf r.out + r.memOut.length))) 8 <| .scope 9 (.num (8 * memoryWords)) 8 c

/-- Run i: the results of fastp_machine i, and the words of fastp_left i in the cells that are not kept. -/
def perform (i : Nat) (r : Run) (free : List Nat) : Code := .seq (demands r free) <| within r <| seqs (
  [gathers r, .set 10 (calls s!"fastp_machine{i}" [.get 7, .get 8]), calls s!"fastp_left{i}" [.get 7, .get 9]] ++
  (Text.spans (kept r free)).map (fun e => move 9 (8 * e.1) 1 (8 * e.1) (8 * e.2)) ++
  (placed (Text.spans r.memOut) (cellsOf r.out)).map (fun e => move 9 (8 * e.1) 8 (8 * e.2.1) (8 * e.2.2)) ++
  [move 1 0 9 0 (8 * memoryWords), unpack 5 8 r.out, .ret (.get 10)])

/-- END 1 alone.  The memory is shown to fastp_left i, so that it holds numbers. -/
def wipe (i : Nat) (r : Run) (free : List Nat) : Code :=
  let r' : Run := { prog := [256], consts := r.consts, secret := true }
  .seq (demands r' free) <| within r <| seqs [.fill (.get 7) (.num 0) (.num (8 * (r.nArg + 1 + memoryWords + cellsOf r.out))), move 7 (8 * (r.nArg + 1)) 1 0 (8 * memoryWords),
    calls s!"fastp_left{i}" [.get 7, .get 9], move 9 0 1 0 (8 * memoryWords), .fill (.get 9) (.num 0) (.num (8 * fieldAt)), move 1 0 9 0 (8 * memoryWords), .ret (.num 0)]

/-- c, if the program is prog.  The first byte of each word is read alone, so that the word is made of bytes. -/
def ifProgram (prog : List Nat) (c : Code) : Code :=
  .loop (seqs (prog.zipIdx.map (fun e => .ite (.bin .eq u64 (word 0 e.2) (.num e.1)) (.load 1 (at' 0 (8 * e.2))) .brk) ++ [c])) .stop

/-- With rest, a seventh argument has to be that number. -/
def stand (runs : List (Nat × Run)) (free : List Nat) (rest : Option Nat) : Func :=
  ⟨if rest.isSome then 7 else 6, 11, seqs (rest.toList.map (fun n => must (.bin .eq u64 (.get 6) (.num n))) ++
    ifProgram [256] (wipe (runs.headD default).1 (runs.headD default).2 free) :: runs.map (fun x => ifProgram x.2.prog (perform x.1 x.2 free)) ++ [.stop])⟩

def _root_.NistP.Edge.Program.with (P : Program) (symbol : String) (f : Func) : Program := { P with funcs := P.funcs ++ [(symbol, f)] }

/-- Calls through the member run of a field, 8 bytes into it, are also given the number of bytes from the memory to the end of its object. -/
def spanning : Code → Code
  | .call f@(.load 8 (.step 1 _ _ (.num 8))) (.arg p (.arg m@(.narrow x _) (.arg t (.arg a (.arg b (.arg o .nil)))))) =>
    .call f (.arg p (.arg m (.arg t (.arg a (.arg b (.arg o (.arg (.span x) .nil)))))))
  | .cast s t a => .cast s t (spanning a)
  | .seq a b => .seq (spanning a) (spanning b)
  | .ite c a b => .ite (spanning c) (spanning a) (spanning b)
  | .loop a b => .loop (spanning a) (spanning b)
  | .scope x n k b => .scope x n k (spanning b)
  | .set x a => .set x (spanning a)
  | .ret a => .ret (spanning a)
  | c => c
def spanned (P : Program) : Program := { P with funcs := P.funcs.map fun f => (f.1, { f.2 with body := spanning f.2.body }) }

end NistP.Small.Across
