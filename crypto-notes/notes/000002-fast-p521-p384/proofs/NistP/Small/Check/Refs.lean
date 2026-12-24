import Isa.IR
/-! # REDUCE and CHECK as x86-64 computes them, for a modulus in nine words (proved in Small/Words/Refs.lean) -/
namespace NistP.Small
open Isa

def wordsOf (m : Nat) : List W := (List.range 9).map fun i => .ofNat 64 (m / 2 ^ (64 * i))

def reduceRef (m : List W) : Fn :=
  ⟨9, (List.range 9).flatMap (fun i => [Op.sbb, .borrow 64].map fun o => .op o (.n i) (.c (m.getD i 0)) (if i = 0 then .c 0 else .n (8 + 2 * i))) ++
    (List.range 9).map (fun i => .op .mux (.n 26) (.n i) (.n (9 + 2 * i))), (List.range 9).map fun i => .n (27 + i)⟩

def checkRef (m : List W) : Fn :=
  let o (a b : Nat) : Stmt := .op .or (.n a) (.n b) (.c 0)
  ⟨10, (List.range 9).map (fun i => .op (.borrow 64) (.n (1 + i)) (.c (m.getD i 0)) (if i = 0 then .c 0 else .n (9 + i))) ++
    [.op .sbb (.c 0) (.c 0) (.n 18), o 1 9, o 3 20, o 5 21, o 7 22, o 2 4, o 6 24, o 8 25, o 23 26, .op .mux (.n 27) (.n 19) (.c 0), .op .and (.n 0) (.n 28) (.c 0)], [.n 29]⟩

/-- f, then g k times. -/
def thenFn (nIn f g : Nat) : Nat → Fn
  | 0 => ⟨nIn, [.app f ((List.range nIn).map .n) 9], (List.range' nIn 9).map .n⟩
  | k + 1 => let h := thenFn nIn f g k; ⟨nIn, h.body ++ [.app g h.outs 9], (List.range' (nIn + 9 * (k + 1)) 9).map .n⟩

/-- f with w results, then g with k. -/
def joinFn (nIn w k f g : Nat) : Fn := ⟨nIn, [.app f ((List.range nIn).map .n) w, .app g ((List.range' nIn w).map .n) k], (List.range' (nIn + w) k).map .n⟩

end NistP.Small
