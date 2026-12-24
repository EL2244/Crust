import Proof.Keccak.Routines.KeccakPermute1Avx2For1
import Proof.Keccak.Routines.KeccakPermute1Avx512For1
/-! # Known values, and faults that the checker rejects -/
namespace PQ.Keccak
open Isa Isa.Sym

/-- The first lane of Keccak-f[1600] of the zero state, and after a second permutation. -/
example : (oneResult false 17 1 []).head? = some 0xf1258f7940e1dde7 ∧ (oneResult true 21 2 []).head? = some 0x2d5c954df96ecb3c := by
  rw [Twin.real_eq]; decide +kernel

example : (seedResult 4 4 136 5 ((List.range 109).map (BitVec.ofNat 64))).take 8 = [101, 1, 101, 3, 102, 5, 102, 7] := by decide +kernel

def spoil : Stmt → Stmt
  | .op .xor a b c => .op .or a b c
  | .op .and a b c => .op .xor a b c
  | .op (.tern i) a b c => .op (.tern (i ^^^ 16)) a b c
  | .cat [s, t] => .cat [⟨s.src, s.lo - 1, s.len + 1⟩, ⟨t.src, 0, t.len - 1⟩]
  | s => .op .xor (s.atoms.headD (.c 0)) (.c 1) (.c 0)

/-- The statements on which a specified result depends. -/
def needed (f : Fn) (S : Summary) : List Nat :=
  let start := (f.outs.zip S.outs).filterMap fun | (.n i, v) => if v == .none then none else some i | _ => none
  (f.body.zipIdx.reverse.foldl (init := start.foldl (fun t i => t.set i ()) Trie.nil) fun t (s, i) =>
    if (t.get (f.nIn + i)).isSome then s.atoms.foldl (fun t a => match a with | .n j => t.set j () | _ => t) t else t)
  |> fun t => (List.range f.body.length).filter fun i => (t.get (f.nIn + i)).isSome

/-- A fault in every 13th of them is rejected, in every 26th also after a new search for hints. -/
def refuses (f : Fn) (S : Summary) (hs : List Hint) : Bool :=
  let T := tables ()
  check [] S f hs && ((needed f S).zipIdx.filter (·.2 % 13 == 0)).all fun (i, k) =>
    let g := { f with body := f.body.modify i spoil }
    !check [] S g hs && (k % 26 != 0 ||
      !check [] S g ((S.prog.foldl Search.push {}).walk T [] g S.ins).hints)

#guard refuses KeccakPermute1Avx2.piece.fn KeccakPermute1Avx2For1.pieces.summary KeccakPermute1Avx2For1.pieces.hints
#guard refuses KeccakPermute1Avx512.piece.fn KeccakPermute1Avx512For1.pieces.summary KeccakPermute1Avx512For1.pieces.hints

end PQ.Keccak
