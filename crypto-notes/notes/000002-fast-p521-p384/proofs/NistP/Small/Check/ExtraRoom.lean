import NistP.Small.Check.SeamLanes
/-! # Public tables that a call makes and reads itself, as functions with lanes (not trusted: Small/Extra/Room.lean) -/
namespace NistP.Small.Seam
open Isa NistP.Small.Inv

/-- A public table of 2^g entries from their x and n in turn -/
def spreadFn (L g canon : Nat) : Fn := wrapFn (2 * L * 2 ^ g) ((List.range (2 * 2 ^ g)).map fun r => ⟨canon, List.range' (L * r) L, L⟩)
def spreadLane (L cls g h : Nat) : Lane :=
  ⟨"table", (List.range (2 ^ g)).map fun e => .elem cls (List.range' (L * (2 * e + h)) L), [.data (1000 + 2 ^ g) (halfAt L g h) 0], []⟩

/-- From b on, for each g of gs: the table and the 15 references; canon and flip are numbers a and a + 1. -/
def roomAids (L a b : Nat) (gs : List Nat) : List Fn := gs.zipIdx.flatMap fun g =>
  let c := b + 16 * g.2 + 1
  spreadFn L g.1 a :: ((refs L c g.1).take 11 ++ (List.range 4).map fun q => signedFn L g.1 (16 * q) (c + 7 + q) (a + 1))
def roomLanes (L cls b : Nat) (gs : List Nat) : List (Nat × Nat × List Lane) := gs.zipIdx.flatMap fun g =>
  (b + 16 * g.2, 2 * L * 2 ^ g.1, [spreadLane L cls g.1 0, spreadLane L cls g.1 1]) :: [0, 1].flatMap fun h => (List.range 4).map fun q =>
    (b + 16 * g.2 + 4 + 8 * h + q, L, [scanLane L g.1 h (16 * q)])

def apartFn : Fn := ⟨36, (List.range 9).flatMap fun i => let k := 36 + 4 * i
  [.op .xor (.n i) (.n (9 + i)) (.c 0), .op .xor (.n (18 + i)) (.n (27 + i)) (.c 0), .op .or (.n k) (.n (k + 1)) (.c 0), .op .or (if i = 0 then .c 0 else .n (k - 1)) (.n (k + 2)) (.c 0)], [.n 71]⟩
def apartLane : Lane := ⟨"apart", (List.range 4).map fun k => .data 0 (List.range' (9 * k) 9), [.data 0 [0] 0], []⟩

end NistP.Small.Seam
