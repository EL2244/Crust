import NistP.Small.Check.Inverse
import NistP.Cert.Inv.NeonDefs
/-! # INVERT with updates that lag by one group (inner batch of divsteps): the functions that tie its parts (proved in Small/Words/LagInverse.lean) -/
namespace NistP.Small.Lag
open Isa NistP.Small.Inv

/-- The state: 36 words of limbs, the waiting matrix, minus the counter, and the low limbs of f and 4g after the update to come. -/
def startFn (start : Nat) : Fn := ⟨9, [.app start (nodes 0 9) 36, .cat [⟨.n 9, 0, 32⟩], .cat [⟨.c 0, 0, 2⟩, ⟨.n 9, 32, 32⟩]], nodes 9 36 ++ [k (2 ^ 30), k 0, k 0, k (2 ^ 30), k 0, .n 45, .n 46]⟩
def groups (passes : Nat) : Nat := (9 * passes + 8) / 4
/-- Thirty steps: the first, then those numbered from s on by their number modulo 6 -/
def stepsFn (first s : Nat) : Fn := ⟨4, Cert.Inv.Neon.chained 4 (first :: (List.range' 1 29).map (s + · % 6)) 4 (nodes 0 4), nodes 120 4⟩
def passFn (opens steps update next close : Nat) : Fn :=
  ⟨43, [.app opens [.n 41, .n 42] 3, .app steps [.n 41, .n 42, .n 40, .n 45] 4, .app update (nodes 36 4 ++ nodes 0 36) 39, .app next [.n 43, .n 44, .n 52] 2,
    .app close [.n 46, .n 47, .n 43, .n 44, .n 89, .n 90] 6], nodes 50 36 ++ nodes 91 4 ++ [.n 48, .n 95, .n 96]⟩
def tailFn (sign last leave reduce : Nat) : Fn :=
  ⟨43, [.app sign [.n 0] 1, .app last (.n 43 :: nodes 0 36) 38, .app leave (nodes 44 36) 9, .app reduce (nodes 82 9) 9], nodes 91 9⟩
def inverseFn (start passes tail : Nat) : Fn := ⟨9, [.app start (nodes 0 9) 43, .app passes (nodes 9 43) 43, .app tail (nodes 52 43) 9], nodes 95 9⟩
/-- Not zero unless g is zero -/
def testFn : Fn := ⟨43, o .or (.n 0) (.n 2) :: (List.range 16).map (fun i => o .or (.n (43 + i)) (.n (4 + 2 * i))) ++ [.cat [⟨.n 59, 32, 32⟩], o .eqz (.n 60) (.c 0), o .ltu (.n 61) (.c 1)], [.n 62]⟩

/-- On the way in, limbs lie in memory under the alternating-bit mask. -/
def veil (b : Bool) : W := if b then 0x5555555555555555 else 0
/-- The same, half by half. -/
def halvesFn : Fn := ⟨1, [.cat [⟨.n 0, 0, 32⟩], o .xor (.n 1) (k 0x55555555), .cat [⟨.n 0, 32, 32⟩], o .xor (.n 3) (k 0x55555555), .cat [⟨.n 2, 0, 32⟩, ⟨.n 4, 0, 32⟩]], [.n 5]⟩
/-- An argument: which input, whether it is flipped, and whether by the function halves. -/
def argument (halves : Nat) (x : Nat × Bool × Bool) : Stmt := if x.2.2 then .app halves [.n x.1] 1 else o .xor (.n x.1) (.c (veil x.2.1))
/-- f on arguments from n words, with the results of b flipped. -/
def veiled (halves f n k : Nat) (l : List (Nat × Bool × Bool)) (b : Nat → Bool) : Fn :=
  ⟨n, l.map (argument halves) ++ .app f (nodes n l.length) k :: ((List.range k).map fun i => (n + l.length + i, b i, false)).map (argument halves), nodes (n + l.length + k) k⟩
def inputs (n : Nat) (a : Nat → Bool) (h := false) : List (Nat × Bool × Bool) := (List.range n).map fun i => (i, a i, h)
def afterFn (g f n k : Nat) : Fn := ⟨9, [.app f (nodes 0 9) n, .app g (nodes 9 n) k], nodes (9 + n) k⟩

end NistP.Small.Lag
