import Refine.MoulinUnaided.Proof.Program.Rounds
import Refine.MoulinUnaided.Proof.Program.Defs
import Block.Joined.Proof.Placing.Rule
/-! # The labels of each round, as the code's loops list them

The model sorts the labels of a round by their places. Here each round is written out as the code opens it. -/
noncomputable section
namespace Refine.MoulinBlock.Prog
open Classical _root_.Block.Joined _root_.Block.Joined.Layout _root_.MoulinUnaided.Box
export Refine.MoulinUnaided.Prog (setOf joinPairs cell)
export Refine.MoulinUnaided (slots)
export _root_.Block.Joined (Tn Coord)

/-- The ties to n masks in a row. -/
def ties (n : ℕ) (m : ℕ → Mask) : List Lab := (List.range n).map fun i => .tie (m i)
/-- One list for each number below n, in turn. -/
def each (n : ℕ) (f : ℕ → List Lab) : List Lab := (List.range n).flatMap f
/-- Attempt number a. -/
def tn (a : ℕ) : Tn := .ofNat 238 a
instance (r : RowId) : NeZero r.size := ⟨by cases r <;> simp [RowId.size]⟩
instance (n : NumId) : NeZero n.g := ⟨by cases n <;> simp [NumId.g]⟩
/-- Mask i of row r. -/
def maskAt (r : RowId) (i : ℕ) : Mask := .mask r (.ofNat _ i)

variable (k : Kind)
/-- The row that has a later place at v, with the number of that place in the row. -/
def laterAt (v : ℕ) : Option (Σ r : RowId, Fin r.size) :=
  if h : ∃ x : Σ r : RowId, Fin r.size, x.1.Uses k ∧ 0 < x.2.val ∧ k.c * x.2.val < x.1.size ∧ k.rowAt x.1 x.2 = v
  then some h.choose else none
/-- The later places of all rows, rising. -/
def later : List (Σ r : RowId, Fin r.size) := (List.range (16384 * k.stacks)).filterMap (laterAt k)
def links : List Lab := (later k).flatMap fun x => (List.finRange 3).map fun l => .tie (.key x.1 x.2 l)
/-- The copy at slot a of the twelve ciphertexts of copies. -/
def copyAt (a : ℕ) : Option (Fin 4 × Fin 12 × Fin 2816) :=
  if h : ∃ x : Fin 4 × Fin 12 × Fin 2816, (Mask.copy x.1 x.2.1 x.2.2).Uses k ∧
    16384 * (3 * x.1.val + x.2.2.val % 3) + (1363 * x.2.1.val + x.2.2.val / 3) = a
  then some h.choose else none
def copies : List (Fin 4 × Fin 12 × Fin 2816) := (List.range (16384 * 12)).filterMap (copyAt k)
/-- Masks first to first + 2 of each key row. -/
def keyTies (first : ℕ) : List Lab := ties (982 * 3) fun i => maskAt (.key (.ofNat _ (i / 3))) (first + i % 3)
def tagTies : List Lab := ties 2946 (maskAt .tag)
/-- The two sides of n twins, lane by lane. -/
def twinTies (n : ℕ) (τ : ℕ → Factors) : List Lab := ties (n * 2) fun i => if i % 2 = 0 then .left (τ (i / 2)) else .right (τ (i / 2))
/-- The blind of product t in round r of the comparison c. -/
def roundBlind (c : Cmp) (r t : ℕ) : Blind := .round c (.ofNat 5 r) (.ofNat 12 (t / 2)) (.ofNat 2 t)
/-- Round r of the comparisons cs. -/
def roundTies (cs : List Cmp) (r : ℕ) : List Lab := cs.flatMap fun c => ties (c.len r - 1) fun t => .blind (roundBlind c r t)
def joinTies (a : ℕ) (joins : List (ℕ × ℕ)) : List Lab := (List.finRange 2).flatMap fun c => joins.flatMap fun j =>
  (joinPairs j.1 j.2).map fun x => .tie (.blind (.join (tn a) c (setOf (x.1 ||| x.2))))
/-- The numbers and the comparisons of attempt a. -/
def numOf (a u : ℕ) : NumId := if u < 12 then .U (tn a) (.ofNat _ u) else .cand (.try (tn a) (.ofNat _ (u - 12)))
def cmpsOf (a : ℕ) : List Cmp := (List.finRange 13).map (.th (tn a)) ++ (List.finRange 2).map fun c => .good (.try (tn a) c)
def pairTies (n : NumId) : List Lab := ties n.g fun i => .blind (.pair n (.ofNat _ i))

/-- Round n of a block with the view V, where n counts as the model does, from 4. -/
def round (V : View) : ℕ → List Lab
  | 4 => links .block ++ keyTies 3 ++ tagTies ++ (copies .block).map (fun x => .tie (.copy x.1 x.2.1 x.2.2)) ++
      twinTies 670400 (fun l => .line (.ofNat _ l)) ++
      each 238 (fun a => ties 128 fun i => maskAt (.gate (tn a)) (3072 + i)) ++
      each 238 (fun a => ties 426 fun i => maskAt (.cover (tn a) (.ofNat _ (3 + i))) 0) ++
      each 238 fun a => each 14 fun u => pairTies (numOf a u)
  | 5 => keyTies 6 ++ ties 670208 (fun v => .sg (.ofNat _ v)) ++
      each 238 (fun a => roundTies (cmpsOf a) 0) ++ each 238 fun a => joinTies a [(96, 24), (6, 1)]
  | 6 => each 238 (fun a => ties 2816 (maskAt (.gate (tn a)))) ++
      each 238 (fun a => roundTies (cmpsOf a) 1) ++ each 238 fun a => joinTies a [(120, 7)]
  | 7 => each 238 (fun a => ties 256 fun i => maskAt (.gate (tn a)) (2816 + i)) ++
      each 238 fun a => roundTies (cmpsOf a) 2
  | 8 => each 238 fun a => roundTies (cmpsOf a) 3
  | 9 => each 238 fun a => roundTies (cmpsOf a) 4
  | 10 => each 238 fun a => [.good (.try (tn a) 0), .good (.try (tn a) 1)]
  | 11 => each 238 (fun a => if (V.taken (tn a)).isSome then ties 1 fun _ => maskAt (.gate (tn a)) 3200 else []) ++
      each 238 fun a => if (V.taken (tn a)).isSome then ties 120 (maskAt (.cell (tn a))) else []
  | _ => []
/-- The rounds before round n, and all rounds. -/
def before (V : View) (n : ℕ) : List Lab := (List.range' 4 (n - 4)).flatMap (round V)
def plan (V : View) : List Lab := before V (V.k.last + 1)

end Refine.MoulinBlock.Prog
