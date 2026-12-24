import MoulinUnaided.Proof.Placing.Rule
/-! # The labels of each round, as the code's loops list them

The model sorts the labels of a round by their places. Here each round is written out as the code opens it. -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Classical _root_.MoulinUnaided.Layout _root_.MoulinUnaided.Box

/-- The ties to n masks in a row. -/
def ties (n : ℕ) (m : ℕ → Mask) : List Lab := (List.range n).map fun i => .tie (m i)
/-- One list for each number below n, in turn. -/
def each (n : ℕ) (f : ℕ → List Lab) : List Lab := (List.range n).flatMap f
/-- Attempt number a, trit number i, and the set of bits that a number writes. -/
def tn (a : ℕ) : Tn := (.ofNat 8 (a / 4), .ofNat 4 a)
def tritAt (i : ℕ) : Trit :=
  (if i % 2816 < 1280 then .inl (.ofNat _ (i % 2816)) else .inr (.ofNat _ (i % 2816 - 1280)), .ofNat 2 (i / 2816))
def setOf (x : ℕ) : Finset (Fin 7) := {e | x.testBit e}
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
/-- The copy at slot a of the three ciphertexts of copies. -/
def copyAt (a : ℕ) : Option (Fin 12 × Fin 2816) :=
  if h : ∃ x : Fin 12 × Fin 2816, (Mask.copy x.1 x.2).Uses k ∧ 16384 * (x.2.val % 3) + (1363 * x.1.val + x.2.val / 3) = a
  then some h.choose else none
def copies : List (Fin 12 × Fin 2816) := (List.range (16384 * 3)).filterMap (copyAt k)
/-- Masks first to first + 2 of each key row. -/
def keyTies (first : ℕ) : List Lab := ties (982 * 3) fun i => maskAt (.key (.ofNat _ (i / 3))) (first + i % 3)
def tagTies : List Lab := ties 2946 (maskAt .tag)
def convTies : List Lab := ties (7 * 1280) fun i => maskAt (.tie (.ofNat _ (i / 1280))) (i % 1280)
def sums : List Lab := [.Y 0, .Y 1, .Y 2, .Y 3, .Y 4, .Y 5]
/-- The two sides of n twins, lane by lane. -/
def twinTies (n : ℕ) (τ : ℕ → Factors) : List Lab := ties (n * 2) fun i => if i % 2 = 0 then .left (τ (i / 2)) else .right (τ (i / 2))
/-- The blind of product t in round r of the comparison c. -/
def roundBlind (c : Cmp) (r t : ℕ) : Blind := .round c (.ofNat 5 r) (.ofNat 12 (t / 2)) (.ofNat 2 t)
/-- Round r of the comparisons cs. -/
def roundTies (cs : List Cmp) (r : ℕ) : List Lab := cs.flatMap fun c => ties (c.len r - 1) fun t => .blind (roundBlind c r t)
/-- The pairs of nonempty subsets of two sets of bits. -/
def joinPairs (left right : ℕ) : List (ℕ × ℕ) := ((List.range (128 * 128)).map fun xy => (xy / 128, xy % 128)).filter
  fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 &&& left = x.1 ∧ x.2 &&& right = x.2
def joinTies (a : ℕ) (joins : List (ℕ × ℕ)) : List Lab := (List.finRange 2).flatMap fun c => joins.flatMap fun j =>
  (joinPairs j.1 j.2).map fun x => .tie (.blind (.join (tn a) c (setOf (x.1 ||| x.2))))
/-- The numbers and the comparisons of attempt a, and of key generation. -/
def numOf (a u : ℕ) : NumId := if u < 12 then .U (tn a) (.ofNat _ u) else .cand (.try (tn a) (.ofNat _ (u - 12)))
def cmpsOf (a : ℕ) : List Cmp := (List.finRange 13).map (.th (tn a)) ++ (List.finRange 2).map fun c => .good (.try (tn a) c)
def keyRanges : List Cmp := (List.finRange 6).map fun c => .good (.key c)
def keyCaps : List Cmp := [.cap 0 0, .cap 0 1, .cap 1 0, .cap 1 1]
def pairTies (n : NumId) : List Lab := ties n.g fun i => .blind (.pair n (.ofNat _ i))

/-- Round n of a batch of nb blocks, where n counts as the model does, from 4. -/
def batchRound (nb : ℕ) (V : View) : ℕ → List Lab
  | 4 => links (.batch nb) ++ keyTies 3 ++ tagTies ++ (copies (.batch nb)).map (fun x => .tie (.copy x.1 x.2)) ++
      each nb (fun b => twinTies 11264 fun g => .lc (.ofNat _ b) (.ofNat _ g)) ++
      each (4 * nb) (fun a => ties 128 fun i => maskAt (.gate (tn a)) (3072 + i)) ++
      each (4 * nb) (fun a => ties 426 fun i => maskAt (.cover (tn a) (.ofNat _ (3 + i))) 0) ++
      each (4 * nb) fun a => each 14 fun u => pairTies (numOf a u)
  | 5 => keyTies 6 ++ each nb (fun b => ties 11264 fun g => .sg (.ofNat _ b) (.ofNat _ g)) ++
      each (4 * nb) (fun a => roundTies (cmpsOf a) 0) ++ each (4 * nb) fun a => joinTies a [(96, 24), (6, 1)]
  | 6 => each (4 * nb) (fun a => ties 2816 (maskAt (.gate (tn a)))) ++
      each (4 * nb) (fun a => roundTies (cmpsOf a) 1) ++ each (4 * nb) fun a => joinTies a [(120, 7)]
  | 7 => each (4 * nb) (fun a => ties 256 fun i => maskAt (.gate (tn a)) (2816 + i)) ++
      each (4 * nb) fun a => roundTies (cmpsOf a) 2
  | 8 => each (4 * nb) fun a => roundTies (cmpsOf a) 3
  | 9 => each (4 * nb) fun a => roundTies (cmpsOf a) 4
  | 10 => each (4 * nb) fun a => [.good (.try (tn a) 0), .good (.try (tn a) 1)]
  | 11 => each (4 * nb) (fun a => if (V.taken (tn a)).isSome then ties 1 fun _ => maskAt (.gate (tn a)) 3200 else []) ++
      each (4 * nb) fun a => if (V.taken (tn a)).isSome then ties 120 (maskAt (.cell (tn a))) else []
  | _ => []
def keygenRound : ℕ → List Lab
  | 4 => sums ++ links .keygen ++ ties 5632 (fun i => .tw (tritAt i)) ++ each 6 fun c => pairTies (.cand (.key (.ofNat _ c)))
  | 5 => (List.range 5632).map (fun i => .cube (tritAt i)) ++ roundTies keyRanges 0
  | 6 => convTies ++ ties (512 * 8) (fun i => maskAt (.tz (.ofNat _ (i / 8 / 2), .ofNat _ (i / 8))) (i % 8)) ++
      twinTies 1408 (fun t => .gm (.ofNat _ (t / 128)) (.ofNat _ t)) ++ roundTies keyRanges 1
  | 7 => tagTies ++ ties 127 (fun i => .blind (.gram (.ofNat _ i))) ++ roundTies keyRanges 2
  | 8 => roundTies keyRanges 3
  | 9 => roundTies keyRanges 4
  | 10 => (List.finRange 6).map fun c => .good (.key c)
  | 11 => [.o 0, .o 1]
  | 12 => roundTies keyCaps 0
  | 13 => roundTies keyCaps 1
  | 14 => roundTies keyCaps 2
  | 15 => roundTies keyCaps 3
  | 16 => roundTies keyCaps 4
  | 17 => (List.finRange 5895).map (fun i => .Δ (spotAt i)) ++ ties 2 (maskAt .bits)
  | _ => []
def reshareRound : ℕ → List Lab
  | 4 => sums ++ links .reshare ++ convTies ++ keyTies 3 ++ tagTies
  | 5 => keyTies 6
  | _ => []
/-- Round n of the run with the view V. -/
def round (V : View) (n : ℕ) : List Lab := match V.k with
  | .batch nb => batchRound nb V n | .keygen => keygenRound n | .reshare => reshareRound n
/-- The rounds before round n, and all rounds. -/
def before (V : View) (n : ℕ) : List Lab := (List.range' 4 (n - 4)).flatMap (round V)
def plan (V : View) : List Lab := before V (V.k.last + 1)

end Refine.MoulinUnaided.Prog
