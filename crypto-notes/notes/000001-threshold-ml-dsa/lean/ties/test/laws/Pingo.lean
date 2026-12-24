import Refine.Pingo.Statement.Steering
/-! Pingo FOLDER: evaluates the model on the records that code/glaze/shared/tests/laws.rs writes. A line of pairs.txt holds two words and the two
values that the crate gives for them. A file matrix-N.txt holds the 257 mirrors of a rotation and then its matrix. -/
open Pingo.Squares Refine.Glaze
abbrev Row := Vector ℤ 257

/-- Vectors.column on stored rows: E holds the w_t and S their squared norms. -/
def column (T : Vectors) (E : Vector Row 257) (S : Row) (j : Fin 257) (l : List (Fin 257)) : Row :=
  l.foldr (fun t y => if t ≤ j then let a := (2 ^ 21 * ∑ k : Fin 257, E[t][k] * y[k]).tdiv S[t]
    .ofFn fun i => y[i] - (a * E[t][i] + 524288) / 1048576 else y) (.ofFn fun i => if i = j then -T.sign j * 2 ^ 40 else 0)
def matrix (T : Vectors) : Vector Row 257 :=
  let E : Vector Row 257 := .ofFn fun t => .ofFn (T.eighth t)
  let S : Row := .ofFn fun t => ∑ k : Fin 257, E[t][k] ^ 2
  .ofFn fun j => (column T E S j (List.finRange 257)).map fun y => (y + 2 ^ 15) / 2 ^ 16
theorem column_eq {T : Vectors} {E : Vector Row 257} {S : Row} (hE : ∀ t k : Fin 257, E[t][k] = T.eighth t k)
    (hS : ∀ t : Fin 257, S[t] = ∑ k, T.eighth t k ^ 2) (j : Fin 257) (l : List (Fin 257)) (i : Fin 257) : (column T E S j l)[i] =
      l.foldr (fun t y => if t ≤ j then T.reflect t y else y) (fun i => if i = j then -T.sign j * 2 ^ 40 else 0) i := by
  induction l generalizing i with
  | nil => exact Vector.getElem_ofFn _
  | cons t l ih =>
    unfold column at ih ⊢
    rw [List.foldr_cons, List.foldr_cons]
    split
    · refine (Vector.getElem_ofFn _).trans ?_
      rw [Vectors.reflect, hS, hE, ih, Finset.sum_congr rfl fun k _ => by rw [hE, ih]]
      norm_num
    · exact ih i
theorem matrix_eq (T : Vectors) (i j : Fin 257) : (matrix T)[j][i] = T.matrix i j := by
  have get {α} (f : Fin 257 → α) (i : Fin 257) : (Vector.ofFn f)[i] = f i := Vector.getElem_ofFn _
  rw [matrix, get, Fin.getElem_fin, Vector.getElem_map, ← Fin.getElem_fin, column_eq (fun t k => by rw [get, get]) fun t => by simp only [get]]
  rfl

/-- The size of the first entry of a vector, from that of its mirror and the squares of the other entries. -/
def first (v rest : ℤ) : ℤ := Id.run do
  let mut (low, high) := (0, v)
  while low < high do
    let x := (low + high) / 2
    if x + (isqrt (4 * (x ^ 2 + rest)) + 1) / 2 < v then low := x + 1 else high := x
  return low
def numbers (line : String) : Array ℤ := (line.splitOn " ").toArray.map String.toInt!

def main (args : List String) : IO UInt32 := do
  let pairs := (← IO.FS.lines (args[0]! ++ "/pairs.txt")).map numbers
  let differs (p : Array ℤ) : Bool :=
    let g := Rotation.box p[0]!.toNat p[1]!.toNat
    (roundedUp g.1 20, roundedUp g.2 20) ≠ (p[2]!, p[3]!)
  let mut bad := pairs.countP differs
  IO.println s!"pairs: {pairs.size}, differ: {bad}"
  for file in args.tail do
    let lines := (← IO.FS.lines (args[0]! ++ "/" ++ file)).map numbers
    let x := (lines.extract 0 257).map fun v => v.set! 0 (v[0]!.sign * first |v[0]!| ((v.map (· ^ 2)).sum - v[0]! ^ 2))
    let T : Vectors := ⟨fun t i => (x[t.val]!)[i.val - t.val]!⟩
    let mirrors := decide (∀ t i : Fin 257, t ≤ i → (lines[t.val]!)[i.val - t.val]! = T.mirror t i)
    let long := decide (∀ t : Fin 257, (257 - t.val : ℤ) * 2 ^ 56 ≤ 4 * T.square t) && decide (∑ t, T.square t < 37600 * 2 ^ 56)
    let M := matrix T
    let differ := (List.finRange 257).foldl (fun n i => n + (List.finRange 257).countP fun j => M[j][i] ≠ (lines[257]!)[257 * i.val + j.val]!) 0
    IO.println s!"{file}: mirrors {mirrors}, long and not void {long}, entries that differ: {differ}"
    bad := bad + differ + (if mirrors && long then 0 else 1)
  return if bad = 0 ∧ 10000 < pairs.size then 0 else 1
