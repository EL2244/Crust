import MoulinTracked.Statement.Lines
/-! # Runs the definitions of MoulinTracked.Statement.Lines on fixed signs

It prints the test vectors in code/moulin/lines/vectors/lean.txt: sampled lines, entries of the mixer and coordinates of
the nonce, for both profiles and for a small one. A coordinate at full size takes 20 to 30 minutes of one core and 1.4 GB.

    lake build +MoulinTracked.Statement.Lines && lake env lean --run run/Lines.lean -/
open MoulinTracked.Lines

/-- A fixed bit for each tag and number. -/
def bit (tag x : ℕ) : Bool := ((x * 2654435761 + tag * 40503) % 2147483647) ^ 2 % 2147483647 % 2 = 1

def shown (P : Profile) : P.Public := fun l k => bit 1 (100 * l + k)
def secret (P : Profile) : P.Secret :=
  (fun p => bit 2 (1000000 * p.1 + 1000 * p.2.1 + p.2.2), fun l => bit 3 l, fun l => bit 4 l, fun l => bit 5 l)

/-- 7 directions modulo 29, with three kinds of lines and a gap of 43 lines. -/
abbrev small : Profile where
  q := 29
  length := 12
  lines := 5844
  skip := (3321, 43)
  runs l := if l < 2723 then [(3, 2), (5, 6)] else if l < 3023 then [(1, 1), (0, 1), (7, 5), (2, 1)]
    else [(4, 4), (9, 2), (6, 2)]
  own := 6
  attempts := 2
  q_ne := by decide
  fits := by decide

def words {α : Type} [ToString α] (xs : List α) : String := " ".intercalate (xs.map toString)

def sample (name : String) (P : Profile) (lines : List ℕ) (entries : List (ℕ × ℕ)) : IO Unit := do
  let levels := List.finRange P.length
  for n in lines do
    if h : n < P.lines then
      let l : P.Line := ⟨n, h⟩
      IO.println s!"{name} points {n} = {words (levels.map fun k => s!"{(P.point l k).2.1},{(P.point l k).2.2}")}"
      IO.println s!"{name} weights {n} = {words ((levels.drop 4).map fun k => P.weight l k)}"
      IO.println s!"{name} reads {n} = {words (levels.map fun k => Profile.read (shown P) (secret P) l k)}"
      IO.println s!"{name} value {n} = {Profile.value (shown P) (secret P) l}"
  for (i, j) in entries do
    if h : i < P.lines ∧ j < P.lines then IO.println s!"{name} mixer {i} {j} = {P.mixer ⟨i, h.1⟩ ⟨j, h.2⟩}"

/-- Coordinate `k` of the first or second part of the nonce of attempt `j`, each on a thread of its own. -/
def coordinates (name : String) (P : Profile) (places : List (ℕ × ℕ × ℕ)) : List (Task String) :=
  places.map fun (j, part, k) => Task.spawn fun _ =>
    if h : j < P.attempts then
      let x := Profile.nonce (shown P) (secret P) ⟨j, h⟩
      s!"{name} nonce {j} {part} {k} = {if part = 1 then x.1 (.ofNat _ k) else x.2 (.ofNat _ k)}"
    else ""

def main : IO Unit := do
  let first := [0, 1, 2, 255, 256, 504, 505, 777, 1000, 1279].map fun k => (1, k)
  let second := [0, 1, 2, 255, 256, 700, 1234, 1442, 1534, 1535].map fun k => (2, k)
  let tasks := coordinates "18" p18 [(0, 1, 1), (119, 1, 700), (237, 2, 1535)] ++
    coordinates "35" p35 [(0, 1, 1), (120, 2, 3), (239, 2, 1535)] ++
    coordinates "7" small ([0, 1].flatMap fun j => (first ++ second).map fun p => (j, p))
  IO.println "# Made by lean/run/Lines.lean from the definitions of the theorem. The first number of a name is the count of directions."
  sample "18" p18 [0, 187245, 409738, 409739, 422511, 422512, 445896, 445897, 446905, 446906, 670207, 670399]
    [(0, 0), (0, 5), (5, 0), (1, 2), (2, 1), (1, 3), (7, 670399), (670399, 7), (670207, 12345), (32768, 32769)]
  sample "35" p35 [0, 97605, 405740, 405741, 407344, 407345, 424666, 424667, 555555, 675839]
    [(0, 0), (0, 5), (5, 0), (1, 2), (2, 1), (1, 3), (7, 675839), (675839, 7), (675839, 12345), (32768, 32769)]
  sample "7" small [0, 2522, 2523, 2722, 2723, 3022, 3023, 3320, 3321, 5843]
    [(0, 0), (0, 5), (5, 0), (1, 2), (2, 1), (1, 3), (7, 5843), (5843, 7)]
  for t in tasks do IO.println t.get
