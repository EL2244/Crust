import Glaze.Lasting.Copies.Witness.Core

/-! # One play of game L under all rules, at 17 of 25 -/

namespace Glaze.Lasting.Copies.Witness

/-- A set-up stores (moves 0 to 6). A pool starts, and a copy and a resumed process repeat its calls (7 to 26). Partner 5
guesses a digit rightly (27 to 31). A second pool has one process past its read and a copy before it, and a third pool waits
(32 to 40). Partner 5 guesses wrongly (41 to 44). The copy reads, the store is dropped, and the others move (45 to 49). -/
def honest : List Move :=
  [.start setup 0, .step 0, .take 0 [answer 0, 4], .step 0, .step 0, .step 0, .step 0,
   .start (pool 1) 0, .step 1, .step 1, .take 1 [1, 3], .copy 1,
   .step 1, .step 1, .step 1, .step 1, .step 2, .step 2, .step 2, .step 2,
   .resume ⟨2, pool 1, 0, [[1, 3]]⟩, .step 3, .step 3, .step 3, .step 3, .step 3, .step 3,
   .take 1 [guess 5 1699], .take 2 [guess 5 7], .step 1, .step 1, .step 1,
   .start (pool 1) 0, .step 4, .step 4, .take 4 [answer 1], .copy 4, .step 4, .start (pool 1) 0, .step 6, .step 6,
   .take 1 [guess 5 7], .step 1, .step 1, .step 1,
   .step 5, .drop, .step 4, .take 6 [answer 2], .step 6]

/-- The phase of process number `i`. -/
def phase {Mem File : Type} (s : State Mem File) (i : ℕ) : Option Phase := (s.procs[i]?).map Proc.phase

/-- A set-up sets the name. A copy and a resumed process show what the original showed, and a copy that holds an older value
ends at its take. -/
theorem repeats_shown :
    let G := setting false honest
    (G.state rules 7).log.name = some 1 ∧
    (out (G.event rules 9)).isSome ∧ out (G.event rules 22) = out (G.event rules 9) ∧
    G.event rules 15 = .showed ⟨2, pool 1, 0, [[1, 3]]⟩ 2 ⟨∅, 0, true⟩ ∧
    G.event rules 19 = G.event rules 15 ∧ G.event rules 26 = G.event rules 15 ∧
    phase (G.state rules 28) 2 = some (.ready false) ∧ phase (G.state rules 29) 2 = some .ended := by
  decide +kernel

/-- A copy from before the first call, and a copy from after the take of an answer. -/
def twins : List Move :=
  [.start (pool 0) 0, .copy 0, .step 0, .step 0, .step 1, .step 1, .take 0 [answer 1], .copy 0, .step 0, .step 0, .step 2, .step 2]

/-- Copies repeat the reply of the start, which reads coins, and an answer, which reads the nonce. -/
theorem twins_agree :
    let G := setting true twins
    let nonce := coins ⟨1, pool 0, 0, []⟩ 0 % 2 ^ 256
    out (G.event rules 3) = some ⟨∅, nonce ^ 2 / 2 ^ 256, true⟩ ∧ G.event rules 5 = G.event rules 3 ∧
    out (G.event rules 9) = some ⟨∅, nonce + 12345, false⟩ ∧ G.event rules 11 = G.event rules 9 ∧ 2 ^ 128 < nonce := by
  decide +kernel

/-- A right guess of a digit, which the play names, passes. A wrong one marks before it shows, and a later read with the marked signer is refused. -/
theorem failure_marks :
    let G := setting false honest
    out (G.event rules 31) = some ⟨∅, 0, true⟩ ∧ (G.state rules 43).log.marks = ∅ ∧
    G.event rules 43 = .passed ⟨2, pool 1, 0, [[guess 5 7], [guess 5 1699], [1, 3]]⟩ 4 {5} ∧
    (G.state rules 44).log.marks = {5} ∧ out (G.event rules 44) = some ⟨{5}, 0, false⟩ ∧
    phase (G.state rules 45) 5 = some (.ready false) ∧ phase (G.state rules 46) 5 = some .ended := by
  decide +kernel

/-- After the drop a reply whose read had passed still shows, and a pool that waited ends at its take. -/
theorem drop_ends :
    let G := setting false honest
    (G.state rules 47).log.name = none ∧
    out (G.event rules 47) = some ⟨∅, coins ⟨3, pool 1, 0, []⟩ 0 % 2 ^ 256 + 12345, false⟩ ∧
    phase (G.state rules 48) 6 = some (.ready false) ∧ phase (G.state rules 49) 6 = some .ended ∧ G.event rules 49 = .quiet := by
  decide +kernel

/-- Seven processes of game L give four plain processes, each of which takes each part once. -/
theorem plain_parts :
    let G := setting false honest
    (G.state rules 50).procs.length = 7 ∧
    ((List.range 6).map fun c => ((G.reduced rules 50).1.2.runs c).map Run.parts) =
      [none, some [0, 2], some [0, 1, 3, guess 5 1699, guess 5 7], some [0, answer 1], some [0], none] := by
  decide +kernel

end Glaze.Lasting.Copies.Witness
