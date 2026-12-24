import KeyMoves.Witness.Premises

/-! # More courses on one table

* `to_itself_true`: a committee reshares to itself beside a named line, and the new points are true.
* `to_seven_true`: the key moves from four to seven lines beside two named lines, with a repair from a place that has itself repaired.
* `on_pairs_true`: a large group of five makes a set-up on pairs and a key, and moves it. `wide_ok` gives the premises for this design.
* `quarrel_runs`: a dispute, opened coins, a complaint and a disclosure, with a live run as `RunKeys` asks.

These are single courses, and they prove no claim for other courses. -/
namespace KeyMoves.Witness
open Finset Function Common

namespace More
abbrev K := com 0 0 4
abbrev A := com 0 1 7
/-- Line 4 of the first committee is named, and so are the lines 6 and 7 of the second one, which has seven lines. -/
abbrev D := design [4, 16, 17]
def dealt (D : Design T₀) (K : Com T₀) (kind : Kind) : Script T₀ (Genesis T₀) := do
  enterAll D K
  firstKey D ⟨K, kind, K.all, 0, [], true, [0, (3, 4)]⟩ 1 (5, 7)
/-- The committee reshares to itself. Each honest place runs under an old and a new number. -/
def toItself : Script T₀ (List (ℕ × F × F)) := do
  let G ← dealt D K .whole
  points K (name (.sheet (← reshare D table K K.all G.kid K K.all K.all 1))) [1, 2, 3]
/-- The key moves from four to seven lines. Three lines store. Line 5 was not invited and repairs, and line 4 repairs from line 5 among others. -/
def toSeven : Script T₀ (List (ℕ × F × F)) := do
  let G ← dealt D K .whole
  join D A
  let s ← reshare D table K {1, 2, 4} G.kid A {1, 2, 3, 4, 6} {1, 2, 3} 1
  repair D A s 5 {1, 2, 3}
  repair D A s 4 {1, 2, 5}
  points A (name (.sheet s)) [1, 2, 3, 4, 5]
/-- The same design for large groups, which have no seeds. -/
abbrev wide : Design T₀ := { design [5] with home := fun p => (⟨0, true⟩, p / 10) }
def big (e : ℕ) : Com T₀ := { com 0 e 5 with setting := ⟨0, true⟩ }
/-- Five lines make a set-up on pairs and a key on it. The key moves to five other lines. -/
def onPairs : Script T₀ (List (ℕ × F × F)) := do
  enterAll wide (big 0)
  let z ← setUp wide (big 0) .pairs (big 0).all (big 0).all
  let G ← firstKey wide ⟨big 0, .pairs, (big 0).all, z.heard, z.list, false, [0, (3, 4)]⟩ 1 (5, 7)
  join wide (big 1)
  points (big 1) (name (.sheet (← reshare wide table (big 0) {1, 2, 3, 5} G.kid (big 1) {1, 2, 3, 4} {1, 2, 3, 4} 1))) [1, 2, 3, 4]
/-- The named line 4 sends a false leaf to place 1 and disputes the leaf of place 2. Both refuse a task with line 4, and all take the task without it.
Then place 1 complains, and place 2 discloses. -/
def quarrel : Script T₀ (State T₀) := do
  let v : Invite T₀ := .setup K .whole K.all
  enterAll D K
  let list ← inviteAll D v; let st ← look
  let _ ← pass (.openCoins 2 0 (old 4))
  each [1, 2, 3] fun p => .hear p 0 list fun s => let x := leafTo D st v list p (old p) s; if p = 1 ∧ s = old 4 then { x with half := .own 9 } else x
  refuse (.takeTask 1 0 (.setup K .whole K.all)); refuse (.takeTask 2 0 (.setup K .whole K.all))
  each [1, 2, 3] fun p => .takeTask p 0 (.setup K .whole {1, 2, 3})
  each [1, 2, 3] fun p => .send p 0
  let st ← look
  each [.complain 1 0 (old 2), .disclose 2 0] id
  pure st
end More
open More

/-- The design for large groups meets the premises, on the same small rings. -/
theorem wide_ok : wide.Ok (2 / 2305843009213693951) (2 / 2305843009213693951) (1 / 2305843009213693951) := ⟨name_inj, fun _ => rings_ok⟩
/-- Three places hold points of the key at degree 1, on one table. -/
theorem to_itself_true : ∃ r ∈ toItself.ends (model.beside [4, 16, 17]) table, Lie D K r.1 (5, 7) := by decide +kernel
/-- Five places hold points of the key at degree 2, on one table. The first key comes from a dealer. -/
theorem to_seven_true : ∃ r ∈ toSeven.ends (model.beside [4, 16, 17]) table, A.f = 2 ∧ A.bad D = {6, 7} ∧ Lie D A r.1 (5, 7) := by decide +kernel
/-- Four places hold points of the key at degree 1, on one table. No load follows, since this kind has no seeds. -/
theorem on_pairs_true : ∃ r ∈ onPairs.ends (step wide (picks wide)) table, Lie wide (big 1) r.1 (5, 7) := by decide +kernel
/-- After Send the run of place 3 is alive, it hears a tag from line 1, and its key toward line 1 is not known. At the end the coins of place 2 toward
line 4, one tag key and two halves have been shown, and two places have left the run. No coordinator judges these messages here. -/
theorem quarrel_runs : ∃ r ∈ quarrel.ends (model.beside [4, 16, 17]) table,
    (∃ x ∈ (r.1.place 3).runs 0, x.step = 3 ∧ ¬ r.1.Knows D (x.key D (old 1)) ∧ ∃ w ∈ r.1.logs.wraps, x.Hears D r.1 2 (old 1) (.part w)) ∧
    r.2.1.logs.shown.length = 4 ∧ r.2.1.Knows D (.kept 2 K 4 0) ∧ r.2.1.past.opened.length = 2 := by decide +kernel

end KeyMoves.Witness
