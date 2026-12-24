import KeyMoves.Witness.LifeStart

/-! # The honest coordinator of a resharing, on one table

The courses run the code of the claims. Old line 4 is named and takes part.

* `rows_small`: on these rings the bounds of `NobodyFramed`, `NamesInRows` and `RowsCome` are small.
* `rows_pass`: the premise holds, and an honest run stores true points. `rows_liar`: a false share names its sender. -/
namespace KeyMoves.Witness
open Finset Function Common

instance (z : Move T₀) : Decidable (z.Linked D₁) := by unfold Move.Linked; infer_instance
/-- A dealer gives the key `(5, 7)` to the first committee, and the second one takes genesis. The listed places then lose the sharing. -/
def handed (lost : List Place) : Script T₀ ℕ := do
  enterAll D₁ K₀
  let G ← firstKey D₁ ⟨K₀, .whole, K₀.all, 0, [], true, [0, (3, 4)]⟩ 1 (5, 7)
  join D₁ K₁
  each lost (.lose · G.kid)
  pure G.kid
/-- Old line 4 follows the steps, but it adds `lie` to its vectors, and it may hold back its confirmations. New line 4 is silent. The memory counts the turns
and keeps the last values. Each value of line 4 lies on the line through those of the lines 1 and 2. Place 3 restarts in the turn `fault`. -/
def player (v : Invite T₀) (late : ℕ → Role → Bool) (lie : F) (confirms : Bool) (run : Option (Run T₀)) (fault : Option ℕ := none) :
    Cheats T₀ (ℕ × List (Val T₀)) :=
  let four (l : List (Val T₀)) : Val T₀ := l.getD 0 0 + (3 : F) • (l.getD 1 0 - l.getD 0 0)
  { acts x l := making (if fault = some x.1 then [.restart 3] else []) (.ret (x.1 + 1, l)), faults := fault.isSome
    late x := late x.1, disputes _ _ := some [], coins _ _ _ := none, tags x _ _ := confirms ∨ x.1 ≠ 13
    keys _ i := if i = old 4 then some ((4, 0), fun l => let ct : Ct T₀ := ⟨v.owner l, .own 0⟩; let h := halves D₁ (.own 0) v (4, 0) i l ct
      ⟨i, l, v.owner l, ct, h.1, h.2⟩) else none
    complaint _ _ := none, halves _ _ := none, parts _ _ _ := none, entries _ _ := none, signs _ _ := false, seals _ _ := none, early _ _ := none
    deals _ _ := run.map fun r => (.own 4, fun l => (val table do
      let x ← dealt D₁ rings (.own 4) 1 1 l; let p ← r.pads D₁ l (old 4) l x.1.length
      pure (List.zipWith (· + ·) x.1 p.1, x.2 + p.2)).getD ([], 0))
    checks x _ := some [(four x.2).1.2], vector x _ := some ((four x.2).1.1 + (lie, 0)) }
/-- What a course shows: both premises, the roles that are out, whether a name came, and the points that the new lines 1, 2 and 3 store under it. -/
structure Report where (ready linked : Bool) (out : Found) (named : Bool) (points : List (ℕ × F × F)) (rows : List ℕ) deriving DecidableEq
/-- One run with the good old lines `G` among the invited lines `I` and `I'`. The old lines `S` go on after round 1, where line 4 learns its pads. -/
def report (lost : List Place) (G I I' S : Finset ℕ) (late : ℕ → Role → Bool) (lie : F) (confirms : Bool) (fault : Option ℕ := none) : Option Report := do
  let (kid, s) ← (handed lost).ends steps₁ table
  let z : Move T₀ := ⟨K₀, K₁, kid, 1, 0, G, {1, 2, 3}, I, I'⟩; let v : Invite T₀ := .rows K₀ I kid K₁ I' 0
  let (y, _) ← tabVal table (talk D₁ (picks D₁) (player v late lie confirms none) v (fun j => j.index ∈ (if j.new then z.G' else G)) ((0, []), s))
  let (r, _, st, _) ← tabVal table (z.run D₁ (picks D₁) (player v late lie confirms (y.replay D₁ v (.rows S {1, 2, 3} 1 false) (old 4)) fault) ((0, []), s))
  pure ⟨z.Ready s.1, z.Linked D₁, r.1, r.2.isSome,
    [1, 2, 3].filterMap fun j => (r.2.bind fun R => (st.place (K₁.owner j)).rows.lookup R).map fun x => (j, x.point),
    [1, 2, 3].map fun j => (st.place (K₁.owner j)).rows.length⟩

/-- For up to `2 ^ 10` counted calls before the runs and in each turn, the bounds for one run and for the three runs that serve here lie under `2 ^ -30`. -/
theorem rows_small {q q' : ℕ} (h : q ≤ 2 ^ 10) (h' : q' ≤ 2 ^ 10) : K₀.f + K₁.f < 3 ∧
    (q + 13 * q' + 256 : ℝ) * 128 ^ 2 * (2 / 2305843009213693951) < 1 / 2 ^ 30 ∧
    (q + (3 : ℕ) * (13 * q' + 256) : ℝ) * 128 ^ 2 * (2 / 2305843009213693951) < 1 / 2 ^ 30 := by
  have : (q : ℝ) ≤ 2 ^ 10 := by exact_mod_cast h
  have : (q' : ℝ) ≤ 2 ^ 10 := by exact_mod_cast h'
  exact ⟨by decide, by linarith, by push_cast; linarith⟩
/-- On timely links the three good new places store points of the key at degree 1. -/
theorem rows_pass : ∃ r ∈ report [] {1, 2, 3} K₀.all K₁.all K₀.all (fun _ _ => false) 0 false,
    r.ready ∧ r.linked ∧ r.out = [(⟨true, 4⟩, false)] ∧ r.named ∧ Lie D₁ K₁ r.points (5, 7) := by decide +kernel
/-- The decoder identifies line 4, and nobody stores. This is one kind of lie. -/
theorem rows_liar : report [] {1, 2, 3} K₀.all K₁.all K₀.all (fun _ _ => false) 1 true =
    some ⟨true, true, [(⟨true, 4⟩, false), (old 4, true)], false, [], [0, 0, 0]⟩ := by decide +kernel

end KeyMoves.Witness
