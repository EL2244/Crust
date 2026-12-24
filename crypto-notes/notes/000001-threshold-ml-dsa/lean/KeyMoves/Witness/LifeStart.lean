import KeyMoves.Witness.Premises

/-! # The life of a key, on one table: the course and its first part

One course through two committees of four, each beside one named line. Each theorem says that all steps up to some point pass, and what is then read.

* `born_true`: set-up, birth and genesis pass. The points are true, and the premises of the claims on a resharing and on a set-up hold.
* `moved_ready`: the resharing passes, and two of three good lines store, as the claim on repairs asks.
* `mended_true`: the repair and a further set-up pass. The points are true, and the premise of the claim on the bare load holds. -/
namespace KeyMoves.Witness
open Finset Function Common

/-- Line 4 of each committee is named. -/
abbrev D₁ := design [4, 14]
abbrev K₀ := com 0 0 4
abbrev K₁ := com 0 1 4
/-- The first committee enters, makes a whole set-up and generates the key `(5, 7)` on it. The second committee takes genesis. -/
def born : Script T₀ (Record T₀ × Genesis T₀) := do
  enterAll D₁ K₀
  let z ← setUp D₁ K₀ .whole K₀.all K₀.all
  let G ← firstKey D₁ ⟨K₀, .whole, K₀.all, z.heard, z.list, false, [0, (3, 4)]⟩ 1 (5, 7)
  join D₁ K₁
  pure (z, G)
/-- The key moves from the lines 1, 2 and 4 to the lines 1, 2 and 4 of the second committee. -/
def moved : Script T₀ (Genesis T₀ × Sheet T₀) := do
  let (_, G) ← born
  pure (G, ← reshare D₁ table K₀ {1, 2, 4} G.kid K₁ {1, 2, 4} {1, 2} 1)
/-- Line 3 repairs its row, and the second committee makes a whole set-up. -/
def mended : Script T₀ (Genesis T₀ × ℕ × Record T₀) := do
  let (G, s) ← moved
  repair D₁ K₁ s 3 {1, 2}
  pure (G, name (.sheet s), ← setUp D₁ K₁ .whole K₁.all K₁.all)
/-- A bare and a padded load on this set-up, and a padded load on an own set-up of three lines, each with the reads of shift and pieces. -/
def loaded : Script T₀ (Genesis T₀ × ℕ × List (List ((F × F) × F × F))) := do
  let (G, R, z) ← mended
  let a ← pieces D₁ z (← bareLoad D₁ K₁ G R (z.su D₁) K₁.all)
  let b ← pieces D₁ z (← paddedLoad D₁ K₁ G R (z.su D₁) [1, 2, 3] K₁.all)
  let z' ← setUp D₁ K₁ .own {1, 2, 3} {1, 2, 3}
  pure (G, R, [a, b, ← pieces D₁ z' (← paddedLoad D₁ K₁ G R (z'.su D₁) [1, 2, 3] {1, 2, 3})])
/-- The second committee votes, and the first one hears three claims and erases. -/
def handOver (R : ℕ) : Script T₀ Unit := do
  each [some (K₁, K₁), none] (.grow K₀.setting)
  [1, 2, 3].forM fun p => do
    hearClaims p 2 K₁ [1, 2, 3]
    let _ ← pass (.erase p K₁ R {1, 2, 3})
def life : Script T₀ (Genesis T₀ × List (List ((F × F) × F × F)) × List (ℕ × F × F)) := do
  let (G, R, x) ← loaded
  handOver R
  refuse (.point 1 G.kid)
  pure (G, x, ← points K₁ R [1, 2, 3])

/-- The steps of the model in this design. -/
abbrev steps₁ := step D₁ (picks D₁)

/-- After genesis three places hold points of the key at degree 1. The set-up is admitted, and its member over the named line has a seed that is not known.
Both committees serve, and the premises on a resharing and on a set-up hold. This is one course on one table, and the key generation is the ideal step. -/
theorem born_true : ∃ r ∈ (do let y ← born; pure (y, ← points K₀ y.2.kid [1, 2, 3])).ends steps₁ table,
    let z := r.1.1.1; let G := r.1.1.2; let st := r.2.1
    Lie D₁ K₀ r.1.2 (5, 7) ∧ r.2.2 1 = (5, 7) ∧ K₀.bad D₁ = {4} ∧ Recorded st K₀ .whole {1, 2, 3} (K₀.all, z.su D₁) ∧
    (z.su D₁ ∈ st.past.admitted ∧ ∃ s ∈ st.past.accepted (z.su D₁) 1, ¬ st.Knows D₁ (s.node {4}) ∧ st.Knows D₁ (s.pair 4) ∧ ¬ st.Knows D₁ (s.pair 2)) ∧
    Move.Ready ⟨K₀, K₁, G.kid, 1, 0, {1, 2, 3}, {1, 2, 3}, K₀.all, K₁.all⟩ st ∧ Ready D₁ st K₁ .whole {1, 2, 3} K₁.all ∧
    (∀ L ∈ K₁.all.powerset, {1, 2, 3} ⊆ L → (D₁.forest K₁ .whole L).Fits D₁ L K₁ .whole) ∧ Faults D₁ st K₀.setting G := by decide +kernel
/-- After the resharing the lines 1 and 2 store the new sharing, and line 3 does not. The named dealer follows the steps, so this shows no cheater. -/
theorem moved_ready : ∃ r ∈ moved.ends steps₁ table, let R := name (.sheet r.1.2); let st := r.2.1
    Serving st K₁ {1, 2, 3} r.1.2.key ∧ ({1, 2, 3} : Finset ℕ).filter (Stores st K₁ R) = {1, 2} := by decide +kernel
/-- After the repair three places hold points of the key at degree 1, under a name that was claimed. They have admitted a whole set-up. This is one table,
and it gives no chance. -/
theorem mended_true : ∃ r ∈ (do let y ← mended; pure (y, ← points K₁ y.2.1 [1, 2, 3])).ends steps₁ table,
    let R := r.1.1.2.1; let z := r.1.1.2.2; let st := r.2.1
    Lie D₁ K₁ r.1.2 (5, 7) ∧ (K₁, 1, R, 1) ∈ (st.place 13).claims ∧ Serving st K₁ {1, 2, 3} 1 ∧
    ∀ j ∈ ({1, 2, 3} : Finset ℕ), Stores st K₁ R j ∧ ∃ s ∈ (st.place (K₁.owner j)).setups (z.su D₁), s.admitted = true ∧ s.kind = .whole := by
  simp only [mended, moved, born, setUp, toRoots, reshare, toEcho, keyRun, inviteAll_count]
  decide +kernel

end KeyMoves.Witness
