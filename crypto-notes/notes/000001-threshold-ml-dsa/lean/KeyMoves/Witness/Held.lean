import KeyMoves.Witness.LifeStart
import KeyMoves.Statement.Signer

/-! # Working keys are held, faults need a sharing, and forests may have parents

* `held_first`, `held_loaded`: `Working.Held` is met at all honest lines, so each call of the signer that names no corrupt line is open in the joined game.
* `lose_counts`, `lose_refused`: a lost sharing makes a line unsound, and a fault that loses nothing is refused.
* `forest_fits`: a forest with parents passes the tests of a whole set-up.

These are single courses on one table. No course signs in the joined game, and none runs on a forest with parents. -/
namespace KeyMoves.Witness
open Finset Function Common

/-- `Working.Held`, with the place named. -/
def HeldAt {T : Sorts} (D : Design T) (w : Working T) (st : State T) (g j p : ℕ) : Prop := w.K.line j = some (p, p) ∧ let x := st.place p
  x.seat = some (w.K, j) ∧ w.kind ≠ .pairs ∧ (∃ s ∈ x.setups w.su, s.admitted = true ∧ s.kind = w.kind ∧ s.L = w.L) ∧ ∃ G ∈ x.gen, G.key = g ∧
    ((∃ y ∈ x.works w.kid, y.su = w.su) ∨ w.kid = G.kid ∧ w.kid = D.H (.first g w.su) ∧ (x.rows.lookup w.kid).isSome)
instance {T : Sorts} (D : Design T) (w st g j p) : Decidable (HeldAt D w st g j p) := by unfold HeldAt; infer_instance

/-- After genesis the three honest lines hold the first key. -/
theorem held_first : ∃ r ∈ born.ends steps₁ table, ∀ j ∈ [1, 2, 3], Working.Held D₁ ⟨K₀, .whole, K₀.all, r.1.1.su D₁, r.1.2.kid⟩ r.2.1 1 j := by
  have : ∃ r ∈ born.ends steps₁ table, ∀ j ∈ [1, 2, 3], HeldAt D₁ ⟨K₀, .whole, K₀.all, r.1.1.su D₁, r.1.2.kid⟩ r.2.1 1 j j := by decide +kernel
  exact this.imp fun _ h => ⟨h.1, fun j hj => ⟨j, h.2 j hj⟩⟩
/-- A resharing, a repair, a set-up, a bare load and a padded load, with the set-up and the names of both working keys. -/
def twoLoads : Script T₀ (ℕ × List ℕ) := do
  let (G, R, z) ← mended
  pure (z.su D₁, [← bareLoad D₁ K₁ G R (z.su D₁) K₁.all, ← paddedLoad D₁ K₁ G R (z.su D₁) [1, 2, 3] K₁.all])
/-- The three honest lines of the second committee hold both loaded keys. -/
theorem held_loaded : ∃ r ∈ twoLoads.ends steps₁ table, r.1.2.length = 2 ∧
    ∀ j ∈ [1, 2, 3], ∀ kid ∈ r.1.2, Working.Held D₁ ⟨K₁, .whole, K₁.all, r.1.1, kid⟩ r.2.1 1 j := by
  have : ∃ r ∈ twoLoads.ends steps₁ table, r.1.2.length = 2 ∧
    ∀ j ∈ [1, 2, 3], ∀ kid ∈ r.1.2, HeldAt D₁ ⟨K₁, .whole, K₁.all, r.1.1, kid⟩ r.2.1 1 j (10 + j) := by
    simp only [twoLoads, mended, moved, born, setUp, toRoots, reshare, toEcho, keyRun, inviteAll_count]
    decide +kernel
  exact this.imp fun _ h => ⟨h.1, h.2.1, fun j hj kid hk => ⟨_, h.2.2 j hj kid hk⟩⟩

/-- Place 1 loses the first key. With the named line two lines are not sound, and the premise of `NotLost` fails. -/
theorem lose_counts : ∃ r ∈ (do let y ← born; let _ ← pass (.lose 1 y.2.kid); pure y.2).ends steps₁ table,
    ¬ Sound D₁ r.2.1 K₀ 1 ∧ ¬ Faults D₁ r.2.1 K₀.setting r.1 := by decide +kernel
/-- A place cannot lose a name that it does not hold, and after erasure it cannot lose the first key. The premise of `NotLost` still holds. -/
theorem lose_refused : ∃ r ∈ (do
      let (G, s) ← moved
      repair D₁ K₁ s 3 {1, 2}
      refuse (.lose 1 0)
      handOver (name (.sheet s))
      refuse (.lose 1 G.kid)
      pure G).ends steps₁ table, (r.2.1.place 1).gone = true ∧ Faults D₁ r.2.1 K₀.setting r.1 := by decide +kernel

/-- Two tops, each with two members below it. -/
def forest : Layout := ⟨{{1}, {2}, {3}, {4}}, 1, [{1, 2}, {3, 4}, {1}, {2}, {3}, {4}],
  fun W => if W = {1} ∨ W = {2} then some {1, 2} else if W = {3} ∨ W = {4} then some {3, 4} else none, fun W => rising (K₀.all \ W), fun _ _ => false⟩
/-- The forest passes all tests among four lines. No course here runs on it. -/
theorem forest_fits : forest.Fits D₁ K₀.all K₀ .whole := by decide +kernel

end KeyMoves.Witness
