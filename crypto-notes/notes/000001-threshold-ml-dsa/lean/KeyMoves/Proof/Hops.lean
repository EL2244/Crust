import KeyMoves.Proof.Keyed
import KeyMoves.Proof.Shift
import KeyMoves.Proof.SetupFacts

/-! # The events between the real and the ideal world -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} (D : Design T) (C : Picks T) (k : ℕ → T.V)

theorem states_history (t : Pos T → Val T) (xs : List (Act T)) :
    stateAfter (real D C k) {} t xs :: (history (real D C k) {} t xs).map (·.2) = states D C k t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [history, states, List.map_cons, ih]; rw [stateAfter_real]
/-- All points that were ever held under one name lie on one polynomial, and the simulator names its values. -/
def RowsTrue (tr : List (State T)) : Prop := ∀ (K : Com T) name g, ∃ F : T.A → T.V, Deg K.f F ∧ F 0 = k g ∧ ∀ s ∈ tr, ∀ p j, (s.place p).seat = some (K, j) →
  (∀ v, (s.place p).Holds name g v → v = F ((D.at p).pt j)) ∧
  ∀ G ∈ (s.place p).gen, G.key = g → ∀ row ∈ (s.place p).rows.lookup name, ∀ u ∈ C.plus K, namedPoints D C s K G row u = F ((D.at p).pt u)
/-- All rows that were ever stored under one name are rows of one symmetric polynomial, which the sheet and the honest hashes meet. -/
def CellsTrue (tr : List (State T)) : Prop := ∀ (K : Com T) (sh : Sheet T), ∃ M : T.A → T.A → Cell T, (∀ x y, M x y = M y x) ∧ (∀ x, Deg K.f (M x)) ∧
  ∀ s ∈ tr, ∀ p j, (s.place p).seat = some (K, j) → ∀ x ∈ (s.place p).rows.lookup (D.H (.sheet sh)), let R := D.at p
    (∀ y ∈ x.row, ∀ u, y.1 u = M (R.pt j) (R.pt u)) ∧ (∀ a b, sh.hat R a b = R.Comb sh.coin (M (R.pt a) (R.pt b))) ∧
    ∀ l ∈ sh.set \ K.bad D, ∀ u ∈ K.all.erase l, ∃ q, K.line l = some (q, q) ∧ sh.meets s l u (saltOf D q sh.rid K u) (M (R.pt l) (R.pt u)) = true
/-- The shift of each working key is the key less all pieces. -/
def LoadsTrue (t : Pos T → Val T) (tr : List (State T)) : Prop := ∀ s ∈ tr, ∀ p kid, ∀ w ∈ (s.place p).works kid, ∀ x ∈ (s.place p).setups w.su,
  ∀ G ∈ (s.place p).gen, w.shift + ((D.forest x.K x.kind x.L).members.map fun U =>
    (t (some (namedSeeds D s w.su x U), D.H (.seed w.su U w.use))).1.1).sum = k G.key

end KeyMoves
