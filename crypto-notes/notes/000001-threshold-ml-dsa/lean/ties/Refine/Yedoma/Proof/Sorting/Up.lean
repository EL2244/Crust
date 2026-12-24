import Refine.Yedoma.Proof.Sorting.Counts
import Refine.Yedoma.Proof.Sorting.Places
/-! # Step 2: the counts of nodes, from the blocks up -/
namespace Refine.Yedoma.Proof.Sorting
open Finset yedoma
open _root_.ExactSeeds.Sorter (Row conv prefixes node)
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {n k r d L : ℕ} {leaf : ℕ → ℕ → Row} {s : Shape}

theorem prefixes_congr {cap cap' : ℕ → ℕ} {x x' : ℕ → Row} : ∀ k, (∀ j < k, cap j = cap' j ∧ x j = x' j) →
    prefixes cap x k = prefixes cap' x' k
  | 0, _ => rfl
  | k + 1, h => by rw [prefixes, prefixes, prefixes_congr k fun j hj => h j (by omega), (h k (by omega)).1, (h k (by omega)).2]

/-- c holds the counts of the nodes of level i under child r of the root, for n parts whose blocks have the counts leaf. -/
def Nodes (V : Reading σ W S) (u : V.World) (s : Shape) (n r : ℕ) (leaf : ℕ → ℕ → Row) (i : ℕ) (c : Counts W) : Prop :=
  Ok V u c ∧ c.outer = width s i * n ∧ c.len = s.caps[i]! + 1 ∧ c.stride ≤ 6 ∧ (V.Agrees u → ∀ a < n, ∀ v < width s i,
    rowAt V c (pos (fansFrom s i) v * n + a) = node (leaf a) (lowerLevels s i) (r * width s i + v))
/-- l holds the prefixes of the children of the nodes of level j + 1. -/
def Level (V : Reading σ W S) (u : V.World) (s : Shape) (n r : ℕ) (leaf : ℕ → ℕ → Row) (j : ℕ) (l : List (Counts W)) : Prop :=
  l.length = s.fans[j]! ∧ ∀ i (h : i < l.length), Ok V u l[i] ∧ l[i].outer = width s (j + 1) * n ∧
    (V.Agrees u → ∀ a < n, ∀ v < width s (j + 1), rowAt V l[i] (pos (fansFrom s (j + 1)) v * n + a) =
      prefixes (fun _ => s.caps[j + 1]!) (fun k => node (leaf a) (lowerLevels s j) (s.fans[j]! * (r * width s (j + 1) + v) + k)) (i + 1))
theorem Nodes.later {i c t} (h : Nodes V u s n r leaf i c) (l : V.Later k t u u') : Nodes V u' s n r leaf i c :=
  ⟨h.1.later l, h.2.1, h.2.2.1, h.2.2.2.1, fun a => h.2.2.2.2 (l.agrees a)⟩
theorem Level.later {i c t} (h : Level V u s n r leaf i c) (l : V.Later k t u u') : Level V u' s n r leaf i c :=
  ⟨h.1, fun i hi => ⟨(h.2 i hi).1.later l, (h.2 i hi).2.1, fun a => (h.2 i hi).2.2 (l.agrees a)⟩⟩

theorem pos_lane {kind : profile.Kind} {i v a : ℕ} (hi : i ≤ (shape kind).levels) (ha : a < n) :
    pos (fansFrom (shape kind) i) v * n + a < width (shape kind) i * n := lane_lt (pos_lt _ _ (width_facts kind i hi).1) ha
/-- The lane of child k of node v. -/
theorem pos_child {kind : profile.Kind} {i v a k : ℕ} (hi : i < (shape kind).levels) (hk : k < (shape kind).fans[i]!) :
    pos (fansFrom (shape kind) i) ((shape kind).fans[i]! * v + k) * n + a =
      k * (width (shape kind) (i + 1) * n) + (pos (fansFrom (shape kind) (i + 1)) v * n + a) := by
  rw [fansFrom_cons kind i hi, pos_cons _ _ hk, width]; ring

theorem upward_holds (hC : Units G V L) {kind : profile.Kind} {c : Counts W} (h : Nodes V u (shape kind) n r leaf 0 c)
    (hd : 1152 * n ≤ d * unit L) : V.Gives (d * width (shape kind) 0 + 6) u (G.upward (shape kind) c) fun x u' => x.1.length = (shape kind).levels ∧
      (∀ j (h : j < x.1.length), Level V u' (shape kind) n r leaf j x.1[j]) ∧ Nodes V u' (shape kind) n r leaf (shape kind).levels x.2 := by
  unfold Gates.upward
  refine ((hC.foldlM' (fun i (x : List (List (Counts W)) × Counts W) u' => x.1.length = i ∧
      (∀ j (h : j < x.1.length), Level V u' (shape kind) n r leaf j x.1[j]) ∧ Nodes V u' (shape kind) n r leaf i x.2)
      (fun i => ((shape kind).fans[i]! - 1) * (d * width (shape kind) (i + 1) + 1)) ⟨rfl, by simp, h⟩ ?_).more
      (by rw [List.length_range]; exact levels_price kind d)).imp fun x u' _ h => by simpa using h
  rintro i hi ⟨ls, c⟩ u' - ⟨len, old, c1, c2, c3, c4, c5⟩
  simp only [List.length_range] at hi
  simp only [List.getElem_range] at *
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := level_facts kind i hi
  generalize hm : (shape kind).fans[i]! = m at *
  have hw := width_cons kind hi
  have ch (k) (hk : k < m) := c1.child (m := m) (i := k) (O := width (shape kind) (i + 1) * n) (by rw [c2, hw, hm]; ring) hk
    (by have := Nat.mul_le_mul c4 f2; omega)
  have rep (k) (hk : k < m) : (List.replicate m (shape kind).caps[i + 1]!)[k]! = (shape kind).caps[i + 1]! := by simp [hk]
  refine hC.bind (prefixes_holds hC (c := (shape kind).caps[i]!) (O := width (shape kind) (i + 1) * n)
    (R := fun o k => rowAt V c (k * (width (shape kind) (i + 1) * n) + o)) (by simp; omega) ?_ ?_ ?_ ?_ (priced hd _)) (by simp) ?_
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact ⟨(ch k (by simpa using hk)).1, (ch k (by simpa using hk)).2.1, c3⟩
  · intro _ o _ k hk
    simpa using (ch k (by simpa using hk)).2.2 o
  · rw [rep 0 (by omega)]; exact f3
  · intro k h0 hk
    simp only [List.length_map, List.length_range] at hk
    rw [rep k hk, rep (k - 1) (by omega)]
    split_ifs <;> omega
  rintro out u'' hl' ⟨o1, o2⟩
  simp only [List.length_map, List.length_range] at o1
  have lev : Level V u'' (shape kind) n r leaf i out := by
    refine ⟨by rw [o1, hm], fun k hk => ⟨(o2 k hk).1, (o2 k hk).2.1, fun ag a ha v hv => ?_⟩⟩
    rw [(o2 k hk).2.2.2.2 ag _ (pos_lane hi ha)]
    refine prefixes_congr _ fun j hj => ⟨rep j (by omega), ?_⟩
    have hj : j < (shape kind).fans[i]! := by omega
    rw [← pos_child hi hj, c5 (hl'.agrees ag) a ha _ (by rw [hw, Nat.mul_comm _ v, Nat.mul_comm _ (width _ _)]; exact lane_lt hv hj), hw]
    congr 1; ring
  refine hC.bind (k₁ := 0) (hC.entry (by omega)) (by omega) ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, -⟩ := o2 (m - 1) (by omega)
  refine hC.pure ⟨by simp [len], fun j hj => ?_, e1, e2, ?_, by rw [e3 (by omega)]; omega, fun ag a ha v hv => ?_⟩
  · by_cases hj' : j < ls.length
    · rw [List.getElem_append_left hj']; exact (old j hj').later hl'
    · obtain rfl : j = i := by simp at hj; omega
      rw [List.getElem_append_right (by omega)]
      simpa [len] using lev
  · rw [e4, if_neg (by omega), rep _ (by omega)]
  · rw [(lev.2 (m - 1) (by omega)).2.2 ag a ha v hv, lowerLevels, node, hm, show m - 1 + 1 = m by omega]
end Refine.Yedoma.Proof.Sorting
