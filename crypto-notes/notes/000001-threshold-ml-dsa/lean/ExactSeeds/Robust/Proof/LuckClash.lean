import ExactSeeds.Robust.Proof.LuckDefs
import ExactSeeds.SlotRuns.Proof.LuckClash
/-! Digests rarely clash. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup.Luck
open Classical Finset Function Common Engine Relation
open SlotRuns.Proof.Setup (encard_cover)
open scoped ENNReal
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {T : X.Tb}

/-- The members of a short list. -/
theorem encard_list {α : Type} (l : List α) (p : Prop) {k : ℕ} (h : p → l.length ≤ k) : {g | p ∧ g ∈ l}.encard ≤ k := by
  by_cases q : p
  · have sub : {g | p ∧ g ∈ l} ⊆ l.toFinset := fun g k => mem_coe.2 (List.mem_toFinset.2 k.2)
    refine (Set.encard_le_encard sub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact (List.toFinset_card_le _).trans (h q)
  · simp [q]
/-- The digest that an answer gives is uniform. -/
theorem mean_gives (z : X.G.Hash) (S : Set X.G.Dg) :
    mean (X.G.uniform z) (fun y => ind (∃ d, gives z y = some d ∧ d ∈ S)) ≤ mean (unif X.G.Dg) fun d => ind (d ∈ S) := by
  cases z
  case name => exact mean_ind_mono _ fun y _ ⟨d, e, h⟩ => by cases e; exact h
  case audit | chain =>
    refine le_trans (mean_ind_mono (E' := fun y : X.G.Dg × X.G.Coins => y.1 ∈ S) _ fun y _ ⟨d, e, h⟩ => by cases e; exact h) ?_
    exact ((mean_unif_prod _).trans (by simp)).le
  all_goals exact mean_le _ fun _ _ => (ind_neg fun ⟨_, e, _⟩ => by cases e).le.trans zero_le
/-- The digests that a call of a chain or of a short list holds. -/
def holds : X.G.Hash → Set X.G.Dg
  | .chain _ g _ => {g}
  | .audit x => {g | x.length ≤ 5 ∧ g ∈ x.map (·.2)}
  | _ => ∅
theorem holds_le (z : X.G.Hash) : (holds z).encard ≤ (5 : ℕ) := by
  cases z
  case audit x => exact encard_list _ _ fun h => by simpa using h
  all_goals simp [holds]

theorem clash_call {c : ℕ} (h : Tab.size T + 1 ≤ c) (z : X.G.Hash) :
    mean (X.G.uniform z) (fun y => ind (X.ClashCall T z y)) ≤ (6 * c : ℕ) / Fintype.card X.G.Dg := by
  let S : Set X.G.Dg := ⋃ z' ∈ insert z (Tab.dom T), {g | ∃ y, T z' = some y ∧ gives z' y = some g} ∪ holds z'
  have size : S.encard ≤ (6 * c : ℕ) := by
    refine encard_cover ((Set.encard_insert_le _ _).trans h) _ fun z' => (Set.encard_union_le _ _).trans ?_
    refine (add_le_add (Set.encard_le_one_iff.2 ?_) (holds_le z')).trans (by norm_num)
    rintro _ _ ⟨y, e, k⟩ ⟨y', e', k'⟩
    rw [Option.some.inj (e.symm.trans e'), k'] at k
    exact (Option.some.inj k).symm
  refine le_trans (mean_ind_mono _ fun y _ ⟨d, e, k⟩ => ⟨d, e, ?_⟩) ((mean_gives z S).trans (mean_unif_set S _ size))
  simp only [S, Set.mem_iUnion]
  rcases k with ⟨z', y', e, q⟩ | ⟨r, e, q | q⟩ | ⟨x, l, q | q, k⟩
  · exact ⟨z', .inr (by simp [Tab.dom, e]), .inl ⟨y', e, q⟩⟩
  · exact ⟨_, .inr q, .inr rfl⟩
  · exact ⟨_, .inl q.symm, .inr rfl⟩
  · exact ⟨_, .inr q, .inr ⟨l, k⟩⟩
  · exact ⟨_, .inl q.symm, .inr ⟨l, k⟩⟩
/-- The digests of batches in a name within the caps. -/
def tags : X.G.Hash → Set X.G.Dg
  | .name x => {g | (x.attempts.length ≤ X.G.most ∧ x.gates.length ≤ X.G.most) ∧ g ∈ (x.attempts ++ x.gates).map (·.1)}
  | .audit x => {g | x.length ≤ 5 ∧ g ∈ x.map (·.1.1)}
  | _ => ∅
theorem tags_le (z : X.G.Hash) : (tags z).encard ≤ (2 * X.G.most + 5 : ℕ) := by
  cases z
  case name x => exact encard_list _ _ fun h => by rw [List.length_map, List.length_append]; omega
  case audit x => exact encard_list _ _ fun h => by rw [List.length_map]; omega
  all_goals simp [tags]
theorem clash_draw {c o : ℕ} (s : ∀ g, (m.offers g ≠ none ∨ ∃ b, m.digest b = some g) → m.shown g) (h : Tab.size T ≤ c)
    (h' : (used m).encard ≤ o) :
    mean (unif X.G.Dg) (fun g => ind (X.ClashDraw m T g)) ≤ (o + (2 * X.G.most + 5) * c : ℕ) / Fintype.card X.G.Dg := by
  let S : Set X.G.Dg := used m ∪ ⋃ z ∈ Tab.dom T, tags z
  have size : S.encard ≤ (o + (2 * X.G.most + 5) * c : ℕ) := by
    rw [Nat.cast_add]
    exact (Set.encard_union_le _ _).trans (add_le_add h' (encard_cover h _ tags_le))
  refine le_trans (mean_ind_mono _ fun g _ k => ?_) (mean_unif_set S _ size)
  rcases k with k | k | k | ⟨x, n, a, b, y, hy, e⟩ | ⟨x, l, n, k⟩
  exacts [.inl (s g (.inr k)), .inl (s g (.inl k)), .inl k,
    .inr (Set.mem_iUnion₂.2 ⟨.name x, n, ⟨a, b⟩, List.mem_map.2 ⟨y, hy, e⟩⟩), .inr (Set.mem_iUnion₂.2 ⟨.audit x, n, l, k⟩)]
end ExactSeeds.Robust.Proof.Setup.Luck
