import ExactSeeds.SlotRuns.Proof.LuckDefs
/-! Digests rarely clash. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (Joined Going reqOf)
open Protocol (partsOf)
open scoped ENNReal
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {T : X.Tb}

/-- A set that a map from the points of the table covers, with at most `k` elements for each point. -/
theorem encard_cover {Z Y : Type} {S : Set Z} {c k : ℕ} (h : S.encard ≤ c) (f : Z → Set Y) (hf : ∀ z, (f z).encard ≤ k) :
    (⋃ z ∈ S, f z).encard ≤ (k * c : ℕ) := by
  have fin : S.Finite := Set.finite_of_encard_le_coe h
  induction S, fin using Set.Finite.induction_on generalizing c with
  | empty => simp
  | insert n _ ih =>
    rw [Set.encard_insert_of_notMem n] at h
    obtain _ | c := c
    · simp at h
    rw [Set.biUnion_insert, Nat.mul_succ, add_comm, Nat.cast_add]
    refine (Set.encard_union_le _ _).trans (add_le_add (hf _) (ih ?_))
    rwa [Nat.cast_succ, ENat.add_le_add_iff_right ENat.one_ne_top] at h
/-- The digest that an answer gives is uniform. -/
theorem mean_gives (z : X.G.Hash) (F : X.G.Dg → ℝ≥0∞) : mean (X.G.uniform z) (fun y => F (gives z y)) = mean (unif X.G.Dg) F := by
  cases z
  · rfl
  · exact (mean_unif_prod _).trans (by simp [gives])
/-- The digest that a call of the chain holds. -/
def holds : X.G.Hash → Set X.G.Dg | .chain _ g _ => {g} | .name _ => ∅
theorem holds_le (z : X.G.Hash) : (holds z).encard ≤ (1 : ℕ) := by cases z <;> simp [holds]

theorem clash_call {c : ℕ} (h : Tab.size T + 1 ≤ c) (z : X.G.Hash) :
    mean (X.G.uniform z) (fun y => ind (X.ClashCall T z y)) ≤ (2 * c : ℕ) / Fintype.card X.G.Dg := by
  let S : Set X.G.Dg := ⋃ z' ∈ insert z (Tab.dom T), {g | ∃ y, T z' = some y ∧ gives z' y = g} ∪ holds z'
  have size : S.encard ≤ (2 * c : ℕ) := by
    refine encard_cover ((Set.encard_insert_le _ _).trans h) _ fun z' => (Set.encard_union_le _ _).trans ?_
    refine (add_le_add (Set.encard_le_one_iff.2 ?_) (holds_le z')).trans (by norm_num)
    rintro _ _ ⟨y, e, rfl⟩ ⟨y', e', rfl⟩
    rw [Option.some.inj (e.symm.trans e')]
  refine le_trans (mean_ind_mono _ fun y _ k => ?_) ((mean_gives z fun g => ind (g ∈ S)).le.trans (mean_unif_set S _ size))
  simp only [S, Set.mem_iUnion]
  rcases k with ⟨z', y', e, q⟩ | ⟨r, e, q | q⟩
  · exact ⟨z', .inr (by simp [Tab.dom, e]), .inl ⟨y', e, q⟩⟩
  · exact ⟨_, .inr q, .inr rfl⟩
  · refine ⟨z, .inl rfl, .inr ?_⟩
    generalize gives z y = g at q
    subst q
    rfl
/-- The digests in a name within the caps. -/
def tags : X.G.Hash → Set X.G.Dg
  | .name x => {g | x.attempts.length ≤ X.G.most ∧ x.gates.length ≤ X.G.most ∧ ∃ y ∈ x.attempts ++ x.gates, y.1 = g}
  | .chain .. => ∅
theorem tags_le (z : X.G.Hash) : (tags z).encard ≤ (2 * X.G.most : ℕ) := by
  rcases z with x | _
  · by_cases l : x.attempts.length ≤ X.G.most ∧ x.gates.length ≤ X.G.most
    · have sub : tags (X := X) (.name x) ⊆ ((x.attempts ++ x.gates).map Prod.fst).toFinset := by
        rintro g ⟨-, -, y, hy, rfl⟩
        exact mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hy))
      refine (Set.encard_le_encard sub).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      refine (List.toFinset_card_le _).trans ?_
      rw [List.length_map, List.length_append]
      omega
    · rw [show tags (X := X) (.name x) = ∅ from Set.eq_empty_of_forall_notMem fun g k => l ⟨k.1, k.2.1⟩]
      simp
  · simp [tags]
theorem clash_draw {c o : ℕ} (h : Tab.size T ≤ c) (h' : (used m).encard ≤ o) :
    mean (unif X.G.Dg) (fun g => ind (X.ClashDraw m T g)) ≤ (o + 2 * X.G.most * c : ℕ) / Fintype.card X.G.Dg := by
  let S : Set X.G.Dg := used m ∪ ⋃ z ∈ Tab.dom T, tags z
  have size : S.encard ≤ (o + 2 * X.G.most * c : ℕ) := by
    rw [Nat.cast_add]
    exact (Set.encard_union_le _ _).trans (add_le_add h' (encard_cover h _ tags_le))
  refine le_trans (mean_ind_mono _ fun g _ k => ?_) (mean_unif_set S _ size)
  rcases k with k | k | ⟨x, n, k⟩
  exacts [.inl (.inl k), .inl (.inr k), .inr (Set.mem_iUnion₂.2 ⟨.name x, n, k⟩)]
end ExactSeeds.SlotRuns.Proof.Setup
