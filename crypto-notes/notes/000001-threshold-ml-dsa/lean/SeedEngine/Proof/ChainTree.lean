import SeedEngine.Statement.Link
import SeedEngine.Proof.ChainTable

/-! # The tree under hashed coins

The state of a transcript is the claimed value after the parts so far. A step frees a false product with chance at most
`2 / |K|`. -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common Hashing
open scoped ENNReal

namespace Chain
variable {Name Dg Str K : Type}

theorem after_congr [CommRing K] (c₀ : K) {part part' : ℕ → K × K} {z z' : ℕ → K} {j : ℕ}
    (h : ∀ i < j, part i = part' i ∧ z i = z' i) : Stage.after c₀ part z j = Stage.after c₀ part' z' j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Stage.after, ih fun i hi => h i (by omega), (h j (by omega)).1, (h j (by omega)).2]

section Ring
variable [CommRing K] (L : Listing Name Dg Str K) (x : Name) (g : Dg)

/-- The parts that a transcript holds. -/
def partsOf (t : List (Str × K)) : ℕ → K × K := fun i => L.mask x g i + (t[i]?.map fun r => L.read r.1).getD 0
/-- The coins that a transcript holds. -/
def coinsOf (t : List (Str × K)) : ℕ → K := fun i => (t[i]?.map Prod.snd).getD 0
/-- The state after `i` parts of a transcript. -/
def stage (t : List (Str × K)) (i : ℕ) : Stage K := Stage.after (L.first x g) (partsOf L x g t) (coinsOf t) i

/-- The own claims of the first `j` parts hold, and the claimed value after them is true. -/
def Holding (t : List (Str × K)) (j : ℕ) : Prop :=
  (∀ i < j, (stage L x g t i).Ends → (partsOf L x g t i).1 * (partsOf L x g t i).2 = (stage L x g t i).c) ∧
    (stage L x g t j).c = (stage L x g t j).truth (L.leaves x g) L.depth

/-- The product is false, the own claims so far hold, and the claimed value is true. -/
def FreeTree (t : List (Str × K)) : Prop :=
  ∏ y : List.Vector Bool L.depth, L.leaves x g y.toList ≠ L.first x g ∧ Holding L x g t (min t.length (parts L.depth))

theorem partsOf_append (t t' : List (Str × K)) {i : ℕ} (h : i < t.length) : partsOf L x g (t ++ t') i = partsOf L x g t i := by
  simp only [partsOf, List.getElem?_append_left h]

theorem stage_append (t t' : List (Str × K)) {i : ℕ} (h : i ≤ t.length) : stage L x g (t ++ t') i = stage L x g t i :=
  after_congr _ fun k hk => ⟨partsOf_append L x g t t' (by omega), by simp only [coinsOf, List.getElem?_append_left (hk.trans_le h)]⟩

theorem holding_append (t t' : List (Str × K)) {j : ℕ} (h : j ≤ t.length) : Holding L x g (t ++ t') j ↔ Holding L x g t j := by
  unfold Holding
  rw [stage_append L x g t t' h]
  refine and_congr_left' (forall₂_congr fun i hi => ?_)
  rw [stage_append L x g t t' (by omega), partsOf_append L x g t t' (by omega)]

theorem stage_snoc (t : List (Str × K)) (e : Str) (z : K) :
    stage L x g (t ++ [(e, z)]) (t.length + 1) = (stage L x g t t.length).step (L.mask x g t.length + L.read e) z := by
  have := stage_append L x g t [(e, z)] le_rfl
  unfold stage at this ⊢
  rw [Stage.after, this]
  simp [partsOf, coinsOf]

variable [CharP K 2]

theorem not_freeTree_nil (hS : TreeShape) : ¬ FreeTree L x g [] := fun h => by
  have := (hS K (L.leaves x g) L.depth (L.first x g) 0 (partsOf L x g []) 0 (coinsOf ([] : List (Str × K)))).2.2.2.1
  have k := h.2.2
  rw [List.length_nil, Nat.zero_min] at k
  exact h.1 (this.symm.trans k.symm)

theorem freeTree_of_fooled (hS : TreeShape) {t} (h : L.Fooled x g t) : FreeTree L x g t := by
  obtain ⟨len, ne, own, last⟩ := h
  have := (hS K (L.leaves x g) L.depth (L.first x g) 0 (partsOf L x g t) 0 (coinsOf t)).2.2.1.1
  refine ⟨ne, ?_⟩
  rw [len, min_self]
  refine ⟨own, ?_⟩
  rw [Stage.truth, if_neg (by rw [stage, this]; exact lt_irrefl _)]
  exact last
end Ring

theorem rounds_freeTree [Field K] [CharP K 2] [Fintype K] (L : Listing Name Dg Str K) (hS : TreeShape) (hT : TreeSound) :
    Rounds (fun x g t => ¬ FreeTree L x g t) (2 / Fintype.card K) := by
  intro x g t e h
  simp only [not_not]
  by_cases lt : t.length < parts L.depth
  · have shape := (hS K (L.leaves x g) L.depth (L.first x g) 0 (partsOf L x g t) 0 (coinsOf t)).2.1 _ lt
    by_cases ex : ∃ z, FreeTree L x g (t ++ [(e, z)])
    · obtain ⟨z₀, ne, own, -⟩ := ex
      have len : ∀ z, min (t ++ [(e, z)]).length (parts L.depth) = t.length + 1 := fun z => by simp; omega
      rw [len] at own
      refine le_trans (mean_ind_mono _ fun z _ k => ?_) (hT K (L.leaves x g) L.depth (stage L x g t t.length)
        (L.mask x g t.length + L.read e) shape.1 shape.2 (fun k => h ⟨ne, ?_⟩) fun k => ?_)
      · have := k.2.2
        rwa [len, stage_snoc] at this
      · rw [min_eq_left lt.le]
        refine ⟨fun i hi => ?_, k⟩
        have := own i (by omega)
        rwa [stage_append L x g _ _ hi.le, partsOf_append L x g _ _ hi] at this
      · have := own t.length (by omega)
        rw [stage_append L x g _ _ le_rfl] at this
        simpa [partsOf] using this k
    · exact mean_le _ fun z _ => (ind_neg fun k => ex ⟨z, k⟩).le.trans zero_le
  · refine mean_le _ fun z _ => (ind_neg fun k => h ⟨k.1, ?_⟩).le.trans zero_le
    have := k.2
    rw [min_eq_right (by simp; omega), holding_append L x g _ _ (not_lt.1 lt)] at this
    rwa [min_eq_right (not_lt.1 lt)]
end Chain

theorem treeHashed_of (hS : TreeShape) (hT : TreeSound) : TreeHashed := fun _ _ _ _ _ _ _ _ _ L P Q hQ =>
  (Chain.hashed_of_le (fun x g => Chain.not_freeTree_nil L x g hS) (Chain.rounds_freeTree L hS hT)
    (fun x g _ h k => h (Chain.freeTree_of_fooled L x g hS k)) P Q hQ).trans
    (add_le_add (le_of_eq (by rw [mul_div_assoc', mul_comm])) (Chain.sq_le _ _))

end SeedEngine.Proof
