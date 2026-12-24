import SeedEngine.Statement.Turned
import SeedEngine.Proof.LinkTree

/-! # The tree with the low bit first

One layer in this order is the last layer of a tree in the order of `proofs/seed-engine.md`, with the last bit of each name moved to the front.
So both claims on a step carry over. -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common Stage LinkTree
open scoped ENNReal

namespace Turn
variable {K : Type} [CommRing K]

/-- The product of the `2^h` leaves below the node `x`, where a child has its bit in front. -/
def under (V : List Bool → K) : ℕ → List Bool → K
  | 0, x => V x
  | h + 1, x => under V h (false :: x) * under V h (true :: x)

/-- The table with the last bit of a name moved to the front. -/
def rot (W : List Bool → K) (x : List Bool) : K := W (x.getLastD false :: x.dropLast)

omit [CommRing K] in
theorem rot_snoc (W : List Bool → K) (x : List Bool) (b : Bool) : rot W (x ++ [b]) = W (b :: x) := by simp [rot]

theorem extend_rot (W : List Bool → K) (s : List K) (z : K) : extend (s ++ [z]) (rot W) = extend (z :: s) W := by
  simp only [extend_append, extend, rot_snoc, LinkTree.extend_add, LinkTree.extend_mul]

theorem under_succ (V : List Bool → K) (h : ℕ) (x : List Bool) :
    under V (h + 1) x = under (fun y => V (false :: y) * V (true :: y)) h x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [under, ih, ih, under]

theorem under_eq_prod (V : List Bool → K) (h : ℕ) (x : List Bool) :
    under V h x = ∏ y : List.Vector Bool h, V (y.toList ++ x) := by
  induction h generalizing V with
  | zero => simp [under]
  | succ h ih =>
    rw [under_succ, ih, ← (uncons h).prod_comp, Fintype.prod_prod_type, Fintype.prod_bool, prod_mul_distrib, mul_comm]
    simp [uncons]

/-- The leaves of the tree in the order of `proofs/seed-engine.md` whose last layer is the layer of the state. -/
def layer (V : List Bool → K) (d : ℕ) (t : Stage K) : List Bool → K := rot (under V (d - t.u.length - 1))

/-- The value that `c` should have. -/
def value (V : List Bool → K) (d : ℕ) (t : Stage K) : K :=
  if t.u.length < d then t.truth (layer V d t) (t.u.length + 1) else extend t.u V

variable [CharP K 2] {V : List Bool → K} {d : ℕ} {t : Stage K}

theorem value_start (u : List K) (c : K) (h : u.length ≤ d) : value V d ⟨u, [], c⟩ = extend u (under V (d - u.length)) := by
  unfold value
  split_ifs with h'
  · obtain ⟨m, hm⟩ : ∃ m, d - u.length = m + 1 := ⟨d - u.length - 1, by simp only at h'; omega⟩
    rw [truth_start _ _ _ _ (Nat.le_succ _)]
    simp only [layer, hm, Nat.add_sub_cancel, Nat.succ_eq_add_one, Nat.add_sub_cancel_left]
    exact congrArg _ (funext fun x => by simp only [below, rot_snoc, under])
  · obtain rfl : d = u.length := by simp only at h'; omega
    simp only [Nat.sub_self]; rfl

omit [CharP K 2] in
theorem turn_c (p : K × K) (z : K) : (t.turn p z).c = (t.step p z).c := by
  unfold turn; split_ifs with e
  · rw [step_ends e]
  · rfl

theorem value_turn (hu : t.u.length < d) (hs : t.s.length ≤ t.u.length) (p : K × K) (z : K) :
    value V d (t.turn p z) = (t.step p z).truth (layer V d t) (t.u.length + 1) := by
  unfold turn; split_ifs with e
  · have l := le_antisymm hs e
    rw [value_start _ _ (by simp; omega), step_ends e, truth, if_neg (by simp [l]), layer, extend_rot]
    simp only [List.length_cons, l, Nat.sub_sub]
  · simp only [step_inside e, value, if_pos hu, layer]

omit [CharP K 2] in
theorem turned_lengths (c₀ : K) (p : ℕ → K × K) (z : ℕ → K) (i : ℕ) :
    (turned c₀ p z i).u.length = (after c₀ p z i).u.length ∧ (turned c₀ p z i).s.length = (after c₀ p z i).s.length := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    have h : (turned c₀ p z i).Ends ↔ (after c₀ p z i).Ends := by simp only [Ends, ih.1, ih.2]
    by_cases e : (turned c₀ p z i).Ends
    · simp [turned, turn, after_succ, step_ends (h.1 e), e, ih.2]
    · simp [turned, turn, after_succ, step_inside e, step_inside (mt h.2 e), e, ih.1, ih.2]

omit [CharP K 2] in
theorem turned_inside (c₀ : K) (p : ℕ → K × K) (z : ℕ → K) {i : ℕ} (h : i < parts d) :
    (turned c₀ p z i).u.length < d ∧ (turned c₀ p z i).s.length ≤ (turned c₀ p z i).u.length := by
  rw [(turned_lengths c₀ p z i).1, (turned_lengths c₀ p z i).2]
  exact ⟨after_lt c₀ p z h, after_le c₀ p z i⟩

omit [CharP K 2] in
theorem value_last (c₀ : K) (p : ℕ → K × K) (z : ℕ → K) :
    value V d (turned c₀ p z (parts d)) = extend (turned c₀ p z (parts d)).u V := by
  rw [value, if_neg (by rw [(turned_lengths c₀ p z _).1, (after_last c₀ p z d).1]; exact lt_irrefl d)]

theorem value_zero (c : K) : value V d ⟨[], [], c⟩ = ∏ x : List.Vector Bool d, V x.toList := by
  rw [value_start [] c (Nat.zero_le _)]
  simp [extend, under_eq_prod]

omit [CharP K 2] in
theorem turned_congr (c₀ : K) {p p' : ℕ → K × K} {z z' : ℕ → K} {j : ℕ} (h : ∀ i < j, p i = p' i ∧ z i = z' i) :
    turned c₀ p z j = turned c₀ p' z' j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [turned, ih fun i hi => h i (by omega), (h j (by omega)).1, (h j (by omega)).2]

/-- The states of an honest dealer. -/
def honest (V : List Bool → K) (d : ℕ) (z : ℕ → K) : ℕ → Stage K
  | 0 => ⟨[], [], ∏ x : List.Vector Bool d, V x.toList⟩
  | i + 1 => (honest V d z i).turn ((honest V d z i).part (layer V d (honest V d z i)) ((honest V d z i).u.length + 1)) (z i)

section Lists
variable (V d) (c₀ : K) (mask : ℕ → K × K)
omit [CharP K 2]

/-- The parts that a list holds. -/
def partsOf (l : List ((K × K) × K)) : ℕ → K × K := fun i => mask i + (l[i]?.map Prod.fst).getD 0
/-- The state after `i` parts of a list. -/
def stage (l : List ((K × K) × K)) (i : ℕ) : Stage K := turned c₀ (partsOf mask l) (fun i => (l[i]?.map Prod.snd).getD 0) i

/-- The own claims of the first `j` parts hold, and the claimed value after them is true. -/
def Holding (l : List ((K × K) × K)) (j : ℕ) : Prop :=
  (∀ i < j, (stage c₀ mask l i).Ends → (partsOf mask l i).1 * (partsOf mask l i).2 = (stage c₀ mask l i).c) ∧
    (stage c₀ mask l j).c = value V d (stage c₀ mask l j)

/-- The product is false, the own claims so far hold, and the claimed value is true. -/
def Free (l : List ((K × K) × K)) : Prop :=
  ∏ y : List.Vector Bool d, V y.toList ≠ c₀ ∧ Holding V d c₀ mask l (min l.length (parts d))

theorem partsOf_append (l l' : List ((K × K) × K)) {i : ℕ} (h : i < l.length) : partsOf mask (l ++ l') i = partsOf mask l i := by
  simp only [partsOf, List.getElem?_append_left h]

theorem stage_append (l l' : List ((K × K) × K)) {i : ℕ} (h : i ≤ l.length) : stage c₀ mask (l ++ l') i = stage c₀ mask l i :=
  turned_congr _ fun k hk => ⟨partsOf_append mask l l' (by omega), by simp only [List.getElem?_append_left (hk.trans_le h)]⟩

theorem holding_append (l l' : List ((K × K) × K)) {j : ℕ} (h : j ≤ l.length) :
    Holding V d c₀ mask (l ++ l') j ↔ Holding V d c₀ mask l j := by
  unfold Holding
  rw [stage_append c₀ mask l l' h]
  refine and_congr_left' (forall₂_congr fun i hi => ?_)
  rw [stage_append c₀ mask l l' (by omega), partsOf_append mask l l' (by omega)]

theorem stage_snoc (l : List ((K × K) × K)) (e : K × K) (z : K) :
    stage c₀ mask (l ++ [(e, z)]) (l.length + 1) = (stage c₀ mask l l.length).turn (mask l.length + e) z := by
  have := stage_append c₀ mask l [(e, z)] le_rfl
  unfold stage at this ⊢
  rw [turned, this]
  simp [partsOf]
end Lists

theorem rarely_free {K : Type} [Field K] [CharP K 2] [Fintype K] (V : List Bool → K) (d : ℕ) (c₀ : K) (mask : ℕ → K × K) :
    Rarely (Free V d c₀ mask) (2 / Fintype.card K) := by
  refine ⟨fun h => h.1 ((value_zero c₀).symm.trans h.2.2.symm), fun t e h => ?_⟩
  by_cases lt : t.length < parts d
  · have shape : (stage c₀ mask t t.length).u.length < d ∧
        (stage c₀ mask t t.length).s.length ≤ (stage c₀ mask t t.length).u.length := turned_inside c₀ _ _ lt
    by_cases ex : ∃ z, Free V d c₀ mask (t ++ [(e, z)])
    · obtain ⟨z₀, ne, own, -⟩ := ex
      have len : ∀ z, min (t ++ [(e, z)]).length (parts d) = t.length + 1 := fun z => by simp; omega
      rw [len] at own
      refine le_trans (mean_ind_mono _ fun z _ k => ?_) (treeSound K (layer V d (stage c₀ mask t t.length)) _
        (stage c₀ mask t t.length) (mask t.length + e) (Nat.lt_succ_self _) shape.2 (fun k => h ⟨ne, ?_⟩) fun k => ?_)
      · have := k.2.2
        rwa [len, stage_snoc, turn_c, value_turn shape.1 shape.2] at this
      · rw [min_eq_left lt.le]
        refine ⟨fun i hi => ?_, k.trans (if_pos shape.1).symm⟩
        have := own i (by omega)
        rwa [stage_append c₀ mask _ _ hi.le, partsOf_append mask _ _ hi] at this
      · have := own t.length (by omega)
        rw [stage_append c₀ mask _ _ le_rfl] at this
        simpa [partsOf] using this k
    · exact mean_le _ fun z _ => (ind_neg fun k => ex ⟨z, k⟩).le.trans zero_le
  · refine mean_le _ fun z _ => (ind_neg fun k => h ⟨k.1, ?_⟩).le.trans zero_le
    have := k.2
    rw [min_eq_right (by simp; omega), holding_append V d c₀ mask _ _ (not_lt.1 lt)] at this
    rwa [min_eq_right (not_lt.1 lt)]

omit [CharP K 2] in
theorem free_of_fooled {Name Dg View D : Type} (L : Proving Name Dg View D K) {x g t p l} (h : L.FooledTurned x g t p l) :
    Free (L.leaves x g t p) (L.depth x p) (L.first x g t p) (L.mask x g p) l := by
  obtain ⟨len, ne, own, last⟩ := h
  refine ⟨ne, ?_⟩
  rw [len, min_self]
  exact ⟨own, last.trans (value_last ..).symm⟩
end Turn
open Turn

theorem turnedComplete : TurnedComplete := fun K _ _ V d => by
  let part (z : ℕ → K) (i : ℕ) := (honest V d z i).part (layer V d (honest V d z i)) ((honest V d z i).u.length + 1)
  have past (z z' : ℕ → K) (i : ℕ) (h : ∀ j < i, z j = z' j) : honest V d z i = honest V d z' i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [honest, ih fun j hj => h j (by omega), h i (by omega)]
  refine ⟨part, fun z z' i h => by simp only [part, past z z' i h], fun z => ?_⟩
  have same (i : ℕ) : turned (∏ x : List.Vector Bool d, V x.toList) (part z) z i = honest V d z i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [turned, ih]; rfl
  have inside (i : ℕ) (hi : i < parts d) := same i ▸ turned_inside (d := d) (∏ x : List.Vector Bool d, V x.toList) (part z) z hi
  have step (i : ℕ) (hi : i < parts d) (h : (honest V d z i).c = value V d (honest V d z i)) :=
    treeComplete K (layer V d (honest V d z i)) _ _ (Nat.lt_succ_self _) (inside i hi).2 (h.trans (if_pos (inside i hi).1))
  have true (i : ℕ) (hi : i ≤ parts d) : (honest V d z i).c = value V d (honest V d z i) := by
    induction i with
    | zero => exact (value_zero _).symm
    | succ i ih =>
      rw [honest, turn_c, value_turn (inside i hi).1 (inside i hi).2]
      exact (step i hi (ih (by omega))).2 _
  refine ⟨fun i hi e => ?_, ?_⟩
  · rw [same] at e ⊢
    exact (step i hi (true i hi.le)).1 e
  · rw [← value_last, same]
    exact true _ le_rfl

end SeedEngine.Proof
