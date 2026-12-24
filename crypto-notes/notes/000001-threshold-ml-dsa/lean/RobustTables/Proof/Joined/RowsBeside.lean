import RobustTables.Proof.Joined.RowsZone
import RobustTables.Proof.Both.RowsMaps

/-! # The factors beside the key give the products of the rows for single elements -/
noncomputable section
namespace RobustTables.Knots
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open RobustTools (basis)
open RobustTables.Rowing (sum_flatMap sum_range')

section Lists
variable {K : Type} [CommRing K]
/-- The inner product of two vectors in two parts. -/
theorem two_dot {m n N : ℕ} (e : N = m + n) (x x' : Fin m → K) (y y' : Fin n → K) :
    ∑ k ∈ range N, (List.ofFn x ++ List.ofFn y).getD k 0 * (List.ofFn x' ++ List.ofFn y').getD k 0 = ∑ i, x i * x' i + ∑ i, y i * y' i := by
  rw [e, sum_range_add, ← Fin.sum_univ_eq_sum_range (fun k => (List.ofFn x ++ List.ofFn y).getD k 0 * (List.ofFn x' ++ List.ofFn y').getD k 0),
    ← Fin.sum_univ_eq_sum_range fun k => (List.ofFn x ++ List.ofFn y).getD (m + k) 0 * (List.ofFn x' ++ List.ofFn y').getD (m + k) 0]
  congr 1 <;> refine sum_congr rfl fun i _ => ?_
  · rw [List.getD_append _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simp)]
    simp
  · rw [List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
    simp
/-- An inner product with a sum of vectors. -/
theorem inner_sum {ι : Type} (T : Finset ι) (a : ι → K) (r : ι → ℕ → K) (B : ℕ) (x : ℕ → K) :
    SeedEngine.inner B x (fun k => ∑ t ∈ T, a t * r t k) = ∑ t ∈ T, SeedEngine.inner B x (r t) * a t := by
  simp only [SeedEngine.inner, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Lists

variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] {ε : ℝ} {b : Name} (j : p.Party) (u : J.R.Sight) (m : J.R.Msg) (v : J.Held)
omit [Fintype X.R.Slot] in
theorem attempts_nodup (ok : X.Ok ε) : (X.attempts b).Nodup :=
  (ok.items b).1.filterMap fun y y' a h h' => by cases y <;> cases y' <;> simp_all
omit [Fintype X.R.Slot] in
theorem entry_dot (x : Vec 5 J.Y.Λ) (y : Vec 6 J.Y.Λ) (s : X.R.Slot) : ∑ k ∈ range 2816, entryAt x y k * (startOn b u v).Y s k =
    ∑ i, x i * v (.inr (.key₁ s i)) + ∑ i, y i * v (.inr (.key₂ s i)) := by
  simp only [startOn, entryAt]
  exact two_dot (by norm_num) _ _ _ _
theorem beside_packed (hX : X.Ok ε) (ok : J.R.Ok) (x : Fin J.R.most × Fin 256) :
    ∑ s ∈ J.R.zone b, ∑ k ∈ range 2816, besideKey b j u (.inl x) s k v * (startOn b u v).Y s k =
      ((onElement b j u m (.inl x)).prods.map fun y => y.1 v * y.2 v).sum := by
  let f (a : Name) (s : X.R.Slot) := J.Y.in₁ (basis J.R.slots₁ (J.R.zone b) s (X.R.pts₁.x j)) *
    (∑ i, Course.raised x.2 (nonce₁ v a) i * v (.inr (.key₁ s i)) + ∑ i, Course.raised x.2 (nonce₂ v a) i * v (.inr (.key₂ s i)))
  have left (s : X.R.Slot) : ∑ k ∈ range 2816, besideKey b j u (.inl x) s k v * (startOn b u v).Y s k =
      ∑ a ∈ {a ∈ (X.attempts b).toFinset | J.R.group a = x.1} with J.R.slotOf a = s, f a (J.R.slotOf a) := by
    simp only [besideKey, sum_mul]
    rw [sum_comm, filter_filter]
    refine sum_congr rfl fun a ha => ?_
    simp only [f, (mem_filter.1 ha).2.2, mul_assoc, ← mul_sum, entry_dot]
  rw [sum_congr rfl fun s _ => left s,
    sum_fiberwise_of_maps_to fun a ha => ((ok.layout b).2 a (List.mem_toFinset.1 (mem_filter.1 ha).1)).1]
  simp only [onElement, List.map_flatMap, sum_flatMap, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn, comp_apply]
  rw [← List.sum_toFinset _ ((attempts_nodup hX).filter _), List.toFinset_filter]
  simp only [decide_eq_true_eq, f, mul_add, mul_sum, mul_assoc]
theorem beside_level (ok : J.R.Ok) (i : Fin 15) :
    ∑ s ∈ J.R.zone b, ∑ k ∈ range 2816, besideKey b j u (.inr (.inl i)) s k v * (startOn b u v).Y s k =
      ((onElement b j u m (.inr (.inl i))).prods.map fun y => y.1 v * y.2 v).sum := by
  simp only [onElement, List.map_flatMap, sum_flatMap, List.map_map, comp_def, sum_range', sum_map_toList]
  rw [← sum_subset (subset_univ (J.R.zone b)) fun s _ hs => sum_eq_zero fun k _ => by
    rw [fold_zero (folded_X_out u v ok hs _ _), mul_zero, zero_mul]]
  refine sum_congr rfl fun s _ => ?_
  rw [funext (folded_Y_eq u v _ _ s)]
  simp only [besideKey, fold_sum, mul_assoc, ← mul_sum, comp_def]
  exact congrArg _ (inner_sum ..).symm

theorem besideKey_sum : BesideKey := fun _ _ _ _ _ _ _ j u m x v hX ok => by
  rcases x with x | i | s
  · exact beside_packed j u m v hX ok.course x
  · exact beside_level j u m v ok.course i
  · simp only [besideKey, zero_mul, sum_const_zero, onElement, List.map_nil, List.sum_nil]

end RobustTables.Knots
