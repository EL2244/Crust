import Refine.LargeEngine.Proof.Informs.Frames
import Refine.LargeEngine.Proof.Lanes
import Refine.LargeEngine.Statement.Supplies
/-! The completed word lies on one polynomial. -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Finset Classical Polynomial Refine.SeedEngine Informs
open large_engine.base (Ring)

section
variable {R : Type} [CommRing R] (N : List R) (y : ℕ → R)
/-- The polynomial through the values y at the nodes N. -/
def through : R[X] :=
  ∑ i ∈ range N.length, (∏ k ∈ (range N.length).erase i, (X - C (N.getD k 0)) * C (Ring.inverse (N.getD i 0 - N.getD k 0))) * C (y i)
theorem eval_through (x : R) : (through N y).eval x = ∑ i ∈ range N.length, weightAt N x i * y i := by
  simp only [through, eval_finset_sum, eval_mul, eval_prod, eval_sub, eval_X, eval_C, weightAt]
theorem degree_through : (through N y).degree < N.length := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => degree_le_natDegree.trans_lt ?_)
  have := (natDegree_mul_C_le _ (y i)).trans ((natDegree_prod_le ((range N.length).erase i) _).trans (sum_le_card_nsmul _ _ 1 fun k _ =>
    (natDegree_mul_C_le _ (Ring.inverse (N.getD i 0 - N.getD k 0))).trans (natDegree_X_sub_C_le (N.getD k 0))))
  rw [card_erase_of_mem hi, card_range, smul_eq_mul, mul_one] at this
  have := mem_range.1 hi
  exact_mod_cast (by omega)
theorem eval_node (h : ∀ i < N.length, ∀ k < N.length, i ≠ k → IsUnit (N.getD i 0 - N.getD k 0)) {j : ℕ} (hj : j < N.length) :
    (through N y).eval (N.getD j 0) = y j := by
  rw [eval_through, sum_eq_single j (fun i _ ne => ?_) fun c => absurd (mem_range.2 hj) c]
  · rw [weightAt, prod_eq_one fun k hk => Ring.mul_inverse_cancel _ (h j hj k (mem_range.1 (mem_of_mem_erase hk)) (ne_of_mem_erase hk).symm), one_mul]
  · rw [weightAt, prod_eq_zero (mem_erase.2 ⟨ne.symm, mem_range.2 hj⟩) (by rw [sub_self, zero_mul]), zero_mul]
end

variable {ρ : Ring} {F : Frame}
theorem nodes_unit (v : Valid F.t) : ∀ i < (F.nodes ρ).length, ∀ k < (F.nodes ρ).length, i ≠ k → IsUnit ((F.nodes ρ).getD i 0 - (F.nodes ρ).getD k 0) := by
  intro i hi k hk ne
  have n := counts v
  have s := slotsOf_le v.slots.1 F.κ
  have b := v.slots.2.1
  have lt := slot_lt v
  have len := nodes_length (σ := ρ) (F := F)
  have mixed {i : ℕ} (hi : i < slotsOf F.t F.κ) (a : ℕ) := unit_slot_point ρ v (s := i) (by omega) (holder_lt v a)
  rw [nodes_at hi, nodes_at hk]
  split <;> split
  · exact unit_slots ρ (by omega) (by omega) ne
  · exact mixed ‹_› _
  · exact neg_sub (slotAt ρ k) _ ▸ (mixed ‹_› _).neg
  · exact unit_points ρ v (holder_lt v _) (holder_lt v _) (holder_ne (by omega) (by omega) (by omega))
theorem point_apply (m : Mat) (x y : Grid) (r i : ℕ) : (m.apply x y).point ρ r i = y.point ρ r i + (m.times x).point ρ r i := by
  simp only [Grid.point, apply_val, elem_add, times_val]
theorem point_columns {l : List (Unknown ρ)} (h : ∀ u ∈ l, ∀ x ∈ u, x.1 < slotsOf F.t F.κ) (g : Grid) (r i : ℕ) :
    ((F.onColumns ρ l).times g).point ρ r i = ∑ s ∈ range (slotsOf F.t F.κ), F.weight ρ r s * inSlot ρ l g s i := by
  have : ((F.onColumns ρ l).times g).point ρ r i = ∑ u ∈ range l.length, g.val u i * ((l.getD u []).map fun x => F.weight ρ r x.1 * x.2).sum := by
    rw [sum_congr rfl fun u _ => congrArg _ (elem_coord _).symm]
    simp only [← elem_scale, ← elem_sum]
    exact elem_congr fun c hc => by simp only [times_val, Frame.onColumns, block_div _ hc, block_mod _ hc, mul_comm]
  rw [this]
  simp only [inSlot, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [weighted _ (h _ (by rw [List.getD_eq_getElem _ _ (mem_range.1 hu)]; exact List.getElem_mem _)), mul_sum]
  exact sum_congr rfl fun s _ => by rw [partAt]; ring
theorem point_free (x : Grid) (count : ℕ) {r : ℕ} (hr : r < F.others) (i : ℕ) :
    ((F.fromFree ρ).times ⟨F.free * coords ρ, count, fun k => x.val (F.holder (k / coords ρ) * coords ρ + k % coords ρ)⟩).point ρ r i =
      ∑ k ∈ range F.free, F.weight ρ r (slotsOf F.t F.κ + k) * x.point ρ (F.holder k) i := by
  rw [Frame.fromFree, expand_times]
  refine sum_congr rfl fun k hk => congrArg₂ _ ?_ (elem_congr fun c hc => by simp only [block_div _ hc, block_mod _ hc])
  rw [(blocks (n := F.free) (fun _ => by simp) F.others 0).2 r hr k (mem_range.1 hk), List.getD_eq_getElem _ _ (by simpa using hk)]
  simp
theorem given_below (ok : F.Ok ρ) : ∀ u ∈ F.given ρ, ∀ x ∈ u, x.1 < slotsOf F.t F.κ := by
  obtain ⟨t, κ, start⟩ := F
  intro u hu x hx
  rcases κ with s | s | (_ | _) | _ <;> simp only [Frame.given, List.not_mem_nil] at hu
  · exact (below_reach t _ _ u hu x hx).trans_le (reach_le (κ := .Wire s) ok.2.1)
  all_goals simpa [reach, slotsOf, Single] using below_reach t _ _ u hu x hx
theorem completes_holds : Completes := by
  intro F ρ x values count i ok z
  let a (s : ℕ) : Pt ρ := (values.map (inSlot ρ (F.given ρ) · s i)).getD 0 + inSlot ρ (F.unknown ρ) z.2 s i
  let b (k : ℕ) : Pt ρ := (x.map (·.point ρ (F.holder k) i)).getD 0
  have len := nodes_length (σ := ρ) (F := F)
  refine ⟨through (F.nodes ρ) fun j => if j < slotsOf F.t F.κ then a j else b (j - slotsOf F.t F.κ), len ▸ degree_through _ _, fun s hs => ?_,
    fun k hk => ?_, fun r hr => ?_⟩
  · have := eval_node _ (fun j => if j < slotsOf F.t F.κ then a j else b (j - slotsOf F.t F.κ)) (nodes_unit ok.1) (j := s) (by omega)
    rwa [nodes_at (by omega), if_pos hs, if_pos hs] at this
  · have := eval_node _ (fun j => if j < slotsOf F.t F.κ then a j else b (j - slotsOf F.t F.κ)) (nodes_unit ok.1) (j := slotsOf F.t F.κ + k) (by omega)
    rwa [nodes_at (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left] at this
  · have un := point_columns (F := F) (l := F.unknown ρ) (fun u hu x hx => (below_reach _ _ _ u hu x hx).trans_le (reach_le ok.2.1)) z.2 r i
    have gv := fun g => point_columns (given_below ok) g r i
    have zero : (Grid.zero (F.others * coords ρ) count).point ρ r i = 0 := elem_zero
    rw [eval_through, len, sum_range_add, sum_congr rfl fun s hs => by rw [if_pos (mem_range.1 hs)],
      sum_congr (s₁ := range F.free) rfl fun k _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left]]
    refine Eq.trans ?_ ((point_apply _ z.2 _ r i).trans (congrArg _ un)).symm
    simp only [a, b, mul_add, sum_add_distrib]
    cases x <;> cases values <;>
      simp only [Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, point_apply, point_free _ _ hr, gv, zero, Frame.weight,
        mul_zero, sum_const_zero] <;> ring

end Refine.LargeEngine.Proof
