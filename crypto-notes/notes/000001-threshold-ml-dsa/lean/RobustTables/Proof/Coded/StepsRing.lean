import RobustTables.Proof.Coded.TestsRing

/-! # Accounts on finite data: folds on lists -/
noncomputable section
namespace RobustTables.Coded
open Finset Function Common RobustTools Classical
open SeedEngine (Triple lag)
variable {W K η : Type} [CommRing K]

theorem sum_range_list (n : ℕ) (g : ℕ → K) : ((List.range n).map g).sum = ∑ m ∈ range n, g m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
theorem sum_Ico_list (n : ℕ) (g : ℕ → K) : ((List.range' 1 (n - 1)).map g).sum = ∑ m ∈ Ico 1 n, g m := by
  rw [sum_Ico_eq_sum_range, ← sum_range_list, List.range'_eq_map_range, List.map_map]; rfl
theorem getD_of_le {l : List K} {k : ℕ} (h : l.length ≤ k) : l.getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
theorem length_fold (L : ℕ → K) (b B : ℕ) (l : List K) : (fold L b B l).length = min B l.length := by simp [fold]
theorem getD_fold (L : ℕ → K) (b : ℕ) {B k : ℕ} (l : List K) (h : k < B) : (fold L b B l).getD k 0 = ∑ m ∈ range b, L m * l.getD (m * B + k) 0 := by
  by_cases e : k < l.length
  · rw [← sum_range_list, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_fold]; omega)]
    simp only [fold, List.getElem_map, List.getElem_range, Option.getD_some]
  · rw [getD_of_le (by rw [length_fold]; omega)]
    exact (sum_eq_zero fun m _ => by rw [getD_of_le (by omega), mul_zero]).symm
theorem fold_agrees (ν : ℕ → K) {b B : ℕ} (z : K) {X : ℕ → K} {l : List K} (h : ∀ k < b * B, X k = l.getD k 0) :
    ∀ k < B, SeedEngine.fold ν b B X z k = (fold (fun m => lag ν b m z) b B l).getD k 0 := fun k hk => by
  rw [getD_fold _ _ _ hk, SeedEngine.fold]
  refine sum_congr rfl fun m hm => ?_
  rw [h _ (by have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt (mem_range.1 hm)); rw [Nat.succ_mul] at this; omega)]
theorem inner_list : ∀ (B : ℕ) (l l' : List K), l.length ≤ B → ∑ i ∈ range B, l.getD i 0 * l'.getD i 0 = (List.zipWith (· * ·) l l').sum
  | B, [], _, _ => by simp
  | B, _, [], _ => by simp
  | 0, _ :: _, _ :: _, h => by simp at h
  | B + 1, a :: l, a' :: l', h => by
    rw [sum_range_succ', List.zipWith_cons_cons, List.sum_cons, ← inner_list B l l' (by simpa using h), add_comm]
    simp
/-- A claim on functions and a claim on lists agree on the first `n` entries. -/
def Agree (n : ℕ) (c : Triple Unit K) (d : Lists K) : Prop :=
  (∀ k < n, c.X () k = d.X.getD k 0) ∧ (∀ k < n, c.Y () k = d.Y.getD k 0) ∧ c.Z () = d.Z
theorem Agree.next {b B : ℕ} {c : Triple Unit K} {d : Lists K} (h : Agree (b * B) c d) (ν g : ℕ → K) (z : K) :
    Agree B (c.next ν b B () g z) (d.next (fun n m => lag ν n m z) b B g) :=
  ⟨fold_agrees ν z h.1, fold_agrees ν z h.2.1, by simp only [Triple.next, Lists.next, if_true, sum_Ico_list, h.2.2]⟩
theorem Agree.part {b B : ℕ} {c : Triple Unit K} {d : Lists K} (h : Agree (b * B) c d) (ν : ℕ → K) (z : K) :
    c.part ν b B z () = d.part (fun m => lag ν b m z) b B := by
  rw [Triple.part, Lists.part, ← inner_list B _ _ (by rw [length_fold]; omega), SeedEngine.inner]
  exact sum_congr rfl fun k hk => by rw [fold_agrees ν z h.1 k (mem_range.1 hk), fold_agrees ν z h.2.1 k (mem_range.1 hk)]
theorem Sheet.start_agrees (x : Sheet W K) (pt : η → W → K) (ω : ℕ → K) (v : η × (ℕ → K)) (x₀ : K) (n : ℕ) :
    Agree n ((x.read pt).start ω v x₀) (x.start ω (both pt v) x₀) := by
  refine ⟨fun k _ => ?_, fun k _ => ?_, ?_⟩
  · simp only [Claim.start, Sheet.start, Sheet.products_read, List.map_flatMap, List.map_map]; rfl
  · simp only [Claim.start, Sheet.start, Sheet.products_read, List.map_flatMap, List.map_map]; rfl
  · simp only [Claim.start, Sheet.start, Sheet.all_read', List.map_map]; rfl
theorem Sheet.length_start (x : Sheet W K) (ω : ℕ → K) (v : W ⊕ ℕ → K) (x₀ : K) :
    (x.start ω v x₀).X.length = x.count + 1 ∧ (x.start ω v x₀).Y.length = x.count :=
  ⟨by rw [Sheet.start, List.length_append, x.length_flat fun y z => ω y.2 * z.1.eval v]; rfl, x.length_flat fun _ z => z.2.eval v⟩
theorem getD_trim (l : List K) (m : ℕ) : (trim l).getD m 0 = l.getD m 0 := by
  conv_rhs => rw [← List.rdropWhile_append_rtakeWhile (p := fun x : K => decide (x = 0)) (l := l)]
  by_cases h : m < (trim l).length
  · exact (List.getD_append _ _ _ _ h).symm
  · rw [getD_of_le (not_lt.1 h)]
    unfold trim at h
    rw [List.getD_append_right _ _ _ _ (not_lt.1 h), List.getD_eq_getElem?_getD]
    rcases e : (List.rtakeWhile (fun x : K => decide (x = 0)) l)[m - (List.rdropWhile (fun x : K => decide (x = 0)) l).length]? with _ | y
    · rfl
    · have : y = 0 := by simpa using List.mem_rtakeWhile_imp (List.mem_of_getElem? e)
      simp [this]

end RobustTables.Coded
