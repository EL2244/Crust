import Model.AM.Guard
namespace E2E.AD.UB
open Classical

def subs {α : Type} : List α → Nat → List (List α)
  | [], _ => [[]]
  | _ :: _, 0 => [[]]
  | a :: l, k + 1 => subs l (k + 1) ++ (subs l k).map (a :: ·)
theorem subs_len {α : Type} (l : List α) (k : Nat) : (subs l k).length = B l.length k := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => simp only [subs, List.length_append, List.length_map, ih, List.length_cons, B]
theorem nil_mem {α : Type} (l : List α) (k : Nat) : [] ∈ subs l k := by
  induction l generalizing k with
  | nil => simp [subs]
  | cons a l ih => cases k with
    | zero => simp [subs]
    | succ k => exact List.mem_append_left _ (ih _)
theorem filter_mem {α : Type} (p : α → Bool) (l : List α) (k : Nat) (h : (l.filter p).length ≤ k) : l.filter p ∈ subs l k := by
  induction l generalizing k with
  | nil => simp [subs]
  | cons a l ih => cases k with
    | zero => rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]; exact nil_mem _ _
    | succ k =>
      rw [List.filter_cons] at h ⊢
      split
      · rename_i e; rw [if_pos e] at h
        exact List.mem_append_right _ (List.mem_map.2 ⟨_, ih k (by simpa using h), rfl⟩)
      · rename_i e; rw [if_neg e] at h
        exact List.mem_append_left _ (ih _ h)
theorem B_zero (n : Nat) : B n 0 = 1 := by cases n <;> rfl
theorem B_le (n k : Nat) : B n k ≤ 2 ^ n := by
  induction n generalizing k with
  | zero => exact Nat.le_refl _
  | succ n ih => cases k with
    | zero => exact Nat.one_le_two_pow
    | succ k => have := ih (k + 1); have := ih k; simp only [B, Nat.pow_succ]; omega
theorem B_add (n k m : Nat) (h : k + m + 1 ≤ n) : B n k + B n m ≤ 2 ^ n := by
  induction n generalizing k m with
  | zero => omega
  | succ n ih =>
    have p : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    cases k with
    | zero => cases m with
      | zero => simp only [B, Nat.pow_succ]; omega
      | succ m => have := ih 0 m (by omega); have := B_le n (m + 1); rw [B_zero] at *; simp only [B, Nat.pow_succ]; omega
    | succ k => cases m with
      | zero => have := ih k 0 (by omega); have := B_le n (k + 1); rw [B_zero] at *; simp only [B, Nat.pow_succ]; omega
      | succ m => have := ih (k + 1) m (by omega); have := ih k (m + 1) (by omega); simp only [B, Nat.pow_succ]; omega
theorem B_half : B 128 63 ≤ 2 ^ 127 := by
  have := B_add 128 63 63 (by omega)
  generalize B 128 63 = x at *
  omega

def olds : List Id := (List.finRange 256).filter (·.val < 128)
def news' : List Id := (List.finRange 256).filter (128 ≤ ·.val)
theorem olds_len : olds.length = 128 := by decide +kernel
theorem news_len : news'.length = 128 := by decide +kernel
noncomputable def sets (R : Par) : List (Id → Bool) :=
  if R.kind = .reshare then (subs olds 128).flatMap fun a => (subs news' 128).map fun b j => decide (j ∈ a ∨ j ∈ b)
  else (subs olds 63).map fun a j => if j.val < 128 then decide (j ∈ a) else R.C j
theorem sum_const {α : Type} (l : List α) (c : Nat) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega
theorem sets_len (R : Par) : (sets R).length ≤ if R.kind = .reshare then 2 ^ 256 else 2 ^ 127 := by
  unfold sets; split
  · rw [List.length_flatMap]
    simp only [List.length_map]
    rw [sum_const, subs_len, subs_len, olds_len, news_len]
    exact Nat.le_trans (Nat.mul_le_mul (B_le _ _) (B_le _ _)) (by decide +kernel)
  · rw [List.length_map, subs_len, olds_len]; exact B_half
theorem sets_mem (R : Par) (C' : Id → Bool) (h1 : R.kind ≠ .reshare → ∀ j : Id, 128 ≤ j.val → C' j = R.C j)
    (h2 : Par.Ok { R with C := C' }) : C' ∈ sets R := by
  have o : ∀ j : Id, j ∈ olds ↔ j.val < 128 := fun j => by simp [olds]
  have n : ∀ j : Id, j ∈ news' ↔ 128 ≤ j.val := fun j => by simp [news']
  unfold sets; split
  · refine List.mem_flatMap.2 ⟨olds.filter C', filter_mem _ _ _ (olds_len ▸ List.length_filter_le _ _),
      List.mem_map.2 ⟨news'.filter C', filter_mem _ _ _ (news_len ▸ List.length_filter_le _ _), funext fun j => ?_⟩⟩
    simp only [List.mem_filter, o, n]
    cases C' j
    · simp
    · simp; omega
  · rename_i k
    refine List.mem_map.2 ⟨olds.filter C', filter_mem _ _ _ (Nat.le_trans h2.S_cor h2.f_le), funext fun j => ?_⟩
    split
    · rename_i e; simp [List.mem_filter, o, e]
    · exact (h1 k j (by omega)).symm

end E2E.AD.UB
