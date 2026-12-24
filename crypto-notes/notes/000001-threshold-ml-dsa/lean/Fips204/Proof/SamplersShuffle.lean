import Fips204.Proof.SamplersCount
/-! # SampleInBall on uniform bytes

The accepted bytes drive an inside-out shuffle. Each challenge of weight t has t! histories, since the last turn may have
placed any of its t nonzero entries. -/
noncomputable section
namespace Fips204.Count
open Finset Function Classical
open scoped ENNReal

def sgn (b : Bool) : ℤ := if b then -1 else 1
def place (c : ℕ → ℤ) (i j : ℕ) (v : ℤ) : ℕ → ℤ := update (update c i (c j)) j v
def undo (c : ℕ → ℤ) (i j : ℕ) : ℕ → ℤ := update (update c j (c i)) i 0
def step (i₀ : ℕ) (σ : ℕ → Bool) (s : (ℕ → ℤ) × ℕ) (j : Fin 256) : (ℕ → ℤ) × ℕ :=
  if s.2 < 256 ∧ j.val ≤ s.2 then (place s.1 s.2 j (sgn (σ (s.2 - i₀))), s.2 + 1) else s
abbrev fits (k : ℕ) (j : Fin 256) : Prop := k < 256 ∧ j.val ≤ k
def accept (k : ℕ) (j : Fin 256) : Option (Fin 256) := if k < 256 ∧ j.val ≤ k then some j else none
/-- Entries of size at most 1, none from place i on, and t of them not 0. -/
def Good (i t : ℕ) (c : ℕ → ℤ) : Prop := (∀ k, (c k).natAbs ≤ 1) ∧ (∀ k, i ≤ k → c k = 0) ∧ ∑ k ∈ range 256, (c k).natAbs = t
variable {i₀ i t : ℕ} {σ σ' : ℕ → Bool} {c c' : ℕ → ℤ}

theorem sgn_abs (b : Bool) : (sgn b).natAbs = 1 := by cases b <;> rfl
theorem sum_update (f : ℕ → ℤ) {i : ℕ} (h : i < 256) (v : ℤ) :
    ∑ k ∈ range 256, (update f i v k).natAbs + (f i).natAbs = ∑ k ∈ range 256, (f k).natAbs + v.natAbs := by
  have m : i ∈ range 256 := mem_range.2 h
  rw [← add_sum_erase _ _ m, ← add_sum_erase _ (fun k => (f k).natAbs) m, update_self,
    sum_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]]
  omega
theorem Good.place (h : Good i t c) (hi : i < 256) {j : ℕ} (hj : j ≤ i) (b : Bool) : Good (i + 1) (t + 1) (place c i j (sgn b)) := by
  obtain ⟨h1, h0, hs⟩ := h
  refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
  · simp only [Count.place, update_apply]; split_ifs <;> simp [sgn_abs, h1]
  · rw [Count.place, update_of_ne (by omega), update_of_ne (by omega), h0 k (by omega)]
  · have s1 := sum_update c hi (c j)
    have s2 := sum_update (update c i (c j)) (show j < 256 by omega) (sgn b)
    have s3 : update c i (c j) j = c j := by rw [update_apply]; split_ifs <;> rfl
    rw [s3, sgn_abs] at s2; rw [h0 i le_rfl, Int.natAbs_zero] at s1
    unfold Count.place; omega
theorem Good.undo (h : Good (i + 1) (t + 1) c) (hi : i < 256) {j : ℕ} (hj : j ≤ i) (e : (c j).natAbs = 1) : Good i t (undo c i j) := by
  obtain ⟨h1, h0, hs⟩ := h
  refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
  · simp only [Count.undo, update_apply]; split_ifs <;> simp [h1]
  · simp only [Count.undo, update_apply]; split_ifs
    exacts [rfl, by omega, h0 k (by omega)]
  · have s1 := sum_update c (show j < 256 by omega) (c i)
    have s2 := sum_update (update c j (c i)) hi 0
    have s3 : update c j (c i) i = c i := by rw [update_apply]; split_ifs <;> rfl
    rw [s3, Int.natAbs_zero] at s2
    unfold Count.undo; omega
theorem place_iff (h : c i = 0) (j : ℕ) (v : ℤ) (h' : place c i j v = c') : c' j = v ∧ c = undo c' i j := by
  subst h'
  refine ⟨update_self .., funext fun k => ?_⟩
  simp only [place, undo, update_apply]; split_ifs <;> simp_all
theorem place_undo (i j : ℕ) (c : ℕ → ℤ) : place (undo c i j) i j (c j) = c := by
  funext k; simp only [place, undo, update_apply]; split_ifs <;> simp_all

theorem fold_collect (l : List (Fin 256)) (s : (ℕ → ℤ) × ℕ) : l.foldl (step i₀ σ) s = (collect accept s.2 l).foldl (step i₀ σ) s ∧
    Valid fits s.2 (collect accept s.2 l) := by
  induction l generalizing s with
  | nil => exact ⟨rfl, trivial⟩
  | cons j l ih =>
    by_cases h : s.2 < 256 ∧ j.val ≤ s.2
    · have e : (step i₀ σ s j).2 = s.2 + 1 := by rw [step, if_pos h]
      rw [collect_some (if_pos h), List.foldl_cons, List.foldl_cons, ← e]
      exact ⟨(ih _).1, h, e ▸ (ih _).2⟩
    · rw [collect_none (if_neg h), List.foldl_cons, step, if_neg h]; exact ih s
theorem fold_valid (u : List (Fin 256)) (s : (ℕ → ℤ) × ℕ) (h : Valid fits s.2 u) (g : Good s.2 t s.1) (hs : s.2 ≤ 256) :
    (u.foldl (step i₀ σ) s).2 = s.2 + u.length ∧ s.2 + u.length ≤ 256 ∧ Good (s.2 + u.length) (t + u.length) (u.foldl (step i₀ σ) s).1 := by
  induction u generalizing s t with
  | nil => exact ⟨rfl, hs, g⟩
  | cons j u ih =>
    have := ih (step i₀ σ s j) (t := t + 1)
    rw [step, if_pos h.1] at this
    rw [List.foldl_cons, step, if_pos h.1, List.length_cons, Nat.add_comm u.length, ← add_assoc, ← add_assoc]
    exact this h.2 (g.place h.1.1 h.1.2 _) h.1.1
theorem fold_congr (u : List (Fin 256)) (s : (ℕ → ℤ) × ℕ) (hs : i₀ ≤ s.2) (h : ∀ x < s.2 - i₀ + u.length, σ x = σ' x) :
    u.foldl (step i₀ σ) s = u.foldl (step i₀ σ') s := by
  induction u generalizing s with
  | nil => rfl
  | cons j u ih =>
    rw [List.length_cons] at h
    rw [List.foldl_cons, List.foldl_cons, show step i₀ σ s j = step i₀ σ' s j by rw [step, step, h _ (by omega)]]
    unfold step; split_ifs
    · exact ih _ (by dsimp only; omega) fun x hx => h x (by dsimp only at hx; omega)
    · exact ih _ hs fun x hx => h x (by omega)
theorem valid_snoc (u : List (Fin 256)) (j : Fin 256) (k : ℕ) : Valid fits k (u ++ [j]) ↔ Valid fits k u ∧ fits (k + u.length) j := by
  induction u generalizing k with
  | nil => simp [Valid]
  | cons a u ih => simp only [List.cons_append, Valid, ih, List.length_cons, and_assoc]; rw [add_assoc, add_comm 1]
theorem good_zero : Good i₀ 0 fun _ => 0 := ⟨by simp, by simp, by simp⟩

/-- The number of signs and places for t turns that lead to c. -/
def histories (i₀ t : ℕ) (c : ℕ → ℤ) : ℕ := tot t fun β : List Bool => tot t fun u =>
  if Valid fits i₀ u then if (u.foldl (step i₀ (β.getD · false)) (fun _ => 0, i₀)).1 = c then 1 else 0 else 0
theorem histories_eq (ht : i₀ + t ≤ 256) (h : Good (i₀ + t) t c) : histories i₀ t c = t.factorial := by
  induction t generalizing c with
  | zero =>
    have : (fun _ => 0) = c := funext fun k => by
      by_cases hk : k < 256
      · exact (Int.natAbs_eq_zero.1 ((sum_eq_zero_iff.1 h.2.2) k (mem_range.2 hk))).symm
      · exact (h.2.1 k (by omega)).symm
    simp [histories, tot_zero, Valid, this]
  | succ t ih =>
    have e : histories i₀ (t + 1) c = ∑ j : Fin 256, ∑ b, if c j = sgn b then histories i₀ t (undo c (i₀ + t) j) else 0 := by
      rw [sum_comm, histories, tot_snoc]
      simp only [tot_snoc]
      rw [tot_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [tot_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show (if c j = sgn b then histories i₀ t (undo c (i₀ + t) j) else 0) =
        (if c j = sgn b then 1 else 0) * histories i₀ t (undo c (i₀ + t) j) by split_ifs <;> simp, histories, ← tot_mul]
      refine tot_congr fun β hβ => ?_
      rw [← tot_mul]
      refine tot_congr fun u hu => ?_
      rw [valid_snoc, hu]
      by_cases v : Valid fits i₀ u
      swap; · simp [v]
      obtain ⟨e2, -, g⟩ := fold_valid (i₀ := i₀) (σ := (β.getD · false)) u (fun _ => 0, i₀) v good_zero (by dsimp only; omega)
      rw [List.foldl_append, fold_congr (i₀ := i₀) (σ := ((β ++ [b]).getD · false)) (σ' := (β.getD · false)) u (fun _ => 0, i₀) le_rfl
        fun x hx => List.getD_append _ _ _ _ (by simp at hx; omega)]
      generalize u.foldl _ _ = s at e2 g
      rw [hu] at e2 g
      dsimp only at e2 g
      simp only [List.foldl_cons, List.foldl_nil, step, e2, v, true_and, if_true, Nat.add_sub_cancel_left]
      rw [List.getD_append_right _ _ _ _ hβ.le, hβ, Nat.sub_self, List.getD_cons_zero]
      by_cases f : fits (i₀ + t) j
      · rw [if_pos f, if_pos f]
        by_cases a : place s.1 (i₀ + t) j (sgn b) = c
        · obtain ⟨a1, a2⟩ := place_iff (g.2.1 _ le_rfl) _ _ a
          rw [if_pos a, if_pos a1, if_pos a2]
        · rw [if_neg a]
          by_cases a1 : c j = sgn b
          · rw [if_neg (show ¬ s.1 = _ from fun a2 => a (by rw [a2, ← a1, place_undo])), mul_zero]
          · rw [if_neg a1, zero_mul]
      · rw [if_neg f, if_neg, zero_mul]
        intro a1
        have := sgn_abs b
        rw [← a1, h.2.1 j (by unfold fits at f; omega)] at this
        cases this
    rw [e, Nat.factorial_succ, ← h.2.2, sum_range, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    have h1 := h.1 j
    by_cases z : c j = 0
    · simp [z, sgn]
    · have a : (c j).natAbs = 1 := by omega
      have hj : j.val ≤ i₀ + t := by by_contra n; exact z (h.2.1 j (by omega))
      rw [ih (by omega) (Good.undo (i := i₀ + t) h (by omega) hj a), a, one_mul]
      rcases Int.natAbs_eq_iff.1 a with e | e <;> simp [e, sgn]

end Fips204.Count
