import Ranks.SizeClassRanks
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace RankKraft
/-! Bundles are given by exponents (u = 2^x); w lists the wider ones (x >= 1), n counts one-cell bundles. -/
def cl (m : Nat) : Nat := if m ≤ 1 then 0 else if m ≤ 2 then 1 else if m ≤ 4 then 2 else if m ≤ 8 then 3 else if m ≤ 16 then 4 else if m ≤ 32 then 5 else if m ≤ 64 then 6 else if m ≤ 128 then 7 else if m ≤ 256 then 8 else 9
theorem cl_spec (m : Nat) : (m ≤ 1 ∧ cl m = 0) ∨ (m = 2 ∧ cl m = 1) ∨ (2 < m ∧ m ≤ 4 ∧ cl m = 2) ∨ (4 < m ∧ m ≤ 8 ∧ cl m = 3) ∨ (8 < m ∧ m ≤ 16 ∧ cl m = 4) ∨ (16 < m ∧ m ≤ 32 ∧ cl m = 5) ∨ (32 < m ∧ m ≤ 64 ∧ cl m = 6) ∨ (64 < m ∧ m ≤ 128 ∧ cl m = 7) ∨ (128 < m ∧ m ≤ 256 ∧ cl m = 8) ∨ (256 < m ∧ cl m = 9) := by
  unfold cl; split_ifs <;> omega
def pw (l : List Nat) : Nat := (l.map (2 ^ ·)).sum
def mu (n : Nat) (w : List Nat) : Nat := (n + 3) / 4 + pw w
def hd : Nat → List Nat → List Nat
  | _, [] => []
  | 0, a :: t => a :: hd 3 t
  | k + 1, _ :: t => hd k t
def heads (n : Nat) (w : List Nat) : List Nat := hd 0 (w ++ List.replicate n 0)
def KK (n : Nat) (w : List Nat) : Nat := pw (heads n w)
@[simp] theorem pw_cons (a t) : pw (a :: t) = 2 ^ a + pw t := by simp [pw]
theorem pw_app (a b) : pw (a ++ b) = pw a + pw b := by simp [pw]
theorem head_max {a : Nat} {t : List Nat} (h : (a :: t).Pairwise (· ≥ ·)) : ∀ x ∈ t.take 3, x ≤ a := fun x m => (List.pairwise_cons.1 h).1 x (List.mem_of_mem_take m)
theorem hd_rep : ∀ n k, k ≤ 3 → pw (hd k (List.replicate n 0)) = (n + 3 - k) / 4
  | 0, k, h => by cases k <;> simp [hd, pw] <;> omega
  | n + 1, 0, _ => by rw [List.replicate_succ, hd, pw_cons, hd_rep n 3 (by omega)]; omega
  | n + 1, k + 1, h => by rw [List.replicate_succ, hd, hd_rep n k (by omega)]; omega
theorem hd_le (n : Nat) : ∀ w k, k ≤ 3 → pw (hd k (w ++ List.replicate n 0)) ≤ mu n w
  | [], k, h => by rw [List.nil_append, hd_rep n k h]; simp only [mu, pw]; simp; omega
  | a :: t, 0, _ => by have := hd_le n t 3 (by omega); rw [List.cons_append, hd, pw_cons]; simp only [mu, pw_cons] at *; omega
  | a :: t, k + 1, h => by have := hd_le n t k (by omega); have := Nat.one_le_two_pow (n := a); rw [List.cons_append, hd]; simp only [mu, pw_cons] at *; omega
theorem mu_ge_K (n w) : KK n w ≤ mu n w := hd_le n w 0 (by omega)
theorem hd_mem : ∀ (l : List Nat) k x, x ∈ hd k l → x ∈ l
  | [], k, x, m => by cases k <;> simp [hd] at m
  | a :: t, 0, x, m => by rw [hd] at m; rcases List.mem_cons.1 m with rfl | m; simp; exact List.mem_cons_of_mem _ (hd_mem t 3 x m)
  | a :: t, k + 1, x, m => by rw [hd] at m; exact List.mem_cons_of_mem _ (hd_mem t k x m)
theorem pw_mem : ∀ (l : List Nat) x, x ∈ l → 2 ^ x + l.length ≤ pw l + 1
  | a :: t, x, m => by
    have len : ∀ l : List Nat, l.length ≤ pw l := fun l => by
      induction l with
      | nil => simp
      | cons b u ih => have := Nat.one_le_two_pow (n := b); rw [pw_cons, List.length_cons]; omega
    rcases List.mem_cons.1 m with rfl | m
    · have := len t; rw [pw_cons, List.length_cons]; omega
    · have := pw_mem t x m; have := Nat.one_le_two_pow (n := a); rw [pw_cons, List.length_cons]; omega
theorem K_cap (n w) (h : KK n w ≤ 512) : KK n w ≤ 2 ^ cl (mu n w) := by
  have := mu_ge_K n w
  rcases cl_spec (mu n w) with ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, c⟩ | ⟨_, _, c⟩ | ⟨_, _, c⟩ | ⟨_, _, c⟩ | ⟨_, _, c⟩ | ⟨_, _, c⟩ | ⟨_, c⟩ <;> rw [c] <;> omega
/-- one object at the list's class from groups of four first releases -/
theorem build (n w) (h : KK n w ≤ 512) : Fit 2 1 (heads n w : Multiset Nat) (cl (mu n w)) := by
  have k := K_cap n w h
  refine Fit.enough (by omega) _ _ _ (fun x m => ?_) (by simpa [KK, pw] using k)
  have m' : x ∈ heads n w := by simpa using m
  have := pw_mem _ x m'; have := List.length_pos_of_mem m'
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 (by unfold KK at k; omega)
/-- the last step can be a merge node (id my) if no bundle weighs over 256 -/
theorem build_my (n w g) (h : KK n w ≤ 512) (two : 2 ≤ n + w.length) (e : cl (mu n w) = g + 1) (s : ∀ x ∈ w, x ≤ 8) : Fit 2 2 (heads n w : Multiset Nat) g := by
  have k := K_cap n w h
  rw [kraftQ (by omega)]
  refine ⟨fun x m => ?_, by rw [e] at k; simpa [KK, pw] using k⟩
  have m' : x ∈ heads n w := by simpa using m
  rcases List.mem_append.1 (hd_mem _ _ _ m') with m | m
  · have a := pw_mem w x m; have b := s x m; have := List.length_pos_of_mem m
    have c : 2 ^ x < mu n w := by unfold mu; omega
    have := cl_spec (mu n w)
    interval_cases x <;> omega
  · rw [List.eq_of_mem_replicate m]; omega
theorem my_fails : KK 1 [9] ≤ 512 ∧ cl (mu 1 [9]) = 9 ∧ ¬ Fit 2 2 (heads 1 [9] : Multiset Nat) 8 := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  have := ((kraftQ (by omega) _ _).1 h).1 9 (by decide); omega
theorem raiseClass (n n' w w' v j) (p : pw v = pw w + pw w') (a : cl (mu n w) = j) (b : cl (mu n' w') = j) (h1 : 1 ≤ j) (h8 : j ≤ 8) :
    j < cl (mu (n + n') v) ∧ Fit 2 2 {j, j} j := by
  refine ⟨?_, by rw [kraftQ (by omega)]; interval_cases j <;> decide⟩
  have : mu n w + mu n' w' ≤ mu (n + n') v + 1 := by unfold mu; omega
  have := cl_spec (mu n w); have := cl_spec (mu n' w'); have := cl_spec (mu (n + n') v); omega
theorem raiseClass_fails : (cl (mu 2 []) = 0 ∧ cl (mu 4 []) = 0) ∧ cl (mu 1 [8]) = 9 ∧ cl (mu 2 [8, 8]) = 9 := by decide

theorem rank_sum_floor (G n K : Nat) (hn : n ≠ 0) (ρ : Nat → Nat → Fin G) (h : ∀ s, 1 ≤ s → 2 * s ≤ n → ρ s 0 < ρ (2 * s) 0)
    (s : Nat → Nat) (s0 : 2 ^ Nat.log 2 n = s 0) (c : ∀ a, a < K → ρ (s a) a < ρ (s (a + 1)) (a + 1)) : Nat.log 2 n + 1 + K ≤ G := by
  have b := climb (fun x => (ρ x 0).val) n h (Nat.log 2 n) (Nat.pow_log_le_self 2 hn)
  have d : ∀ a, a ≤ K → (ρ (s 0) 0).val + a ≤ (ρ (s a) a).val := fun a ha => by
    induction a with
    | zero => omega
    | succ a ih => have := ih (by omega); have : (ρ (s a) a).val < (ρ (s (a + 1)) (a + 1)).val := c a (by omega); omega
  have := d K le_rfl; have := (ρ (s K) K).isLt; rw [s0] at b; omega
theorem sum_tight (n K s a : Nat) (hs : s ≤ n) (ha : a ≤ K) : Nat.log 2 s + a < Nat.log 2 n + 1 + K := by
  have := Nat.log_mono_right (b := 2) hs; omega
theorem sum_num : Nat.log 2 500 + 1 + 42 = 51 ∧ (42 + 1) * (Nat.log 2 500 + 1) = 387 := by norm_num
end RankKraft
#print axioms RankKraft.mu_ge_K
#print axioms RankKraft.build
#print axioms RankKraft.build_my
#print axioms RankKraft.my_fails
#print axioms RankKraft.raiseClass
#print axioms RankKraft.raiseClass_fails
#print axioms RankKraft.rank_sum_floor
#print axioms RankKraft.sum_tight
#print axioms RankKraft.sum_num
