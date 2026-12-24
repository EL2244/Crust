import Ranks.BundleExponents
set_option linter.unusedVariables false
namespace RankKraft
/-! Generation = rank - 6; the close (rank 19) is generation 13. -/
def ex (c : Nat) : Nat := Nat.clog 2 c - 2
theorem ex_wide (c : Nat) (h : 1 ≤ ex c) : 2 * 2 ^ ex c < c := by
  unfold ex at *
  have a : 1 < c := by
    by_contra n
    have := Nat.clog_of_right_le_one (show c ≤ 1 by omega) 2; omega
  have := Nat.pow_pred_clog_lt_self (b := 2) (by omega) a
  rw [Nat.pred_eq_sub_one, show Nat.clog 2 c - 1 = (Nat.clog 2 c - 2) + 1 by omega, pow_succ] at this; omega
theorem ex_top (c : Nat) (h : c ≤ 1024) : ex c ≤ 8 := by
  have : Nat.clog 2 c ≤ 10 := (Nat.clog_le_iff_le_pow (by omega)).2 (by omega)
  unfold ex; omega
/-- 8u < n if c = ceil(n/4); 8u <= n if one more place is counted -/
theorem eight (n : Nat) : (1 ≤ ex ((n + 3) / 4) → 8 * 2 ^ ex ((n + 3) / 4) < n) ∧ (1 ≤ ex ((n + 4) / 4) → 8 * 2 ^ ex ((n + 4) / 4) ≤ n) :=
  ⟨fun h => by have := ex_wide _ h; omega, fun h => by have := ex_wide _ h; omega⟩
theorem eight_weak : ex ((16 + 4) / 4) = 1 := by decide +kernel
def capped_class (m : Nat) : Nat := if m ≤ 512 then cl m else 10
def clsWords (n : Nat) (w : List Nat) : Nat := if n + w.length ≤ 1800 then capped_class (mu n w) else 10
theorem capped_class_spec (m : Nat) : (m ≤ 512 ∧ capped_class m = cl m) ∨ (512 < m ∧ capped_class m = 10) := by unfold capped_class; split <;> omega
theorem class_ten_bound (n w) (a : n + 8 * pw w ≤ 4095) : KK n w ≤ mu n w ∧ mu n w ≤ 1024 := ⟨mu_ge_K n w, by unfold mu; omega⟩
/-- a range whose complement (o actions) has at least as many words, less one -/
theorem class_nine_bound (n w o) (a : n + 8 * pw w + o ≤ 4095) (b : n + w.length ≤ o + 1) : KK n w ≤ 512 := by
  have := mu_ge_K n w; unfold mu at this; omega
theorem slot (l : List Nat) (g : Nat) (k : pw l ≤ 2 ^ g) : Fit 2 1 (l : Multiset Nat) g := by
  refine Fit.enough (by omega) _ _ _ (fun x m => ?_) (by simpa [pw] using k)
  have m' : x ∈ l := by simpa using m
  have := pw_mem _ x m'; have := List.length_pos_of_mem m'
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 (by omega)
theorem K_capped (n w) (h : KK n w ≤ 1024) : KK n w ≤ 2 ^ capped_class (mu n w) := by
  rcases capped_class_spec (mu n w) with ⟨a, c⟩ | ⟨_, c⟩ <;> rw [c]
  · exact K_cap n w ((mu_ge_K n w).trans a)
  · omega
theorem build_capped (n w) (h : KK n w ≤ 1024) : Fit 2 1 (heads n w : Multiset Nat) (capped_class (mu n w)) := slot _ _ (K_capped n w h)
theorem build_my_capped (n w g) (h : KK n w ≤ 1024) (two : 2 ≤ n + w.length) (e : capped_class (mu n w) = g + 1) (s : ∀ x ∈ w, x ≤ 8) : Fit 2 2 (heads n w : Multiset Nat) g := by
  rcases capped_class_spec (mu n w) with ⟨a, c⟩ | ⟨_, c⟩
  · exact build_my n w g ((mu_ge_K n w).trans a) two (c ▸ e) s
  · obtain rfl : g = 9 := by omega
    rw [kraftQ (by omega)]
    refine ⟨fun x m => ?_, by simpa [KK, pw] using h⟩
    have m' : x ∈ heads n w := by simpa using m
    rcases List.mem_append.1 (hd_mem _ _ _ m') with m | m
    · have := s x m; omega
    · rw [List.eq_of_mem_replicate m]; omega
/-- past 1,800 words: two halves at generation 9, each within a walk, one append gives 10; three ranges give 11 -/
theorem halves (n w n' w') (a : n + 8 * pw w + (n' + 8 * pw w') ≤ 4095) (b : n + w.length ≤ n' + w'.length + 1) (b' : n' + w'.length ≤ n + w.length + 1) (c : n + w.length + (n' + w'.length) ≤ 3600) :
    Fit 2 1 (heads n w : Multiset Nat) 9 ∧ Fit 2 1 (heads n' w' : Multiset Nat) 9 ∧ n + w.length ≤ 1800 ∧ n' + w'.length ≤ 1800 ∧ Fit 2 2 {9, 9} 9 ∧ Fit 2 2 {10, 9} 10 := by
  have len : ∀ l : List Nat, l.length ≤ pw l := fun l => by
    induction l with
    | nil => simp
    | cons b u ih => have := Nat.one_le_two_pow (n := b); rw [pw_cons, List.length_cons]; omega
  have := len w; have := len w'
  exact ⟨slot _ _ (class_nine_bound n w _ a (by omega)), slot _ _ (class_nine_bound n' w' (n + 8 * pw w) (by omega) (by omega)), by omega, by omega, by rw [kraftQ (by omega)]; decide, by rw [kraftQ (by omega)]; decide⟩
theorem raise_capped (n n' w w' v j) (p : pw v = pw w + pw w') (a : clsWords n w = j) (b : clsWords n' w' = j) (h1 : 1 ≤ j) (h9 : j ≤ 9) :
    j < clsWords (n + n') v ∧ (j ≤ 7 → n + w.length + (n' + w'.length) ≤ 1024) := by
  have len : ∀ l : List Nat, l.length ≤ pw l := fun l => by
    induction l with
    | nil => simp
    | cons b u ih => have := Nat.one_le_two_pow (n := b); rw [pw_cons, List.length_cons]; omega
  have s : mu n w + mu n' w' ≤ mu (n + n') v + 1 := by unfold mu; omega
  have l1 : n + w.length ≤ 4 * mu n w := by have := len w; unfold mu; omega
  have l2 : n' + w'.length ≤ 4 * mu n' w' := by have := len w'; unfold mu; omega
  have a' : capped_class (mu n w) = j := by unfold clsWords at a; split at a <;> omega
  have b' : capped_class (mu n' w') = j := by unfold clsWords at b; split at b <;> omega
  have c' : capped_class (mu (n + n') v) ≤ clsWords (n + n') v := by
    have := capped_class_spec (mu (n + n') v); have := cl_spec (mu (n + n') v); unfold clsWords; split <;> omega
  have := capped_class_spec (mu n w); have := capped_class_spec (mu n' w'); have := capped_class_spec (mu (n + n') v)
  have := cl_spec (mu n w); have := cl_spec (mu n' w'); have := cl_spec (mu (n + n') v)
  constructor
  · omega
  · omega
/-- classes 8 and 9 can pass the walk; without a cap on actions a list has a rank and no proof -/
theorem raise_capped_fails : (clsWords 1000 [] = 8 ∧ 1800 < 1000 + 1000) ∧ clsWords 2 [] = 0 ∧ clsWords 4 [] = 0 ∧ clsWords 0 (List.replicate 17 8) = 10 ∧ 1024 < KK 0 (List.replicate 17 8) := by decide +kernel
/-- Stamps of classes H, each at most 10, where one of class j takes max(20, 2^j/8) of a budget of 500, pass the Kraft test together with one more object of generation at most 12. -/
theorem hosts (H : Multiset Nat) (u : (H.map fun j => max 20 (2 ^ j / 8)).sum ≤ 500) (l : ∀ j ∈ H, j ≤ 10) (g : Nat) (hg : g ≤ 12) :
    (H.map (2 ^ ·)).sum ≤ 4000 ∧ Fit 2 2 (g ::ₘ H) 12 := by
  have a : (H.map (2 ^ ·)).sum ≤ 8 * (H.map fun j => max 20 (2 ^ j / 8)).sum := by
    rw [← Multiset.sum_map_mul_left]
    exact Multiset.sum_map_le_sum_map _ _ fun j m => by have := l j m; interval_cases j <;> decide
  refine ⟨by omega, ?_⟩
  rw [kraftQ (by omega)]
  refine ⟨fun x m => ?_, ?_⟩
  · rcases Multiset.mem_cons.1 m with rfl | m
    · exact hg
    · have := l x m; omega
  · have := Nat.pow_le_pow_right (by omega : 0 < 2) hg
    rw [Multiset.map_cons, Multiset.sum_cons]; omega
/-- the central object: a bundle that takes t >= cells/4 weighs under 2t, so 500 of t give K <= 1,000 -/
theorem central (n : Nat) (B : List (Nat × Nat)) (h : ∀ b ∈ B, 1 ≤ ex b.1 ∧ b.1 ≤ 4 * b.2) (t : n + (B.map (·.2)).sum ≤ 500) (w : List Nat) (p : pw w = pw (B.map fun b => ex b.1)) :
    Fit 2 1 (heads n w : Multiset Nat) 10 := by
  have : pw (B.map fun b => ex b.1) ≤ 2 * (B.map (·.2)).sum := by
    clear t p
    induction B with
    | nil => simp [pw]
    | cons b B ih =>
      have := ih fun x m => h x (List.mem_cons_of_mem _ m); have hb := h b (by simp); have := ex_wide _ hb.1
      simp only [List.map_cons, pw_cons, List.sum_cons]; omega
  have := mu_ge_K n w
  exact slot _ _ (by unfold mu KK at this; omega)
/-- the share 128 of a class-10 host cannot be halved: at 65, seven hosts weigh over 4,096 and leave room for one object of generation 10 and nothing beside it -/
theorem hosts_wide : 7 * 65 ≤ 500 ∧ 4096 < 7 * 2 ^ 10 ∧ Fit 2 2 (10 ::ₘ Multiset.replicate 7 10) 12 ∧ ¬ Fit 2 2 (0 ::ₘ 10 ::ₘ Multiset.replicate 7 10) 12 := by
  refine ⟨by omega, by omega, ?_, ?_⟩ <;> rw [kraftQ (by omega)] <;> decide
end RankKraft
#print axioms RankKraft.ex_wide
#print axioms RankKraft.ex_top
#print axioms RankKraft.eight
#print axioms RankKraft.eight_weak
#print axioms RankKraft.class_ten_bound
#print axioms RankKraft.class_nine_bound
#print axioms RankKraft.build_capped
#print axioms RankKraft.build_my_capped
#print axioms RankKraft.halves
#print axioms RankKraft.raise_capped
#print axioms RankKraft.raise_capped_fails
#print axioms RankKraft.hosts
#print axioms RankKraft.central
#print axioms RankKraft.hosts_wide
