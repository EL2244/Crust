import Ml87.Glaze.JointTest.Proof.Share.RestsSums
-- A copy of `JointTest.Proof.Share.RestsLink`, cut to what is used here, with no constant changed. It reads a changed constant through its imports.
/-! # The remainder in numbers: the program bounds the sums -/
namespace JointTest.Share.Rest
open Finset

theorem le_prod (μ a : Fin 5 → ℕ) (β β' η r : Deg) :
    (∏ i, ((wick (μ i)).getD (a i) 0 : ℝ)) * fact (diag a) * pairs η / (fact β * fact β' * fact r) ≤
      (∏ i, wt (μ i) (a i) (β i) (β' i) (η i) (r i) : ℕ) := by
  rw [pairs]
  split_ifs with h
  · have e (x : Deg) : (fact x : ℝ) = ∏ i, (fac (x i) : ℝ) := by rw [fact, Nat.cast_prod]; rfl
    simp only [e, Nat.cast_prod, ← prod_mul_distrib, ← prod_div_distrib]
    refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [wt, if_pos (h i)]
    exact le_weight ..
  · simp only [mul_zero, zero_div]; positivity

theorem all_le {μ : Fin 5 → ℕ} (few : μ 0 + μ 1 + μ 2 + μ 3 + μ 4 ≤ 5) (small : singles 0 μ < 2 ^ 96) :
    read μ all ≤ (qsum (fun w => parts.getD w 0 * dig 96 (singles 96 μ) w) 21 : ℚ) := by
  let C (m : ℕ) : Finset (Σ _ : ℕ, N2) := (Iic (2 * m)).sigma fun a => Iic (a, a)
  let r (c : Σ _ : ℕ, N2) : N2 := (c.1, c.1) - c.2
  let G (z : Fin 5 → Σ _ : ℕ, N2) : ℕ := ∏ i, wt (μ i) (z i).1 (0, 0) (0, 0) (z i).2 (r (z i))
  let key (z : Fin 5 → Σ _ : ℕ, N2) : ℕ := size fun i => r (z i)
  have e (b) : singles b μ = ∑ z ∈ Fintype.piFinset fun i => C (μ i), G z * (2 ^ b) ^ key z := by
    simp only [G, key, size, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    rw [← prod_univ_sum (fun i => C (μ i)) fun i c => wt (μ i) c.1 (0, 0) (0, 0) c.2 (r c) * (2 ^ b) ^ ((r c).1 + (r c).2), Fin.prod_univ_five]
    simp only [singles, single_eq]
    rfl
  have bound : ∀ z ∈ Fintype.piFinset fun i => C (μ i), key z < 21 := fun z hz => by
    have h (i) : (r (z i)).1 + (r (z i)).2 ≤ 4 * μ i := by
      have := mem_Iic.1 (mem_sigma.1 (Fintype.mem_piFinset.1 hz i)).1
      simp only [r, Prod.fst_sub, Prod.snd_sub]; omega
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4
    simp only [key, size, Fin.sum_univ_five]; omega
  rw [qsum_eq, e]
  push_cast
  refine le_trans ?_ (read_le _ G key key (range 21) id (fun w => (parts.getD w 0 : ℝ)) (fun w => by exact_mod_cast parts_nonneg w)
    (fun z hz => ⟨mem_range.2 (bound z hz), rfl⟩) (by simpa [e] using small))
  simp only [read, all, conv, mul_sum, Iic_pi]
  refine (pi_sigma _ (fun a => Iic (a, a)) _).trans_le (sum_le_sum fun z hz => ?_)
  have p : (0 : ℝ) ≤ parts.getD (key z) 0 := by exact_mod_cast parts_nonneg _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_prod μ (fun i => (z i).1) 0 0 (fun i => (z i).2) fun i => r (z i)) p)
  rw [← part_eq _ (bound z hz), show fact 0 = 1 from rfl]
  change _ * (_ * (_ * ((part (key z) : ℝ) / fact fun i => r (z i)))) = _
  ring

theorem sg_eq (β : Deg) (i) : (sg (β i) : ℤ) = (skew β i).sign + 1 := by
  rw [sg, skew]
  split_ifs with a b
  · rw [Int.sign_eq_neg_one_of_neg (by omega)]; rfl
  · rw [b, sub_self]; rfl
  · rw [Int.sign_eq_one_of_pos (by omega)]; rfl
theorem gap_eq (β : Deg) (i) : (skew β i).natAbs = gap (β i) := by rw [gap, skew]; omega
/-- An aligned pair is accepted under one sign and one parity. -/
theorem accepted {β β' : Deg} (h : Aligned β β') : ∃ s o, o ≤ 1 ∧ (∀ i, Fits s (β i) (β' i)) ∧ twin β β' = times o (size β) ∧
    accept o (((((kind (β 0) (β' 0)).mul (kind (β 1) (β' 1))).mul (kind (β 2) (β' 2))).mul (kind (β 3) (β' 3))).mul (kind (β 4) (β' 4))) = 1 := by
  obtain ⟨s, fits⟩ : ∃ s, ∀ i, Fits s (β i) (β' i) := by
    rcases h.1 with e | e
    · exact ⟨true, fun i => by have := e i; have := sg_eq β i; have := sg_eq β' i; simp only [Fits, if_true]; omega⟩
    · exact ⟨false, fun i => by have := e i; have := sg_eq β i; have := sg_eq β' i; simp only [Fits, Bool.false_eq_true, if_false]; omega⟩
  have sup := h.2.1
  have one (i) : (if skew β i ≠ 0 then 1 else 0) = min (gap (β i)) 1 := by have := gap_eq β i; split_ifs <;> omega
  rw [card_filter] at sup
  simp only [one, Fin.sum_univ_five] at sup
  have d := h.2.2.1; have d' := h.2.2.2
  simp only [spread, gap_eq, Fin.sum_univ_five] at d d'
  have odd (i) : (Odd (skew β i) ∨ Odd (skew β' i)) ↔ 1 ≤ gap (β i) % 2 + gap (β' i) % 2 := by
    rw [← Int.natAbs_odd, ← Int.natAbs_odd, gap_eq, gap_eq, Nat.odd_iff, Nat.odd_iff]; omega
  rw [twin, if_pos h]
  simp only [odd]
  by_cases o : ∃ i, 1 ≤ gap (β i) % 2 + gap (β' i) % 2
  · refine ⟨s, 1, le_rfl, fits, if_pos o, if_pos ?_⟩
    simp only [Fin.exists_fin_succ, IsEmpty.exists_iff, or_false] at o
    change 1 ≤ gap (β 0) % 2 + gap (β' 0) % 2 ∨ 1 ≤ gap (β 1) % 2 + gap (β' 1) % 2 ∨ 1 ≤ gap (β 2) % 2 + gap (β' 2) % 2 ∨
      1 ≤ gap (β 3) % 2 + gap (β' 3) % 2 ∨ 1 ≤ gap (β 4) % 2 + gap (β' 4) % 2 at o
    simp only [St.mul, kind]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · refine ⟨s, 0, zero_le_one, fits, if_neg o, if_pos ?_⟩
    have n (i) := not_le.1 (not_exists.1 o i)
    have := n 0; have := n 1; have := n 2; have := n 3; have := n 4
    simp only [St.mul, kind]
    exact ⟨by omega, by omega, by omega, by omega⟩

variable (μ : Fin 5 → ℕ)
def sizes (z : Fin 5 → Ch) : ℕ × ℕ × ℕ := (size fun i => (z i).snd, size fun i => (z i).fst, size fun i => (z i).rest)
def mass (s : Bool) (o : ℕ) (z : Fin 5 → Ch) : ℕ := accept o (((((kind (z 0).fst (z 0).snd).mul (kind (z 1).fst (z 1).snd)).mul
  (kind (z 2).fst (z 2).snd)).mul (kind (z 3).fst (z 3).snd)).mul (kind (z 4).fst (z 4).snd)) * ∏ i, (z i).mass s (μ i)
def worth (o : ℕ) (k : ℕ × ℕ × ℕ) : ℝ := (times o k.2.1 * big k.2.1 * big k.1 * parts.getD k.2.2 0 : ℚ)
theorem worth_nonneg (o k) : 0 ≤ worth o k := by
  have := big_nonneg k.1; have := big_nonneg k.2.1; have := parts_nonneg k.2.2
  unfold worth; positivity
variable {μ}
theorem sizes_lt (few : μ 0 + μ 1 + μ 2 + μ 3 + μ 4 ≤ 5) {z} (hz : z ∈ Fintype.piFinset fun i => choices (μ i)) :
    (sizes z).1 < 21 ∧ (sizes z).2.1 < 21 ∧ (sizes z).2.2 < 21 := by
  have h (i) : (z i).snd.1 + (z i).snd.2 ≤ 4 * μ i ∧ (z i).fst.1 + (z i).fst.2 ≤ 4 * μ i ∧ (z i).rest.1 + (z i).rest.2 ≤ 4 * μ i := by
    have := Fintype.mem_piFinset.1 hz i
    simp only [choices, mem_sigma, mem_Iic, Prod.le_def] at this
    simp only [Ch.snd, Ch.fst, Ch.rest, Prod.fst_sub, Prod.snd_sub]; omega
  have := h 0; have := h 1; have := h 2; have := h 3; have := h 4
  simp only [sizes, size, Fin.sum_univ_five]; omega
theorem at_le (few : μ 0 + μ 1 + μ 2 + μ 3 + μ 4 ≤ 5) {s o b} (small : Small s o b μ) :
    ∑ z ∈ Fintype.piFinset fun i => choices (μ i), mass μ s o z * worth o (sizes z) ≤ twinsAt s o b μ := by
  have e (b) : tot (accept o) (five s b μ) = ∑ z ∈ Fintype.piFinset fun i => choices (μ i), mass μ s o z * (2 ^ b) ^ ∑ i, (z i).key := by
    rw [five, tot_five _ (fun i => choices (μ i)) (fun c => kind c.fst c.snd) (fun i c => c.mass s (μ i) * (2 ^ b) ^ c.key)
      (fun i => table s b (μ i)) fun i ψ => tot_table ..]
    simp only [mass, prod_mul_distrib, prod_pow_eq_pow_sum, mul_assoc]
  refine (read_le _ (mass μ s o) (fun z => ∑ i, (z i).key) sizes (range 21 ×ˢ range 21 ×ˢ range 21) (fun k => k.2.2 + 21 * k.2.1 + 441 * k.1)
    (worth o) (worth_nonneg o) (b := b) (fun z hz => ⟨by simpa using sizes_lt few hz, ?_⟩) (by simpa [Small, e] using small)).trans_eq ?_
  · simp only [sizes, size, Ch.key, Fin.sum_univ_five]; omega
  simp only [twinsAt, readTwins, qsum_eq, e, sum_product, worth]
  generalize ∑ z ∈ Fintype.piFinset fun i => choices (μ i), mass μ s o z * (2 ^ b) ^ ∑ i, (z i).key = X
  rw [Rat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · simp [hv]
  rw [Rat.cast_sum]
  refine sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · simp [hu]
  rw [Rat.cast_sum]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · rw [hw]; simp
  · push_cast; rfl

theorem twins_le (few : μ 0 + μ 1 + μ 2 + μ 3 + μ 4 ≤ 5) : read μ (conv twins all) ≤ ∑ z ∈ Fintype.piFinset fun i => choices (μ i),
    (mass μ true 0 z * worth 0 (sizes z) + mass μ true 1 z * worth 1 (sizes z) +
      (mass μ false 0 z * worth 0 (sizes z) + mass μ false 1 z * worth 1 (sizes z))) := by
  simp only [read, all, conv, twins, sum_mul]
  simp only [mul_sum]
  refine (regroup μ fun a γ β η => (∏ i, ((wick (μ i)).getD (a i) 0 : ℝ)) * (fact (diag a) * (twin β (γ - β) * (big (size β) / fact β) *
    (big (size (γ - β)) / fact (γ - β)) * (pairs η * (part (size (diag a - γ - η)) / fact (diag a - γ - η)))))).trans_le
      (sum_le_sum fun z hz => ?_)
  have n (s o) : 0 ≤ mass μ s o z * worth o (sizes z) := mul_nonneg (Nat.cast_nonneg _) (worth_nonneg ..)
  have := n true 0; have := n true 1; have := n false 0; have := n false 1
  change _ * (_ * ((twin (fun i => (z i).fst) (fun i => (z i).snd) : ℝ) * ((big (sizes z).2.1 : ℝ) / fact fun i => (z i).fst) *
    ((big (sizes z).1 : ℝ) / fact fun i => (z i).snd) * (_ * ((part (sizes z).2.2 : ℝ) / fact fun i => (z i).rest)))) ≤ _
  by_cases h : Aligned (fun i => (z i).fst) fun i => (z i).snd
  swap
  · rw [twin, if_neg h]; simp only [Nat.cast_zero, zero_mul, mul_zero]; positivity
  obtain ⟨s, o, o1, fits, tw, acc⟩ := accepted h
  have key := mul_le_mul_of_nonneg_right (le_prod μ (fun i => (z i).1.1.1) (fun i => (z i).fst) (fun i => (z i).snd) (fun i => (z i).2)
    fun i => (z i).rest) (worth_nonneg o (sizes z))
  have m : mass μ s o z = ∏ i, wt (μ i) (z i).1.1.1 (z i).fst (z i).snd (z i).2 (z i).rest := by
    rw [mass, acc, one_mul]; exact prod_congr rfl fun i _ => if_pos (fits i)
  rw [← m] at key
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · rw [tw, worth, part_eq _ (sizes_lt few hz).2.2]
    change _ * (_ * ((times o (sizes z).2.1 : ℝ) * _ * _ * _)) = _
    push_cast; ring
  · obtain rfl | rfl : o = 0 ∨ o = 1 := by omega
    all_goals cases s <;> linarith

theorem of_checked {b k} (h : Checked b k) : read k.μ all ≤ k.all ∧ read k.μ (conv twins all) ≤ k.twins := by
  obtain ⟨few, s₀, a, ⟨s₁, s₂, s₃, s₄⟩, t⟩ := h
  refine ⟨(all_le few s₀).trans (by exact_mod_cast a), (twins_le few).trans ?_⟩
  simp only [sum_add_distrib]
  exact (add_le_add (add_le_add (at_le few s₁) (at_le few s₂)) (add_le_add (at_le few s₃) (at_le few s₄))).trans (by exact_mod_cast t)

end JointTest.Share.Rest
