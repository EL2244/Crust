import Pick.Statement

/-! # The ranked pick: the linear rule and the masks -/
noncomputable section
namespace Pick
open Classical Finset

/-- The running count of bits up to `k`. -/
private lemma count_bounds {J : ℕ} (b : Fin J → ℤ) (hb : ∀ j, b j = 0 ∨ b j = 1) (k : Fin J) :
    0 ≤ ∑ j ∈ univ.filter (· ≤ k), b j ∧ ∑ j ∈ univ.filter (· ≤ k), b j ≤ J := by
  have h01 : ∀ j, 0 ≤ b j ∧ b j ≤ 1 := fun j => by rcases hb j with h | h <;> simp [h]
  refine ⟨sum_nonneg fun j _ => (h01 j).1, ?_⟩
  calc ∑ j ∈ univ.filter (· ≤ k), b j ≤ ∑ j ∈ univ.filter (· ≤ k), (1 : ℤ) :=
        sum_le_sum fun j _ => (h01 j).2
    _ = ((univ.filter (· ≤ k)).card : ℤ) := by simp
    _ ≤ J := by exact_mod_cast (card_le_univ _).trans (by simp)

private lemma count_pos {J : ℕ} (b : Fin J → ℤ) (hb : ∀ j, b j = 0 ∨ b j = 1) (k : Fin J) (hk : b k = 1) :
    1 ≤ ∑ j ∈ univ.filter (· ≤ k), b j := by
  have h01 : ∀ j, 0 ≤ b j := fun j => by rcases hb j with h | h <;> simp [h]
  have hmem : k ∈ univ.filter (· ≤ k) := by simp
  rw [← hk]
  exact single_le_sum (fun j _ => h01 j) hmem

/-- The count at a later index with bit one is larger. -/
private lemma count_lt {J : ℕ} (b : Fin J → ℤ) (hb : ∀ j, b j = 0 ∨ b j = 1) {k k' : Fin J} (hkk : k < k')
    (hk' : b k' = 1) : ∑ j ∈ univ.filter (· ≤ k), b j < ∑ j ∈ univ.filter (· ≤ k'), b j := by
  have h01 : ∀ j, 0 ≤ b j := fun j => by rcases hb j with h | h <;> simp [h]
  have hsub : insert k' (univ.filter (· ≤ k)) ⊆ univ.filter (· ≤ k') := by
    intro j hj
    simp only [mem_insert, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hj with rfl | hj
    · exact le_rfl
    · exact hj.trans hkk.le
  have hnot : k' ∉ univ.filter (· ≤ k) := by simp [not_le.mpr hkk]
  calc ∑ j ∈ univ.filter (· ≤ k), b j < ∑ j ∈ insert k' (univ.filter (· ≤ k)), b j := by
        rw [sum_insert hnot, hk']; omega
    _ ≤ ∑ j ∈ univ.filter (· ≤ k'), b j := sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => h01 j

theorem rule_zero_iff {J : ℕ} (b : Fin J → ℤ) (i : ℤ) (hb : ∀ j, b j = 0 ∨ b j = 1) (hi : i ≤ J) (k : Fin J) :
    rule b i k = 0 ↔ b k = 1 ∧ ∑ j ∈ univ.filter (· ≤ k), b j = i := by
  have hS := count_bounds b hb k
  have hJ : (1 : ℤ) ≤ J := by exact_mod_cast k.pos
  unfold rule
  rcases hb k with h | h
  · simp only [h, sub_zero, mul_one]
    constructor
    · intro h0; omega
    · rintro ⟨h1, _⟩; omega
  · simp only [h, sub_self, mul_zero, add_zero, true_and]
    omega

theorem linearRule : LinearRule := by
  intro J b i hb hi1 hiJ
  have hkey := rule_zero_iff b i hb hiJ
  refine ⟨hkey, ?_, ?_⟩
  · intro k k' h h'
    rw [hkey] at h h'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := count_lt b hb hlt h'.1; omega
    · have := count_lt b hb hlt h.1; omega
  · intro P hP k
    have hS := count_bounds b hb k
    have hbd : |rule b i k| < P := by
      unfold rule
      rcases hb k with h | h
      · simp only [h, sub_zero, mul_one]
        rw [abs_lt]; constructor <;> omega
      · have := count_pos b hb k h
        simp only [h, sub_self, mul_zero, add_zero]
        rw [abs_lt]; constructor <;> omega
    constructor
    · intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      exact Int.eq_zero_of_abs_lt_dvd h0 hbd
    · intro h0; rw [h0]; simp

theorem rulePicks : RulePicks := by
  intro J a V i k
  have hb : ∀ j, (fun j => if j ∈ a.passes V then (1 : ℤ) else 0) j = 0 ∨
      (fun j => if j ∈ a.passes V then (1 : ℤ) else 0) j = 1 := fun j => by
    by_cases h : j ∈ a.passes V <;> simp [h]
  have hiJ : ((i.val + 1 : ℕ) : ℤ) ≤ J := by exact_mod_cast i.isLt
  rw [show ((i.val : ℤ) + 1) = ((i.val + 1 : ℕ) : ℤ) by push_cast; ring] at *
  rw [rule_zero_iff _ _ hb hiJ k]
  have hcount : ∑ j ∈ univ.filter (· ≤ k), (if j ∈ a.passes V then (1 : ℤ) else 0) =
      (a.place V k : ℤ) := by
    rw [sum_boole]
    unfold Attempt.place
    congr 2
    ext j; simp [and_comm]
  rw [hcount]
  unfold Attempt.Picks
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by exact_mod_cast h2⟩
    by_contra hk; simp [hk] at h1
  · rintro ⟨h1, h2⟩
    exact ⟨by simp [h1], by exact_mod_cast h2⟩

/-- A uniform mask carries every value to a uniform one. -/
private lemma unif_map_add {α : Type} [Fintype α] [Nonempty α] [AddCommGroup α] (x : α) :
    (PMF.uniformOfFintype α).map (x + ·) = PMF.uniformOfFintype α := by
  ext v
  rw [PMF.map_apply, tsum_eq_single (v - x)]
  · simp
  · intro r hr
    have : v ≠ x + r := fun h => hr (by rw [h]; abel)
    simp [this]

theorem masks : Masks := by
  intro J P _ law
  congr 1
  funext x
  rw [show (fun r => (x, x + r)) = (fun v => (x, v)) ∘ (x + ·) from rfl, ← PMF.map_comp, unif_map_add]

end Pick
