import NistP.Scalar.Coins
import NistP.Scalar.RecodeSigned

/-!
# Sums of parts of masks: the closed form

The ones of the masks are coins whose values are powers of two, and the question is whether a sum can be
paid exactly.  It can if and only if, for every `v`, its residue modulo `2 ^ v` is at most the total of the
coins below `2 ^ v`.  (Paying with the largest coin first never has to be undone.)
-/
namespace NistP

theorem testBit_carries (a b v : ℕ) :
    (carries a b).testBit v = decide (2 ^ v ≤ a % 2 ^ v + b % 2 ^ v) := by
  have hp : 0 < 2 ^ v := by positivity
  rw [carries, Nat.testBit_xor, Nat.testBit_xor]
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div hp]
  by_cases h : 2 ^ v ≤ a % 2 ^ v + b % 2 ^ v <;> simp only [h, if_true, if_false, decide_true, decide_false] <;>
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ v) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ v) with hb | hb <;>
    simp [ha, hb, Nat.add_mod]

/-- The total of the coins below `2 ^ v`. -/
def below (l : List ℕ) (v : ℕ) : ℕ := (l.map (· % 2 ^ v)).sum

@[simp] theorem below_nil (v : ℕ) : below [] v = 0 := rfl
@[simp] theorem below_cons (S : ℕ) (l : List ℕ) (v : ℕ) : below (S :: l) v = S % 2 ^ v + below l v := by
  simp [below]
@[simp] theorem below_append (l₁ l₂ : List ℕ) (v : ℕ) : below (l₁ ++ l₂) v = below l₁ v + below l₂ v := by
  simp [below]

theorem below_le (l : List ℕ) (v : ℕ) : below l v ≤ l.sum := by
  induction l with
  | nil => simp
  | cons S l ih => have := Nat.mod_le S (2 ^ v); simp only [below_cons, List.sum_cons]; omega

theorem below_eq {l : List ℕ} {v : ℕ} (h : ∀ S ∈ l, S < 2 ^ v) : below l v = l.sum := by
  induction l with
  | nil => simp
  | cons S l ih =>
    rw [below_cons, List.sum_cons, ih fun T hT => h T (List.mem_cons_of_mem _ hT),
      Nat.mod_eq_of_lt (h S List.mem_cons_self)]

theorem sum_mod_eq_below (l : List ℕ) (v : ℕ) : l.sum % 2 ^ v = below l v % 2 ^ v :=
  List.sum_nat_mod l _

theorem testBit_carriesAll (l : List ℕ) (v : ℕ) :
    (carriesAll l).testBit v = decide (2 ^ v ≤ below l v) := by
  induction l with
  | nil => simp [carriesAll]
  | cons S l ih =>
    rw [carriesAll, Nat.testBit_or, ih, testBit_carries, below_cons, sum_mod_eq_below]
    by_cases h : 2 ^ v ≤ below l v
    · simp only [h, decide_true, Bool.or_true]; exact (decide_eq_true (by omega)).symm
    · rw [Nat.mod_eq_of_lt (show below l v < 2 ^ v by omega)]; simp [h]

theorem part_mod_le {X S : ℕ} (h : X &&& S = X) (v : ℕ) : X % 2 ^ v ≤ S % 2 ^ v := by
  rw [← h, Nat.and_mod_two_pow]; exact Nat.and_le_right

theorem sumOfParts_zero (l : List ℕ) : SumOfParts l 0 := by
  induction l with
  | nil => rfl
  | cons S l ih => exact ⟨0, 0, by simp, ih, rfl⟩

theorem sumOfParts_middle {l₁ l₂ : List ℕ} {S N : ℕ} :
    SumOfParts (l₁ ++ S :: l₂) N ↔ SumOfParts (S :: (l₁ ++ l₂)) N := by
  induction l₁ generalizing N with
  | nil => rfl
  | cons T l ih =>
    simp only [List.cons_append, SumOfParts, ih]
    constructor <;> rintro ⟨X, _, h1, ⟨Y, M, h2, h3, rfl⟩, rfl⟩ <;>
      exact ⟨Y, _, h2, ⟨X, M, h1, h3, rfl⟩, by omega⟩

theorem SumOfParts.mod_le {l : List ℕ} {N : ℕ} (h : SumOfParts l N) (v : ℕ) : N % 2 ^ v ≤ below l v := by
  induction l generalizing N with
  | nil => simp [show N = 0 from h]
  | cons S l ih =>
    obtain ⟨X, M, h1, h2, rfl⟩ := h
    have := part_mod_le h1 v
    have := ih h2
    have := Nat.mod_le (X % 2 ^ v + M % 2 ^ v) (2 ^ v)
    rw [below_cons, Nat.add_mod]; omega

theorem le_sum_of_mod_le {l : List ℕ} {N : ℕ} (h : ∀ v, N % 2 ^ v ≤ below l v) : N ≤ l.sum := by
  have := h N
  rw [Nat.mod_eq_of_lt Nat.lt_two_pow_self] at this
  exact this.trans (below_le l N)

private theorem add_pow_part {X S w : ℕ} (h : X &&& S = X) (hS : S < 2 ^ w) :
    (X + 2 ^ w) &&& (S + 2 ^ w) = X + 2 ^ w ∧ X &&& (S + 2 ^ w) = X := by
  have hX : X < 2 ^ w := lt_of_le_of_lt (h ▸ Nat.and_le_right) hS
  have e : ∀ {a}, a < 2 ^ w → a &&& 2 ^ w = 0 := fun ha => by simpa using and_mul_pow_eq_zero ha 1
  rw [← or_eq_add_of_and_eq_zero (e hX), ← or_eq_add_of_and_eq_zero (e hS)]
  exact ⟨by rw [← Nat.or_and_distrib_right, h], by rw [Nat.and_or_distrib_left, h, e hX, Nat.or_zero]⟩

theorem sumOfParts_of_mod_le {l : List ℕ} {N : ℕ} (h : ∀ v, N % 2 ^ v ≤ below l v) : SumOfParts l N := by
  induction hT : l.sum using Nat.strong_induction_on generalizing l N with
  | _ T ih =>
  subst hT
  have hN := le_sum_of_mod_le h
  rcases Nat.eq_zero_or_pos l.sum with h0 | h0
  · rw [show N = 0 by omega]; exact sumOfParts_zero l
  have hne : l ≠ [] := by rintro rfl; simp at h0
  obtain ⟨S, hS, hmax⟩ : ∃ S ∈ l, ∀ T ∈ l, T ≤ S :=
    ⟨l.maximum_of_length_pos (List.length_pos_iff.2 hne), List.maximum_of_length_pos_mem _,
      fun T hT => List.le_maximum_of_length_pos_of_mem hT _⟩
  have hS0 : S ≠ 0 := by
    rintro rfl
    have : l.sum = 0 := List.sum_eq_zero fun T hT => by simpa using hmax T hT
    omega
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hS
  obtain ⟨w, h1, h2⟩ : ∃ w, 2 ^ w ≤ S ∧ S < 2 ^ (w + 1) :=
    ⟨Nat.log 2 S, Nat.pow_log_le_self 2 hS0, Nat.lt_pow_succ_log_self (by norm_num) S⟩
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 2 ^ w := ⟨S - 2 ^ w, by omega⟩
  have h3 : S' < 2 ^ w := by rw [pow_succ] at h2; omega
  have hp : 0 < 2 ^ w := by positivity
  have low : ∀ v ≤ w, ∀ a, (a + 2 ^ w) % 2 ^ v = a % 2 ^ v := fun v hv a => by
    obtain ⟨c, hc⟩ := pow_dvd_pow 2 hv
    rw [hc, Nat.add_mul_mod_self_left]
  have high : ∀ v, w < v → below (S' :: (l₁ ++ l₂)) v = S' + (l₁ ++ l₂).sum := fun v hv => by
    have hv' : 2 ^ (w + 1) ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hv
    rw [below_eq, List.sum_cons]
    intro T hT
    rcases List.mem_cons.1 hT with rfl | hT
    · rw [pow_succ] at hv'; omega
    · have := hmax T (by
        rcases List.mem_append.1 hT with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
      omega
  simp only [List.sum_append, List.sum_cons, below_append, below_cons] at *
  rw [sumOfParts_middle]
  by_cases hw : 2 ^ w ≤ N
  · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 ^ w := ⟨N - 2 ^ w, by omega⟩
    obtain ⟨X, M, a1, a2, rfl⟩ := ih (S' + (l₁.sum + l₂.sum)) (by omega) (l := S' :: (l₁ ++ l₂)) (N := N') (fun v => by
      rcases le_or_gt v w with hv | hv
      · have := h v
        rw [low v hv, low v hv] at this
        simp only [below_cons, below_append]; omega
      · have := Nat.mod_le N' (2 ^ v)
        have := high v hv
        simp only [below_cons, below_append]; omega) (by simp)
    exact ⟨X + 2 ^ w, M, (add_pow_part a1 h3).1, a2, by omega⟩
  · obtain ⟨X, M, a1, a2, rfl⟩ := ih (S' + (l₁.sum + l₂.sum)) (by omega) (l := S' :: (l₁ ++ l₂)) (N := N) (fun v => by
      rcases le_or_gt v w with hv | hv
      · have := h v
        rw [low v hv] at this
        simp only [below_cons, below_append]; omega
      · have := Nat.mod_le N (2 ^ v)
        have := high v hv
        have h4 := h w
        rw [low w le_rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h3] at h4
        have := below_le l₁ w
        have := below_le l₂ w
        simp only [below_cons, below_append]; omega) (by simp)
    exact ⟨X, M, (add_pow_part a1 h3).2, a2, rfl⟩

/-- STATUS: A number is a sum of one part of each mask exactly if, for every `v`, its residue modulo
`2 ^ v` is at most the sum of the masks' residues. -/
theorem sumOfParts_iff (l : List ℕ) (N : ℕ) :
    SumOfParts l N ↔ ∀ v, N % 2 ^ v ≤ (l.map (· % 2 ^ v)).sum :=
  ⟨fun h => h.mod_le, sumOfParts_of_mod_le⟩

theorem and_eq_left_iff {a b : ℕ} : a &&& b = a ↔ ∀ v, a.testBit v = true → b.testBit v = true := by
  constructor
  · intro h v hv
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at hv; exact hv.2
  · intro h
    apply Nat.eq_of_testBit_eq; intro v
    rw [Nat.testBit_and]
    cases hv : a.testBit v
    · rfl
    · simp [h v hv]

/-- STATUS: The closed form.  `N` is a sum of one part of each mask exactly if it is at most the sum `T` of
the masks and adding `N` and `T - N` carries only into bit positions into which adding up the masks carries. -/
theorem payable_iff (l : List ℕ) (N : ℕ) : payable l N = true ↔ SumOfParts l N := by
  rw [sumOfParts_iff]
  simp only [payable, fitsPurse, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, and_eq_left_iff,
    testBit_carries, testBit_carriesAll, decide_eq_true_eq]
  change _ ↔ ∀ v, N % 2 ^ v ≤ below l v
  have key : N ≤ l.sum → ∀ v, (2 ^ v ≤ N % 2 ^ v + (l.sum - N) % 2 ^ v → 2 ^ v ≤ below l v) ↔
      N % 2 ^ v ≤ below l v := fun hN v => by
    have hp : 0 < 2 ^ v := by positivity
    have h1 := sum_mod_eq_below l v
    have h2 := Nat.add_mod N (l.sum - N) (2 ^ v)
    rw [show N + (l.sum - N) = l.sum by omega, h1] at h2
    have h3 := Nat.mod_lt N hp
    have h4 := Nat.mod_lt (l.sum - N) hp
    by_cases hb : 2 ^ v ≤ below l v
    · simp only [hb, implies_true, true_iff]; omega
    · rw [Nat.mod_eq_of_lt (show below l v < 2 ^ v by omega)] at h2
      by_cases hc : 2 ^ v ≤ N % 2 ^ v + (l.sum - N) % 2 ^ v
      · rw [Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)] at h2
        simp only [hc, hb, forall_const, false_iff]; omega
      · rw [Nat.mod_eq_of_lt (show N % 2 ^ v + (l.sum - N) % 2 ^ v < 2 ^ v by omega)] at h2
        simp only [hc, false_imp_iff, true_iff]; omega
  exact ⟨fun h v => (key h.1 v).1 (h.2 v),
    fun h => ⟨le_sum_of_mod_le h, fun v => (key (le_sum_of_mod_le h) v).2 (h v)⟩⟩

end NistP
