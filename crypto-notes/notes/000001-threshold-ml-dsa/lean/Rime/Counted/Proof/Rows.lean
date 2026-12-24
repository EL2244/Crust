import Rime.Counted.Numbers
import Rime.Counted.Proof.Ratio
set_option exponentiation.threshold 400
namespace Rime.Counted.Numbers
open Rime
variable {x : Caps} {y : Prices} {c : ℕ → ℕ} {m e : ℕ}
def top (K m : ℕ) (y : Prices) (c : ℕ → ℕ) : ℕ := let bit := y.g / 1088 + 1
  priced y c 8 + (2 ^ m + 2) * (priced y c 20 + 2 ^ 23 * (c 30 + c 31 * bit + c 32 * 2 ^ 23) + 2 ^ 14 * (c 33 + c 34 * y.g + c 35 * 2 ^ 15 * bit)) +
    2 ^ 64 * K * 2 ^ 9 * priced y c 36
theorem own_top (h : Within x m) : ownSteps x y c ≤ top x.ρ.K m y c := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have : x.tries + 1 ≤ 2 ^ 9 := h₃
  unfold ownSteps top; dsimp only; gcongr
def dear (e : ℕ) : Prices := ⟨2 ^ 24, 2 ^ 32, 2 ^ 40, 2 ^ 32, 2 ^ 28, 2 ^ e, 2 ^ e, 2 ^ 20⟩
def worst (K m e h : ℕ) (c : ℕ → ℕ) : ℕ :=
  top K m (dear e) c + 2 ^ h * (c 54 + c 55 * 2 ^ e) + 2 ^ (h + 13) * (c 56 + c 57 * (2 ^ e / 1088 + 1))
theorem most_worst (h : Within x m) (d : Priced y e) (q : ℕ) : most x y q c ≤ worst x.ρ.K m e q c := by
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈⟩ := d
  have p (j) : priced y c j ≤ priced (dear e) c j := by unfold priced dear; dsimp only; gcongr
  have t : top x.ρ.K m y c ≤ top x.ρ.K m (dear e) c := by
    have := p 8; have := p 20; have := p 36
    unfold top; dsimp only [dear] at *; gcongr
  have := (own_top (y := y) (c := c) h).trans t
  unfold most worst; gcongr
def Free (K i : ℕ) (c : ℕ → ℕ) : Prop := let A := 2 ^ 23 * c 31 + 2 ^ 29 * c 35
  (∀ j ∈ [8, 9, 11, 12, 13, 14, 15, 16, 21, 22, 32, 38, 39, 40, 41, 42, 44], c j = 0) ∧ c 10 ≤ 5 ∧ c 23 ≤ 1 ∧ c 24 ≤ 5 ∧ c 25 ≤ 2 ^ 9 ∧
  c 26 ≤ 2 ^ 22 ∧ c 28 ≤ 2 ^ 21 ∧ c 20 + 2 ^ 23 * c 30 + 2 ^ 14 * c 33 + A ≤ 2 ^ 44 ∧ c 27 + 2 ^ 14 * c 34 + (A / 1088 + 1) ≤ 2 ^ 32 ∧
  (if i < 3 then c 36 + c 37 + c 43 = 0 else K * c 36 ≤ 2 ^ 38 ∧ K * c 37 ≤ 2 ^ 20 ∧ K * c 43 ≤ 2 ^ 24) ∧
  c 4 + c 5 * 2 + c 6 + c 7 * K < 2 ^ 30 ∧ c 5 + c 6 + c 7 * K < 2 ^ 29 - 2 ^ 21 ∧
  c 4 + c 5 * (2 ^ 72 + 1) + c 7 * (2 ^ 64 * K) < 2 ^ 100
instance {K i} : Decidable (Free K i c) := by unfold Free; infer_instance
theorem Free.top {K i} (h : Free K i c) : Numbers.top K m y c ≤ 5 * y.κ₀ +
    (2 ^ m + 2) * (2 ^ 44 + y.κ₁ + 5 * y.κ₂ + 2 ^ 9 * y.μ + 2 ^ 22 * y.ψ + 2 ^ 32 * y.g + 2 ^ 21 * y.ζ) +
    if i < 3 then 0 else 2 ^ 80 * (2 ^ 31 + 2 ^ 13 * y.γ + 2 ^ 17 * y.g) := by
  obtain ⟨z, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, -⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at z
  simp only [Numbers.top, priced, Nat.reduceAdd, z, zero_mul, zero_add, add_zero]
  refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h₁) (Nat.mul_le_mul_left _ ?_)) ?_
  · have a₂ := Nat.mul_le_mul_right y.κ₁ h₂; have a₃ := Nat.mul_le_mul_right y.κ₂ h₃; have a₄ := Nat.mul_le_mul_right y.μ h₄
    have a₅ := Nat.mul_le_mul_right y.ψ h₅; have a₆ := Nat.mul_le_mul_right y.ζ h₆; have a₈ := Nat.mul_le_mul_right y.g h₈
    generalize hA : 2 ^ 23 * c 31 + 2 ^ 29 * c 35 = A at *
    have b : A * (y.g / 1088) ≤ (A / 1088 + 1) * y.g := calc
      _ ≤ (A / 1088 + 1) * 1088 * (y.g / 1088) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
    have e : 2 ^ 23 * (c 30 + c 31 * (y.g / 1088 + 1)) + 2 ^ 14 * (c 33 + c 34 * y.g + c 35 * 2 ^ 15 * (y.g / 1088 + 1)) =
        2 ^ 23 * c 30 + 2 ^ 14 * c 33 + A + A * (y.g / 1088) + 2 ^ 14 * c 34 * y.g := by rw [← hA]; ring
    rw [Nat.add_assoc _ (2 ^ 23 * _), e]
    rw [Nat.add_mul, Nat.add_mul] at a₈; omega
  split_ifs at h₉ ⊢
  · obtain ⟨a, b, d⟩ : c 36 = 0 ∧ c 37 = 0 ∧ c 43 = 0 := by omega
    simp [a, b, d]
  · have b := Nat.mul_le_mul_right y.γ h₉.2.1; have d := Nat.mul_le_mul_right y.g h₉.2.2; have a := h₉.1
    rw [show 2 ^ 64 * K * 2 ^ 9 * (c 36 + c 37 * y.γ + c 43 * y.g) = 2 ^ 73 * (K * c 36 + K * c 37 * y.γ + K * c 43 * y.g) by ring]; omega
theorem Free.room {i} (h : Free x.ρ.K i c) (w : Within x m) (hm : 64 ≤ m ∧ m ≤ 72) : Counted.room x c < 2 ^ 100 ∧ upkeep x c < 2 ^ (m + 29) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a, b, d⟩ := h
  refine ⟨lt_of_le_of_lt ?_ d, ?_⟩
  · have := w.1.trans (Nat.pow_le_pow_right (by decide) hm.2); have := w.2.1
    unfold Counted.room; gcongr
  replace hm := hm.1
  have q : x.W.qS ≤ 2 ^ m := w.2.1.trans (Nat.pow_le_pow_right (by decide) hm)
  have big : 2 ^ 64 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have u : upkeep x c ≤ c 4 + c 5 + (c 5 + c 6 + c 7 * x.ρ.K) * 2 ^ m := by
    have := Nat.mul_le_mul_left (c 5) w.1; have := Nat.mul_le_mul_left (c 6) w.1; have := Nat.mul_le_mul_left (c 7 * x.ρ.K) q
    unfold upkeep Counted.room; nlinarith
  have v := Nat.mul_le_mul_right (2 ^ m) b.le
  rw [pow_add]; omega
theorem call_of {ρ i j n p u k} (h : units (table ρ i) 100 0 j (8 * n + 1) p = u ∧ units (table ρ i) 100 1 j (8 * n + 1) p = u + k) :
    Call ρ i j n p u k := fun g => by
  have lin (c : ℕ → ℕ) (w) : ∃ a b, ∀ g, units c 100 g j w p = a + b * g := by
    have s (f : ℕ → ℕ → ℕ) (l : ∀ t, ∃ a b, ∀ g, f t g = a + b * g) (n) : ∃ a b, ∀ g, ∑ t ∈ Finset.range n, f t g = a + b * g := by
      induction n with
      | zero => exact ⟨0, 0, fun _ => by simp⟩
      | succ n ih => obtain ⟨a, b, e⟩ := ih; obtain ⟨a', b', e'⟩ := l n; exact ⟨a + a', b + b', fun g => by rw [Finset.sum_range_succ, e, e']; ring⟩
    obtain ⟨a, b, e⟩ := s (fun t g => let d (n : ℕ) := c (60 + 80 * j + (4 + 12 * t + n)); let m := min w (d 1)
        if w < d 0 then 0 else d 2 + d 3 * m + (d 4 + d 5 * m + d 6 * 100) * 100 + d 7 * g + (d 8 + d 9 * 100 + d 10 * g) * (p - 1)) (fun t => by
      dsimp only; split_ifs
      · exact ⟨0, 0, fun _ => by simp⟩
      · exact ⟨_ + _ + _ + (c (60 + 80 * j + (4 + 12 * t + 8)) + c (60 + 80 * j + (4 + 12 * t + 9)) * 100) * (p - 1),
          c (60 + 80 * j + (4 + 12 * t + 7)) + c (60 + 80 * j + (4 + 12 * t + 10)) * (p - 1), fun g => by
            rw [Nat.add_assoc _ (_ * g), Nat.add_assoc _ (_ * (p - 1))]; congr 1; ring⟩) 6
    exact ⟨c (60 + 80 * j + 0) * w + c (60 + 80 * j + 1) * w * w.size + a, c (60 + 80 * j + 2) * ((w + c (60 + 80 * j + 3)) / 1088) + b,
      fun g => (congrArg (_ + ·) (e g)).trans (by dsimp only; ring)⟩
  obtain ⟨a, b, e⟩ := lin (table ρ i) (8 * n + 1)
  simp only [e] at h ⊢
  obtain ⟨rfl, rfl⟩ : a = u ∧ b = k := by omega
  rfl
theorem ratio_of {ρ i j k} (h : Good (table ρ i) j (if j = 0 then 168 else 136) (if j = 0 then 2 else 1) k) : Ratio ρ i j k :=
  fun n hn p => h.ratio (by split_ifs <;> simp) n hn p
theorem free : ∀ ρ ∈ Rime.rows, ∀ i < 5, Free ρ.K i (table ρ i) := by decide +kernel
theorem rows_hold : Rows := by
  refine ⟨fun x y h => ⟨fun m hm w => ⟨fun i hi => (own_top w).trans (free _ h i hi).top, fun i hi => (free _ h i hi).room w (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega)⟩, fun r hr w d i hi => (most_worst w d _).trans ?_⟩,
    by decide +kernel, fun ρ h => ?_, fun ρ h e => ?_, fun ρ h e => ?_, fun ρ h => ?_, fun ρ h r hr e => ⟨ratio_of ?_, ratio_of ?_⟩⟩
  · clear w d; revert i r; generalize x.ρ = ρ at h; revert ρ; decide +kernel
  · refine ⟨call_of ?_, call_of ?_, call_of ?_, call_of ?_, call_of ?_, call_of ?_, call_of ?_, call_of ?_, call_of ?_, call_of ?_⟩ <;>
      (revert ρ; decide +kernel)
  · refine ⟨call_of ?_, call_of ?_, call_of ?_, call_of ?_, call_of ?_, call_of ?_, call_of ?_⟩ <;> (revert ρ; decide +kernel)
  · refine ⟨call_of ?_, call_of ?_, call_of ?_, call_of ?_, call_of ?_, call_of ?_, call_of ?_⟩ <;> (revert ρ; decide +kernel)
  · refine ⟨fun i hi => ratio_of ?_, ratio_of ?_, ratio_of ?_, ratio_of ?_, ratio_of ?_, ratio_of ?_⟩
    · revert i ρ; decide +kernel
    all_goals revert ρ; decide +kernel
  all_goals revert r ρ; decide +kernel
end Rime.Counted.Numbers
