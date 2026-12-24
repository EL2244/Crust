import DepthBound.Accumulate
/-! The distance between two runs, when the vectors removed from one of them fall into groups. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {B ι : Type} [Fintype B]

theorem drift (I : Finset ι) (T : ℕ → (B → ℂ) →+ (B → ℂ)) (con : ∀ s v, nm (T s v) ≤ nm v) (d : ℕ → B → ℂ)
    (e : ℕ → ι → B → ℂ) (E : ℕ → ι → B → Prop) (n : ℕ) (d0 : d 0 = 0)
    (run : ∀ s < n, d (s + 1) = T s (d s) + ∑ γ ∈ I, e s γ) (on : ∀ s γ, On (E s γ) (e s γ))
    (keep : ∀ s γ v, On (fun x => ∃ s' < s, E s' γ x) v → On (fun x => ∃ s' < s, E s' γ x) (T s v))
    (once : ∀ s s' γ x, E s γ x → E s' γ x → s = s') :
    nm (d n) ≤ ∑ γ ∈ I, √(∑ s ∈ range n, nm (e s γ) ^ 2) := by
  have main : ∀ m ≤ n, ∃ χ : ι → B → ℂ, d m = ∑ γ ∈ I, χ γ ∧
      ∀ γ, On (fun x => ∃ s' < m, E s' γ x) (χ γ) ∧ nm (χ γ) ^ 2 ≤ ∑ s ∈ range m, nm (e s γ) ^ 2 := fun m => by
    induction m with
    | zero => exact fun _ => ⟨fun _ => 0, by simp [d0], fun _ => ⟨fun _ k => absurd rfl k, by simp [nm_zero]⟩⟩
    | succ m ih =>
      intro le
      obtain ⟨χ, a, k⟩ := ih (Nat.le_of_succ_le le)
      refine ⟨fun γ => T m (χ γ) + e m γ, by rw [run m le, a, map_sum, sum_add_distrib], fun γ => ⟨fun x c => ?_, ?_⟩⟩
      · by_cases z : e m γ x = 0
        · obtain ⟨s, lt, b⟩ := keep m γ _ (k γ).1 x fun z' => c (by simp only [Pi.add_apply, z, z', add_zero])
          exact ⟨s, lt.trans (Nat.lt_succ_self m), b⟩
        · exact ⟨m, Nat.lt_succ_self m, on m γ x z⟩
      · rw [nm_disj (Q := E m γ) (fun x c b => by
          obtain ⟨s, lt, b'⟩ := keep m γ _ (k γ).1 x c
          exact lt.ne (once _ _ _ _ b' b)) (on m γ), sum_range_succ]
        exact add_le_add ((pow_le_pow_left₀ (nm_nonneg _) (con _ _) 2).trans (k γ).2) le_rfl
  obtain ⟨χ, a, k⟩ := main n le_rfl
  exact a ▸ (nm_sum I χ).trans (sum_le_sum fun γ _ => Real.le_sqrt_of_sq_le (k γ).2)

/-- A contraction that does not enter N does not raise its weight. -/
theorem cut_keep (T : (B → ℂ) →+ (B → ℂ)) (con : ∀ v, nm (T v) ≤ nm v) {N : B → Prop}
    (k : ∀ v, On (fun x => ¬ N x) v → On (fun x => ¬ N x) (T v)) (v : B → ℂ) : nm (cut N (T v)) ≤ nm (cut N v) := by
  have z : cut N (T (cut (fun x => ¬ N x) v)) = 0 := funext fun x => by
    by_contra c
    have a := cut_on N _ x c
    exact k _ (cut_on _ v) x (fun z => c (by simp [cut, z])) a
  conv_lhs => rw [← cut_split N v, map_add, cut_add, z, add_zero]
  exact (cut_le _ _).trans (con _)

/-- A vector that lies in exactly one of the E i at each point is the sum of its parts. -/
theorem sum_cut (I : Finset ι) {E : ι → B → Prop} {v : B → ℂ} (cover : On (fun x => ∃ i ∈ I, E i x) v)
    (uq : ∀ i ∈ I, ∀ j ∈ I, ∀ x, E i x → E j x → i = j) : ∑ i ∈ I, cut (E i) v = v := by
  funext x
  by_cases c : v x = 0
  · simp [cut, c]
  · obtain ⟨i, m, g⟩ := cover x c
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (f := fun c => cut (E c) v x) i m
      fun j mj ne => if_neg fun g' => ne (uq _ mj _ m _ g' g)]
    exact if_pos g

end DepthBound
