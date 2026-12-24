import LowerBounds.Copies.Statement.Robust
import LowerBounds.Copies.Proof.Twin
import LowerBounds.Copies.Proof.Count
/-! # Twin runs with the worlds written out -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common Finset
open scoped ENNReal

theorem two_mul_le (x y : ℝ≥0∞) : 2 * (x * y) ≤ x * x + y * y := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  rcases eq_or_ne y ⊤ with rfl | hy
  · simp
  lift x to NNReal using hx
  lift y to NNReal using hy
  have : (2 : ℝ) * (x * y) ≤ x * x + y * y := by nlinarith [sq_nonneg ((x : ℝ) - y)]
  exact_mod_cast this

theorem sq_mean_le {α : Type} (p : PMF α) (φ : α → ℝ≥0∞) : mean p φ ^ 2 ≤ mean p fun a => φ a * φ a := by
  have h1 : 2 * mean p φ ^ 2 = mean p fun a => mean p fun b => 2 * (φ a * φ b) := by
    simp only [mean_mul, sq, mul_comm (φ _) (mean p φ)]
  have h2 : (mean p fun a => mean p fun b => φ a * φ a + φ b * φ b) = 2 * mean p fun a => φ a * φ a := by
    simp only [mean_add, mean_const, two_mul]
  refine (ENNReal.mul_le_mul_iff_right (a := 2) (by simp) (by simp)).1 ?_
  rw [h1, ← h2]
  exact mean_mono fun a _ => mean_mono fun b _ => two_mul_le _ _

variable {Ω K ι St In Out W W' : Type} {ℓ : ℕ} (S : Prepared Ω K ι St In Out ℓ)

theorem Prepared.lone_congr (π : Worlds ι W) (π' : Worlds ι W') (B : K → W → List (Option Out) → In)
    (B' : K → W' → List (Option Out) → In) (quiet : In) (n : ℕ) (i : ι)
    (h : ∀ t j, π.world t j = π.world t i ↔ π'.world t j = π'.world t i)
    (hB : ∀ k t, B k (π.world t i) = B' k (π'.world t i)) (ω : Ω) :
    S.lone π B quiet n i ω = S.lone π' B' quiet n i ω := by
  have h1 : ∀ l : List Out, π.heard S.net.who i l = π'.heard S.net.who i l := fun l => by
    simp only [Worlds.heard, h]
  have h2 : π.alone S.net.who (B (S.record ω)) quiet i = π'.alone S.net.who (B' (S.record ω)) quiet i := by
    funext l; simp only [Worlds.alone, h, h1, hB]
  simp only [Prepared.lone, h1, h2]

theorem twoSets : TwoSets := by
  intro Ω K ι St In Out ℓ n S U U' β β' quiet i j φ hk hd hi hj h1 h2
  unfold Prepared.Falls
  intro B
  have hj' : j ∉ U := fun h => Set.disjoint_left.1 hd h hj
  have e1 : ∀ ω, S.lone (Prepared.sets U U') B quiet n i ω = S.among U β quiet n i ω := fun ω =>
    S.lone_congr _ _ _ _ quiet n i (fun t x => by
      by_cases hx : x ∈ U <;> by_cases hx' : x ∈ U' <;> simp [Prepared.sets, hi, hx, hx'])
      (fun k t => by simp [B, Prepared.sets, hi]) ω
  have e2 : ∀ ω, S.lone (Prepared.sets U U') B quiet n j ω = S.among U' β' quiet n j ω := fun ω =>
    S.lone_congr _ _ _ _ quiet n j (fun t x => by
      have : x ∈ U → x ∉ U' := fun h => Set.disjoint_left.1 hd h
      by_cases hx : x ∈ U <;> by_cases hx' : x ∈ U' <;> simp_all [Prepared.sets])
      (fun k t => by simp [B, Prepared.sets, hj, hj']) ω
  refine (sq_mean_le _ φ).trans (le_trans (mean_mono fun ω _ => ?_)
    (twin _ _ _ _ _ _ _ ℓ n S _ B quiet i j (by simp [Prepared.sets, hi, hj, hj']) hk
      (fun ω c z h => h1.2 ω c z (by rw [e1] at h; exact h)) fun ω c z h => h2.2 ω c z (by rw [e2] at h; exact h)))
  rw [e1, e2]
  exact mul_le_mul' (h1.1 ω) (h2.1 ω)

theorem restarts : Restarts := by
  intro Ω K G St In Out _ ℓ n a d S β quiet φ hk h
  refine ⟨fun D A D' A' hD hA hD' hA' hd => twoSets _ _ _ _ _ _ ℓ n S _ _ _ _ quiet _ _ φ hk hd rfl rfl
    (h D A false hD hA) (h D' A' true hD' hA'), fun hg => ?_⟩
  obtain ⟨D, -, hD⟩ := exists_subset_card_eq (s := (univ : Finset G)) (n := min (d false) (Fintype.card G)) (by simp)
  obtain ⟨D', h1, hD'⟩ := exists_subset_card_eq (s := univ \ D) (n := min (d true) #(univ \ D)) (by simp)
  obtain ⟨A, h2, hA⟩ := exists_subset_card_eq (s := (univ \ D) \ D') (n := min a #((univ \ D) \ D')) (by simp)
  have c1 := card_sdiff_of_subset (subset_univ D)
  have c2 := card_sdiff_of_subset h1
  have c3 := card_sdiff_of_subset h2
  rw [card_univ] at c1
  refine ⟨D, A, D', ((univ \ D) \ D') \ A, by omega, by omega, by omega, by omega, Set.disjoint_left.2 ?_⟩
  rintro (⟨x, _ | _⟩ | b) hp hp' <;> simp only [running, Set.mem_ofPred_eq] at hp hp'
  · simp [hp.1, hp.2, hp'.1] at hp'
  · exact (mem_sdiff.1 (h1 hp')).2 hp
  · simp_all
end LowerBounds.Copies
