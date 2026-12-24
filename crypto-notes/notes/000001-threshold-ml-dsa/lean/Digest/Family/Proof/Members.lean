import Digest.Family.Statement
import Digest.Proof.Decode

/-! # The three members -/

namespace Digest.Family

open Finset Matrix

/-- The middles of the ring form's bounds add to 256 * (5 * 827 + 5 * 511 + 128) = 1745408. -/
theorem ring_halves (limit : ℕ) (a g : Fin 1) : ∑ v, half ((ring limit).bound a g v) = 1745408 := by
  show ∑ v : Fin 4096, half (if v.val % 16 < 5 then 1654 else if v.val % 16 < 10 then 1022 else
    if v.val % 16 = 10 then 255 else 0) = 1745408
  decide +kernel

theorem ring_room (limit : ℕ) : Room (ring limit) := fun c g u => by
  have : (ring limit).bound c g u ≤ 1654 := by dsimp only; split_ifs <;> omega
  show Λ * (_ + 1) ≤ P
  rw [Λ_eq, P_eq]; omega

/-- Slack of a ring member, in numbers. -/
theorem ring_slack (limit a b : ℕ) : Slack { ring limit with ρ := a, ρ' := b } ↔
    2 * (limit * 6 * 1745408 + 4096 * half a + half b) < 41813657675 := by
  have e : ∀ g : Fin 1, (2 * (limit * 6 * ∑ c : Fin 1, ∑ v, half ((ring limit).bound c g v) +
      1 * 4096 * 1 * half a + half b) < Λ ↔ 2 * (limit * 6 * 1745408 + 4096 * half a + half b) < 41813657675) :=
    fun g => by rw [Fin.sum_univ_one, ring_halves, Λ_eq]
  exact ⟨fun h => (e 0).1 (h 0), fun h g => (e g).2 h⟩

theorem members : Members := by
  have hΛ := Λ_eq
  have hP := P_eq
  refine ⟨⟨fun c g u => ?_, fun g => ?_⟩, fun limit => ⟨ring_room limit, ?_, ring_room limit, ?_⟩⟩
  · have : Digest.bound c g ≤ 1654 := by fin_cases c <;> fin_cases g <;> simp [Digest.bound]
    show Λ * (Digest.bound c g + 1) ≤ P
    rw [hΛ, hP]; omega
  · have : ∑ a : Fin 2, half (Digest.bound a g) ≤ 1338 := by revert g; decide
    show 2 * (4096 * 6 * ∑ a : Fin 2, ∑ _v : Fin 256, half (Digest.bound a g) + 16 * 256 * 1 * half ρ + half ρ) < Λ
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum, show half ρ = 2097947 from rfl]
    omega
  · refine (ring_slack limit 25590 67084670).trans ?_
    unfold half; omega
  · refine (ring_slack limit 4195894 17173431230).trans ?_
    unfold half; omega

theorem allowance_module (t : Digest.Row) (g : Fin 6) (u : Fin 256) :
    allowance module t g u = if Used t g then some ρ else none := by
  rcases t with t | c
  · simp [allowance, Used]
  · have : Digest.bound c g = 0 ↔ ¬ Used (.inr c) g := by revert c g; decide
    simp only [allowance, this]
    split_ifs <;> rfl

theorem moduleAgrees : ModuleAgrees := by
  refine ⟨fun M s D X => and_congr Iff.rfl ⟨fun h => ?_, ?_⟩, fun M s j K => ?_, ?_, fun _ _ _ => ⟨rfl, fun _ => rfl, rfl⟩⟩
  · have each : ∀ t g u, Used t g → ∃ τ : ℕ, τ ≤ ρ ∧ D t g u + τ = (∑ j ∈ s, M j * Digest.red (X j)) t g u :=
      fun t g u used => h t g u ρ (by simp [allowance_module, used])
    choose! τ h1 h2 using each
    refine ⟨.of fun t g => .of fun u => τ t g u, fun t g used => ⟨fun u => ?_, ?_⟩⟩
    · simpa using h1 t g u used
    · ext u
      simpa [Digest.red] using h2 t g u used
  · rintro ⟨τ, h⟩ t g u b hb
    rw [allowance_module] at hb
    split_ifs at hb with used
    · obtain rfl := Option.some.inj hb
      obtain ⟨h1, h2⟩ := h t g used
      obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (h1 u).1
      refine ⟨x, by have := (h1 u).2; omega, ?_⟩
      simpa [Digest.red, red, hx] using congrFun h2 u
    · simp at hb
  · refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ⟨?_, fun h => ?_⟩
    · exact forall₂_congr fun r t => forall_congr' fun u => abs_le
    · rintro ⟨E, h1, h2⟩ i hi
      exact ⟨E i, fun r c u => abs_le.1 (h2 i hi r c u), h1 i hi⟩
    · choose! E h1 h2 using h
      exact ⟨E, h2, fun i hi r c u => abs_le.2 (h1 i hi r c u)⟩
  · funext K G D
    have : (fun (t : Digest.Row) => half (t.elim (fun _ => ρ) fun _ => ρ)) = fun _ => half ρ := by
      funext t; rcases t with t | t <;> rfl
    simp only [decode, Digest.decode, congrFun this]
    rfl

end Digest.Family
