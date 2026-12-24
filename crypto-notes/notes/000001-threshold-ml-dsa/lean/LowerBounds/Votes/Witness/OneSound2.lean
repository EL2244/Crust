import LowerBounds.Votes.Witness.OneSound
import LowerBounds.Votes.Proof.Cert.Tests
/-! One secret is sound. -/

namespace LowerBounds.Votes.Cert.One
open Finset LowerBounds.Votes.Cert
open scoped BigOperators Classical

noncomputable section

variable {s : ℕ}

theorem bad1_card (L : List (P1 s)) (ξ : Bs s) :
    (univ.filter fun ω : Bs s => (.inl (0, ω) : P1 s) ∈ L ∨ ξ = ω).card ≤ L.length + 1 := by
  have hsub : (univ.filter fun ω : Bs s => (.inl (0, ω) : P1 s) ∈ L ∨ ξ = ω) ⊆
      (univ.filter fun ω : Bs s => (.inl (0, ω) : P1 s) ∈ L) ∪ {ξ} := by
    intro ω hω; simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton] at hω ⊢
    rcases hω with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  have h1 : (univ.filter fun ω : Bs s => (.inl (0, ω) : P1 s) ∈ L).card ≤ L.length := by
    have hinj : Function.Injective fun ω : Bs s => (.inl (0, ω) : P1 s) := by
      intro a b h; simpa using h
    have himg : ((univ.filter fun ω : Bs s => (.inl (0, ω) : P1 s) ∈ L).image
        fun ω : Bs s => (.inl (0, ω) : P1 s)) ⊆ L.toFinset := by
      intro v hv
      simp only [mem_image, mem_filter] at hv
      obtain ⟨ω, ⟨-, h⟩, rfl⟩ := hv
      simpa using h
    have := card_le_card himg
    rw [card_image_of_injective _ hinj] at this
    exact this.trans (List.toFinset_card_le L)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by simp; omega))

abbrev accP (A : Unit × (Fin 1 → Bs s) → Adv Unit (Bs s) (P1 s) (Bs s) (Cert s)) (ω : Bs s) (G : P1 s → Bs s) : Prop :=
  ((Sc1 s).V ((W1 s).pub ω) (pinsOf (W1 s) G ω) ((A ((W1 s).pub ω, pinsOf (W1 s) G ω)).run (fun i => (W1 s).st i ω) G)).run G = true

theorem sound1 (hs : 1 ≤ s) : Sound (Sc1 s) (s - 1) 0 := by
  intro Qb _ A hA
  have hN0 : 0 < Fintype.card (P1 s → Bs s) := Fintype.card_pos
  set N : ℝ := ((Fintype.card (P1 s → Bs s) : ℕ) : ℝ)
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr hN0
  have hcY : (Fintype.card (Bs s) : ℝ) = 2 ^ s := by simp [Fintype.card_bool, Fintype.card_fin]
  have hcp : (Fintype.card (Fin 1 → Bs s) : ℝ) = 2 ^ s := by simp [Fintype.card_bool, Fintype.card_fin]
  have hper : ∀ ω, (Fintype.card (Fin 1 → Bs s) : ℝ) * (univ.filter (accP A ω)).card ≤
      (univ.filter fun u : (Fin 1 → Bs s) × (P1 s → Bs s) => (.inl (0, ω) : P1 s) ∈ (A ((), u.1)).asked st0 u.2 ∨
        (A ((), u.1)).run st0 u.2 = ω).card +
      (univ.filter fun u : (Fin 1 → Bs s) × (P1 s → Bs s) => Adv.hit st0 ptOf (u.1 0) u.2 (A ((), u.1))).card := by
    intro ω
    have hrp := card_rp (W := W1 s) ω (accP A ω)
    have hsub : (univ.filter fun u : (Fin 1 → Bs s) × (P1 s → Bs s) => accP A ω (gOf (W1 s) ω u.1 u.2)) ⊆
        (univ.filter fun u : (Fin 1 → Bs s) × (P1 s → Bs s) => (.inl (0, ω) : P1 s) ∈ (A ((), u.1)).asked st0 u.2 ∨
          (A ((), u.1)).run st0 u.2 = ω) ∪
        (univ.filter fun u : (Fin 1 → Bs s) × (P1 s → Bs s) => Adv.hit st0 ptOf (u.1 0) u.2 (A ((), u.1))) := by
      intro u hu
      rw [mem_filter] at hu
      rw [mem_union, mem_filter, mem_filter]
      rcases acc_cases A Qb hA ω u.1 u.2 hu.2 with h | h | h
      · exact Or.inl ⟨mem_univ _, Or.inl h⟩
      · exact Or.inl ⟨mem_univ _, Or.inr h⟩
      · exact Or.inr ⟨mem_univ _, h⟩
    have hle : ((univ.filter fun u : (Fin 1 → Bs s) × (P1 s → Bs s) => accP A ω (gOf (W1 s) ω u.1 u.2)).card : ℝ) ≤
        (univ.filter fun u : (Fin 1 → Bs s) × (P1 s → Bs s) => (.inl (0, ω) : P1 s) ∈ (A ((), u.1)).asked st0 u.2 ∨
          (A ((), u.1)).run st0 u.2 = ω).card +
        (univ.filter fun u : (Fin 1 → Bs s) × (P1 s → Bs s) => Adv.hit st0 ptOf (u.1 0) u.2 (A ((), u.1))).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    rw [← hrp]; exact hle
  have hb1 : ∑ ω : Bs s, ((univ.filter fun u : (Fin 1 → Bs s) × (P1 s → Bs s) =>
      (.inl (0, ω) : P1 s) ∈ (A ((), u.1)).asked st0 u.2 ∨ (A ((), u.1)).run st0 u.2 = ω).card : ℝ) ≤
      (Qb + 1) * (Fintype.card (Fin 1 → Bs s) * N) := by
    have e : ∑ ω : Bs s, ((univ.filter fun u : (Fin 1 → Bs s) × (P1 s → Bs s) =>
        (.inl (0, ω) : P1 s) ∈ (A ((), u.1)).asked st0 u.2 ∨ (A ((), u.1)).run st0 u.2 = ω).card : ℝ) =
        ∑ u : (Fin 1 → Bs s) × (P1 s → Bs s), ((univ.filter fun ω : Bs s =>
          (.inl (0, ω) : P1 s) ∈ (A ((), u.1)).asked st0 u.2 ∨ (A ((), u.1)).run st0 u.2 = ω).card : ℝ) := by
      simp only [card_filter]; push_cast; exact sum_comm
    rw [e]
    calc _ ≤ ∑ _u : (Fin 1 → Bs s) × (P1 s → Bs s), ((Qb : ℝ) + 1) := by
          apply sum_le_sum; intro u _
          have h1 := bad1_card ((A ((), u.1)).asked st0 u.2) ((A ((), u.1)).run st0 u.2)
          have h2 := Adv.asked_length st0 u.2 (A ((), u.1)) Qb 0 (hA _)
          have h3 : (univ.filter fun ω : Bs s => (.inl (0, ω) : P1 s) ∈ (A ((), u.1)).asked st0 u.2 ∨
              (A ((), u.1)).run st0 u.2 = ω).card ≤ Qb + 1 := h1.trans (by omega)
          exact_mod_cast h3
      _ = _ := by rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; ring
  have hh : ((univ.filter fun u : (Fin 1 → Bs s) × (P1 s → Bs s) => Adv.hit st0 ptOf (u.1 0) u.2 (A ((), u.1))).card : ℝ) *
      Fintype.card (Bs s) ≤ (Qb + 1) * (Fintype.card (Fin 1 → Bs s) * N) := by
    have e : ((univ.filter fun u : (Fin 1 → Bs s) × (P1 s → Bs s) => Adv.hit st0 ptOf (u.1 0) u.2 (A ((), u.1))).card : ℝ) =
        ∑ p : Fin 1 → Bs s, ((univ.filter fun F : P1 s → Bs s => Adv.hit st0 ptOf (p 0) F (A ((), p))).card : ℝ) := by
      simp only [card_filter]; push_cast; rw [Fintype.sum_prod_type]
    rw [e, sum_mul]
    calc _ ≤ ∑ _p : Fin 1 → Bs s, ((Qb : ℝ) + 1) * N := by
          apply sum_le_sum; intro p _
          have := search st0 ptOf (p 0) (A ((), p)) Qb 0 (hA _) ∅ (fun _ => p 0) (by simp)
          have e1 : ((univ.filter fun F : P1 s → Bs s => ext ∅ (fun _ => p 0) F ∧ Adv.hit st0 ptOf (p 0) F (A ((), p))).card : ℝ)
              = (univ.filter fun F : P1 s → Bs s => Adv.hit st0 ptOf (p 0) F (A ((), p))).card := by
            congr 2; ext F; rw [mem_filter, mem_filter]; simp [ext]
          have e2 : ((univ.filter fun F : P1 s → Bs s => ext ∅ (fun _ => p 0) F).card : ℝ) = N := by
            congr 1; rw [← card_univ]; congr 1; ext F; rw [mem_filter]; simp [ext]
          rw [← e1, ← e2]; exact this
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  have hsum : ∑ ω : Bs s, ((univ.filter (accP A ω)).card : ℝ) / N ≤ 2 * (Qb + 1) := by
    rw [← sum_div, div_le_iff₀ hN]
    have h1 : ∑ ω : Bs s, (Fintype.card (Fin 1 → Bs s) : ℝ) * (univ.filter (accP A ω)).card ≤
        (Qb + 1) * (Fintype.card (Fin 1 → Bs s) * N) + ∑ _ω : Bs s,
          ((univ.filter fun u : (Fin 1 → Bs s) × (P1 s → Bs s) => Adv.hit st0 ptOf (u.1 0) u.2 (A ((), u.1))).card : ℝ) := by
      refine (sum_le_sum fun ω _ => hper ω).trans ?_
      rw [sum_add_distrib]; linarith [hb1]
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h1
    rw [hcY, hcp] at h1 hh
    have h2s : (0:ℝ) < 2 ^ s := by positivity
    have hh' : ((univ.filter fun u : (Fin 1 → Bs s) × (P1 s → Bs s) => Adv.hit st0 ptOf (u.1 0) u.2 (A ((), u.1))).card : ℝ)
        ≤ (Qb + 1) * N := by
      have := hh; rw [mul_comm ((2:ℝ) ^ s) N, ← mul_assoc] at this
      exact le_of_mul_le_mul_right this h2s
    have h3 : (2:ℝ) ^ s * ∑ x : Bs s, ((univ.filter (accP A x)).card : ℝ) ≤ (2:ℝ) ^ s * (2 * (Qb + 1) * N) := by
      have := mul_le_mul_of_nonneg_left hh' h2s.le
      linarith
    exact le_of_mul_le_mul_left h3 h2s
  have hfinal : ∑ ω : Bs s, (W1 s).w ω * (((univ.filter (accP A ω)).card : ℝ) / N) ≤ (1 + Qb) / 2 ^ (s - 1) := by
    have hw : ∀ ω : Bs s, (W1 s).w ω = (1:ℝ) / 2 ^ s := fun _ => rfl
    simp only [hw]
    rw [← mul_sum]
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    calc (1:ℝ) / 2 ^ (t + 1) * ∑ ω : Bs (t + 1), ((univ.filter (accP A ω)).card : ℝ) / N
        ≤ (1:ℝ) / 2 ^ (t + 1) * (2 * (Qb + 1)) := by gcongr
      _ = (1 + Qb) / 2 ^ (t + 1 - 1) := by rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
  unfold prAdv
  exact hfinal

end
end LowerBounds.Votes.Cert.One
