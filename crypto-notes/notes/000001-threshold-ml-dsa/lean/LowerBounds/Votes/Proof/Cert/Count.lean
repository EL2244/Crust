import LowerBounds.Votes.Proof.Cert.Light
/-! The greedy process makes few tests on average. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

variable {Ω Party S X Pub : Type} [Fintype Ω] {m : ℕ}

namespace World
variable (W : World Ω Party S X Pub m)

def U (E : Finset Ω) : ℕ := (univ.filter fun a => ¬ W.Det E a).card

theorem U_mono {E E' : Finset Ω} (h : E' ⊆ E) : W.U E' ≤ W.U E :=
  card_le_card fun a ha => by
    simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact fun hd => ha (W.det_mono h hd)

theorem U_lt {E E' : Finset Ω} (h : E' ⊆ E) {a : Fin m} (ha : ¬ W.Det E a) (ha' : W.Det E' a) :
    W.U E' < W.U E := by
  apply card_lt_card
  refine ⟨fun b hb => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hb ⊢; exact fun hd => hb (W.det_mono h hd)
  · have := hsub (by simpa using ha); simp at this; exact this ha'

theorem count_cell {θ : ℝ} (_hθ : 0 ≤ θ) : ∀ (n : ℕ) (E : Finset Ω), E.card = n →
    θ * ∑ ω ∈ E, W.w ω * ((W.greedy θ E ω).1 : ℝ) ≤ W.U E * W.mass E := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hE
    have hU0 : (0:ℝ) ≤ W.U E := Nat.cast_nonneg _
    cases hc : W.cand θ E with
    | some p =>
      obtain ⟨hnd, -, hge⟩ := W.cand_some hc
      set E1 := E.filter fun ω => W.x p.1 ω = p.2
      set E0 := E.filter fun ω => ¬ W.x p.1 ω = p.2
      have hstep : ∀ ω ∈ E1, W.cstep θ E ω = E1 := by
        intro ω hω; have := (mem_filter.1 hω).2
        unfold cstep; rw [hc]; ext u; simp [E1, this]
      have hstep0 : ∀ ω ∈ E0, W.cstep θ E ω = E0 := by
        intro ω hω; have := (mem_filter.1 hω).2
        unfold cstep; rw [hc]; ext u; simp [E0, this]
      have hlt1 : E1.card < n := by
        obtain ⟨ω1, h1⟩ : E1.Nonempty := by
          obtain ⟨-, ⟨ω3, h3, hx3⟩, -⟩ := W.cand_some hc; exact ⟨ω3, mem_filter.2 ⟨h3, hx3⟩⟩
        rw [← hE, ← hstep ω1 h1]; exact W.cstep_lt hc ω1
      have hlt0 : E0.card < n := by
        rcases E0.eq_empty_or_nonempty with h | ⟨ω0, h0⟩
        · rw [h, card_empty]; rw [← hE]
          obtain ⟨ω3, h3⟩ : E.Nonempty := by
            obtain ⟨-, ⟨ω3, h3, -⟩, -⟩ := W.cand_some hc; exact ⟨ω3, h3⟩
          exact card_pos.2 ⟨ω3, h3⟩
        · rw [← hE, ← hstep0 ω0 h0]; exact W.cstep_lt hc ω0
      have i1 := ih _ hlt1 E1 rfl
      have i0 := ih _ hlt0 E0 rfl
      have hU1 : (W.U E1 : ℝ) ≤ W.U E - 1 := by
        have : W.U E1 < W.U E := W.U_lt (filter_subset _ _) hnd (fun u hu u' hu' => by
          rw [(mem_filter.1 hu).2, (mem_filter.1 hu').2])
        have : (W.U E1 : ℝ) + 1 ≤ W.U E := by exact_mod_cast this
        linarith
      have hU0' : (W.U E0 : ℝ) ≤ W.U E := by exact_mod_cast W.U_mono (filter_subset _ _)
      have hsplit : ∀ f : Ω → ℝ, ∑ ω ∈ E, f ω = ∑ ω ∈ E1, f ω + ∑ ω ∈ E0, f ω := fun f =>
        (sum_filter_add_sum_filter_not E _ f).symm
      have hmass : W.mass E = W.mass E1 + W.mass E0 := hsplit W.w
      have hsum : ∑ ω ∈ E, W.w ω * ((W.greedy θ E ω).1 : ℝ) =
          W.mass E + ∑ ω ∈ E1, W.w ω * ((W.greedy θ E1 ω).1 : ℝ) + ∑ ω ∈ E0, W.w ω * ((W.greedy θ E0 ω).1 : ℝ) := by
        rw [hsplit, hmass, World.mass, World.mass]
        have a1 : ∑ ω ∈ E1, W.w ω * ((W.greedy θ E ω).1 : ℝ) = ∑ ω ∈ E1, W.w ω + ∑ ω ∈ E1, W.w ω * ((W.greedy θ E1 ω).1 : ℝ) := by
          rw [← sum_add_distrib]; apply sum_congr rfl; intro ω hω
          rw [W.greedy_some hc, hstep ω hω]; push_cast; ring
        have a0 : ∑ ω ∈ E0, W.w ω * ((W.greedy θ E ω).1 : ℝ) = ∑ ω ∈ E0, W.w ω + ∑ ω ∈ E0, W.w ω * ((W.greedy θ E0 ω).1 : ℝ) := by
          rw [← sum_add_distrib]; apply sum_congr rfl; intro ω hω
          rw [W.greedy_some hc, hstep0 ω hω]; push_cast; ring
        rw [a1, a0]; ring
      rw [hsum]
      have hm1 := W.mass_nonneg E1
      have hm0 := W.mass_nonneg E0
      have hge' : θ * W.mass E ≤ W.mass E1 := hge
      nlinarith
    | none =>
      cases hf : W.firstU E with
      | none =>
        have : ∀ ω, W.greedy θ E ω = (0, 0) := fun ω => W.greedy_stop hc hf ω
        simp only [this, Nat.cast_zero, mul_zero, sum_const_zero]
        exact mul_nonneg hU0 (W.mass_nonneg E)
      | some a =>
        have ha := (W.firstU_some hf).1
        rw [mul_sum]
        unfold World.mass; rw [mul_sum]
        apply sum_le_of_fibres E (fun ω => W.addSt E (W.own a) ω)
        intro ω hω
        have hfib : E.filter (fun ω' => W.addSt E (W.own a) ω' = W.addSt E (W.own a) ω) = W.addSt E (W.own a) ω := by
          ext u; simp only [mem_filter]
          constructor
          · rintro ⟨hu, he⟩; rw [← he]; simp [addSt, hu]
          · intro hu; exact ⟨(mem_filter.1 hu).1, W.addSt_cell hu⟩
        rw [hfib]
        set F := W.addSt E (W.own a) ω
        have hs : ∑ ω' ∈ F, θ * (W.w ω' * ((W.greedy θ E ω').1 : ℝ)) = θ * ∑ ω' ∈ F, W.w ω' * ((W.greedy θ F ω').1 : ℝ) := by
          rw [mul_sum]; apply sum_congr rfl; intro ω' hω'
          rw [W.greedy_state hc hf, W.addSt_cell hω']
        rw [hs, ← mul_sum]
        have := ih _ (hE ▸ W.addSt_lt ha ω) F rfl
        have hUF : (W.U F : ℝ) ≤ W.U E := by exact_mod_cast W.U_mono (filter_subset _ _)
        exact this.trans (mul_le_mul_of_nonneg_right hUF (W.mass_nonneg F))

theorem U_le (E : Finset Ω) : W.U E ≤ m := by
  unfold U; exact (card_le_univ _).trans (by simp)

theorem count {θ : ℝ} (hθ : 0 ≤ θ) :
    θ * ∑ ω, W.w ω * ((W.greedy θ (univ.filter fun ω' => W.pub ω' = W.pub ω) ω).1 : ℝ) ≤ m := by
  rw [mul_sum]
  calc ∑ ω, θ * (W.w ω * ((W.greedy θ (univ.filter fun ω' => W.pub ω' = W.pub ω) ω).1 : ℝ))
      ≤ ∑ ω, (m : ℝ) * W.w ω := by
        apply sum_le_of_fibres univ (fun ω => univ.filter fun ω' => W.pub ω' = W.pub ω)
        intro ω _
        set E := univ.filter fun ω' => W.pub ω' = W.pub ω
        have hfib : (univ.filter fun ω' => (univ.filter fun u => W.pub u = W.pub ω') = E) = E := by
          ext u; simp only [mem_filter, mem_univ, true_and, E]
          constructor
          · intro h; have : u ∈ univ.filter fun u' => W.pub u' = W.pub u := by simp
            rw [h] at this; simpa using this
          · intro h; ext v; simp [h]
        rw [hfib]
        have hs : ∑ ω' ∈ E, θ * (W.w ω' * ((W.greedy θ (univ.filter fun u => W.pub u = W.pub ω') ω').1 : ℝ)) =
            θ * ∑ ω' ∈ E, W.w ω' * ((W.greedy θ E ω').1 : ℝ) := by
          rw [mul_sum]; apply sum_congr rfl; intro ω' hω'
          have : (univ.filter fun u => W.pub u = W.pub ω') = E := by
            ext v; simp only [mem_filter, mem_univ, true_and, E] at hω' ⊢; rw [hω']
          rw [this]
        rw [hs, ← mul_sum]
        refine (W.count_cell hθ _ E rfl).trans ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast W.U_le E) (W.mass_nonneg E)
    _ = m := by rw [← mul_sum, W.w_sum, mul_one]

end World
end
end LowerBounds.Votes.Cert
