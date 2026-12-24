import MoulinUnaided.Whole.Parts.Shape
noncomputable section
namespace MoulinUnaided.Whole.Parts.Shapes
open Classical Finset MoulinUnaided.Box

theorem Shaped.counts {G : Setup} {ρ s} (h : Shaped G ρ s) (mono : StrictMonoOn G.point (G.on ρ)) :
    #(G.on ρ) = s.size ∧ #(G.on ρ ∩ G.C) ≤ #s.C := by
  have pos j (hj : j ∈ G.on ρ) : 1 ≤ G.point j := (mem_Icc.1 (h.2.2.1 ▸ mem_image_of_mem _ hj)).1
  refine ⟨by rw [← card_image_of_injOn mono.injOn, h.2.2.1]; simp,
    card_le_card_of_injOn (fun j => G.point j - 1) (fun j hj => ?_) fun j hj k hk e => ?_⟩
  · exact (h.2.2.2 j (mem_inter.1 hj).1).1 (mem_inter.1 hj).2
  · have := pos j (mem_inter.1 hj).1; have := pos k (mem_inter.1 hk).1
    exact mono.injOn (mem_inter.1 hj).1 (mem_inter.1 hk).1 (by simp only at e; omega)
variable {K : ℕ} (sh : Fin K → Shape) (c : Caps)
abbrev seats : (Σ i : Fin K, Fin (sh i).size) ≃ Fin (∑ i, (sh i).size) := finSigmaFinEquiv
def laid : Setup where
  n := ∑ i, (sh i).size
  R := c.R
  B := c.B
  Rh := c.Rh
  N := c.N
  C := {j | ((seats sh).symm j).2.val ∈ (sh ((seats sh).symm j).1).C}
  home j := ((seats sh).symm j).1
  point j := ((seats sh).symm j).2 + 1
  t ρ := if h : ρ < K then (sh ⟨ρ, h⟩).t else 3
  cls ρ := if h : ρ < K then (sh ⟨ρ, h⟩).cls else .c32
  coins := c.coins
theorem mem_on {i : Fin K} {j} : j ∈ (laid sh c).on i ↔ ∃ x, j = seats sh ⟨i, x⟩ := by
  obtain ⟨⟨i', x⟩, rfl⟩ := (seats sh).surjective j
  refine (mem_filter_univ _).trans ?_
  show (((seats sh).symm (seats sh ⟨i', x⟩)).1 : ℕ) = i ↔ _
  rw [Equiv.symm_apply_apply, Fin.val_inj]
  exact ⟨fun e => by subst e; exact ⟨x, rfl⟩, fun ⟨_, e⟩ => congrArg Sigma.fst ((seats sh).injective e)⟩
theorem point_seat (y) : (laid sh c).point (seats sh y) = y.2 + 1 := by
  simp only [laid]; rw [Equiv.symm_apply_apply]
theorem on_empty {ρ} (h : ¬ ρ < K) : (laid sh c).on ρ = ∅ :=
  eq_empty_of_forall_notMem fun j hj => h ((mem_filter.1 hj).2 ▸ ((seats sh).symm j).1.2)
theorem shaped (i : Fin K) : Shaped (laid sh c) i (sh i) := by
  refine ⟨dif_pos i.2, dif_pos i.2, ?_, fun j hj => ?_⟩
  · ext p
    simp only [mem_image, mem_on, mem_Icc]
    refine ⟨?_, fun h => ⟨_, ⟨⟨p - 1, by omega⟩, rfl⟩, by rw [point_seat]; simp only; omega⟩⟩
    rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    have := x.2; rw [point_seat]; simp only; omega
  · obtain ⟨x, rfl⟩ := (mem_on sh c).1 hj
    rw [point_seat]
    refine (mem_filter_univ _).trans ?_
    rw [Equiv.symm_apply_apply]; rfl
theorem rising (i : Fin K) : StrictMonoOn (laid sh c).point ((laid sh c).on i) := fun j hj k hk h => by
  obtain ⟨x, rfl⟩ := (mem_on sh c).1 hj
  obtain ⟨y, rfl⟩ := (mem_on sh c).1 hk
  rw [point_seat, point_seat]
  have := Fin.lt_def.1 h
  simp only [finSigmaFinEquiv_apply] at this ⊢
  omega
end MoulinUnaided.Whole.Parts.Shapes
