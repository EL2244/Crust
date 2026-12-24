import LowerBounds.Votes.Proof.Cert.HopB
/-! On the encoder's string the hits follow the greedy process. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

variable {Ω Party S X Pub O Y : Type} [Fintype Ω] [Fintype X] [Fintype O] [Fintype Y] {m : ℕ}
variable {W : World Ω Party S X Pub m}

omit [Fintype X] in
theorem firstU_eq {E : Finset Ω} {a : Fin m} (ha : ¬ W.Det E a) (hb : ∀ b, b < a → W.Det E b) :
    W.firstU E = some a := by
  cases h : W.firstU E with
  | none => exact absurd (W.firstU_none h a) ha
  | some a' =>
    obtain ⟨h1, h2⟩ := W.firstU_some h
    congr 1
    rcases lt_trichotomy a' a with hlt | heq | hgt
    · exact absurd (hb a' hlt) h1
    · exact heq
    · exact absurd (h2 a hgt) ha

omit [Fintype X] [Fintype O] [Fintype Y] in
theorem couple_list (θ : ℝ) (ω : Ω) : ∀ (L : List (Pt m X O)) (K : Finset Ω), W.Closed θ K → ω ∈ K →
    (∀ b, ¬ W.Det K b → (.inl (b, W.x b ω) : Pt m X O) ∈ L) →
    (∀ b a, b < a → ¬ W.Det K b → ¬ W.Det K a →
      FirstBefore (.inl (b, W.x b ω) : Pt m X O) (.inl (a, W.x a ω)) L) →
    W.lc θ ω L K = (W.greedy θ K ω).2 := by
  intro L
  induction L with
  | nil =>
    intro K hK _ h1 _
    have hall : ∀ b, W.Det K b := fun b => by_contra fun hb => by simpa using h1 b hb
    rw [W.greedy_stop (W.closed_cand hK) (W.firstU_none_of hall)]; rfl
  | cons pt L ih =>
    intro K hK hω h1 h2
    have shift : ∀ (K' : Finset Ω), K' ⊆ K → (∀ b, ¬ W.Det K' b → pt ≠ .inl (b, W.x b ω)) →
        (∀ b, ¬ W.Det K' b → (.inl (b, W.x b ω) : Pt m X O) ∈ L) ∧
        (∀ b a, b < a → ¬ W.Det K' b → ¬ W.Det K' a →
          FirstBefore (.inl (b, W.x b ω) : Pt m X O) (.inl (a, W.x a ω)) L) := by
      intro K' hK' hne
      have und : ∀ b, ¬ W.Det K' b → ¬ W.Det K b := fun b hb hd => hb (W.det_mono hK' hd)
      refine ⟨fun b hb => ?_, fun b a hba hb ha => ?_⟩
      · rcases List.mem_cons.1 (h1 b (und b hb)) with h | h
        · exact absurd h.symm (hne b hb)
        · exact h
      · have := h2 b a hba (und b hb) (und a ha)
        simp only [FirstBefore] at this
        rcases this with h | h
        · exact absurd h (hne b hb)
        · exact h.2
    rcases pt with ⟨a, v⟩ | o
    · by_cases hdet : W.Det K a
      · simp only [World.lc, if_pos hdet]
        obtain ⟨s1, s2⟩ := shift K (subset_refl _) (fun b hb he => by
          simp only [Sum.inl.injEq, Prod.mk.injEq] at he; exact hb (he.1 ▸ hdet))
        exact ih K hK hω s1 s2
      · by_cases hv : W.x a ω = v
        ·
          subst hv
          have hfirst : W.firstU K = some a := firstU_eq hdet fun b hba => by
            by_contra hb
            have := h2 b a hba hb hdet
            simp only [FirstBefore] at this
            rcases this with h | h
            · simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact absurd h.1 (ne_of_gt hba)
            · exact h.1 rfl
          simp only [World.lc, if_neg hdet, if_true]
          rw [W.greedy_state (W.closed_cand hK) hfirst, ← W.greedy_clo _ _ rfl ω]
          congr 1
          set K' := W.clo θ (W.addSt K (W.own a) ω) ω
          have hK'sub : K' ⊆ K := (W.clo_subset _ _).trans (filter_subset _ _)
          have hωK' : ω ∈ K' := W.mem_clo (by simp [World.addSt, hω])
          have hdetK' : W.Det K' a := by
            intro u hu u' hu'
            have e1 := (mem_filter.1 (W.clo_subset _ _ hu)).2
            have e2 := (mem_filter.1 (W.clo_subset _ _ hu')).2
            exact W.own_det a u u' (e1.trans e2.symm)
          obtain ⟨s1, s2⟩ := shift K' hK'sub (fun b hb he => by
            simp only [Sum.inl.injEq, Prod.mk.injEq] at he; exact hb (he.1 ▸ hdetK'))
          exact ih K' (W.clo_closed _ _) hωK' s1 s2
        · simp only [World.lc, if_neg hdet, if_neg hv]
          obtain ⟨s1, s2⟩ := shift K (subset_refl _) (fun b _ he => by
            simp only [Sum.inl.injEq, Prod.mk.injEq] at he; exact hv (he.1 ▸ he.2.symm))
          exact ih K hK hω s1 s2
    · simp only [World.lc]
      obtain ⟨s1, s2⟩ := shift K (subset_refl _) (fun b _ he => by cases he)
      exact ih K hK hω s1 s2

omit [Fintype X] [Fintype O] [Fintype Y] in
theorem pins_gOf (ω : Ω) (p : Fin m → Y) (F : Pt m X O → Y) : pinsOf W (gOf W ω p F) ω = p := by
  funext a; simp [pinsOf, gOf]

theorem hopC [Nonempty Y] {s QV QE : ℕ} (Sc : Scheme W O Y s QV QE) (θ : ℝ) (g : ℕ) : HopC Sc θ g := by
  unfold HopC PL World.delta
  set N : ℝ := (Fintype.card (Fin m → Y) : ℝ) * Fintype.card (Pt m X O → Y) * 2 ^ s
  have h2s : (0:ℝ) < 2 ^ s := by positivity
  have hcY : (0:ℝ) < (Fintype.card (Fin m → Y) : ℝ) * Fintype.card (Pt m X O → Y) := by
    have h1 : 0 < Fintype.card (Fin m → Y) := Fintype.card_pos
    have h2 : 0 < Fintype.card (Pt m X O → Y) := Fintype.card_pos
    positivity
  have hN : N = ((Fintype.card (Fin m → Y) : ℝ) * Fintype.card (Pt m X O → Y)) * 2 ^ s := rfl
  have hcount : ∀ ω, (if g + 1 ≤ (W.greedy θ (W.cell ω) ω).2 then
        (Fintype.card (Fin m → Y) : ℝ) * Fintype.card (Pt m X O → Y) else 0) ≤
      ((univ.filter fun t : (Fin m → Y) × (Pt m X O → Y) × Cert s =>
        g + 1 ≤ W.lc θ ω ((Sc.V (W.pub ω) t.1 t.2.2).asked (gOf W ω t.1 t.2.1)) (W.clo θ (W.cell ω) ω)).card : ℝ) := by
    intro ω
    split_ifs with hΛ
    · set f : (Fin m → Y) × (Pt m X O → Y) → (Fin m → Y) × (Pt m X O → Y) × Cert s :=
        fun u => (u.1, u.2, (Sc.enc (W.pub ω) fun a => W.x a ω).run (gOf W ω u.1 u.2))
      have hinj : Function.Injective f := by
        intro u u' h; simp only [f, Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1
      have hsub : (univ : Finset ((Fin m → Y) × (Pt m X O → Y))).image f ⊆ univ.filter fun t =>
          g + 1 ≤ W.lc θ ω ((Sc.V (W.pub ω) t.1 t.2.2).asked (gOf W ω t.1 t.2.1)) (W.clo θ (W.cell ω) ω) := by
        intro t ht
        obtain ⟨u, -, rfl⟩ := mem_image.1 ht
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        obtain ⟨-, hord⟩ := Sc.honest ω (gOf W ω u.1 u.2)
        rw [pins_gOf] at hord
        have := couple_list (W := W) θ ω _ (W.clo θ (W.cell ω) ω) (W.clo_closed _ _)
          (W.mem_clo (by simp [World.cell])) (fun b _ => hord.1 b) (fun b a hba _ _ => hord.2 b a hba)
        simp only [f]
        rw [this, W.greedy_clo _ _ rfl ω]; exact hΛ
      have := card_le_card hsub
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod] at this
      exact_mod_cast this
    · positivity
  calc (1 - ∑ ω, W.w ω * (if (W.greedy θ (W.cell ω) ω).2 ≤ g then 1 else 0)) / 2 ^ s
      = ∑ ω, W.w ω * ((if g + 1 ≤ (W.greedy θ (W.cell ω) ω).2 then
          (Fintype.card (Fin m → Y) : ℝ) * Fintype.card (Pt m X O → Y) else 0) / N) := by
        have e : ∑ ω, W.w ω * (1 - (if (W.greedy θ (W.cell ω) ω).2 ≤ g then (1:ℝ) else 0)) =
            1 - ∑ ω, W.w ω * (if (W.greedy θ (W.cell ω) ω).2 ≤ g then 1 else 0) := by
          simp only [mul_sub, mul_one, sum_sub_distrib, W.w_sum]
        rw [← e, sum_div]
        apply sum_congr rfl; intro ω _
        rw [hN]
        split_ifs with h1 h2 h2
        · omega
        · simp
        · field_simp; ring
        · omega
    _ ≤ _ := by
        apply sum_le_sum; intro ω _
        apply mul_le_mul_of_nonneg_left _ (W.w_nonneg ω)
        apply div_le_div_of_nonneg_right (hcount ω) (by rw [hN]; positivity)

end
end LowerBounds.Votes.Cert
