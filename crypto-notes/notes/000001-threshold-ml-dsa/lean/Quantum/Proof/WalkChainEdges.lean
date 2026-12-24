import Quantum.Proof.WalkChainSets
import Quantum.Proof.WalkEdges
/-! # HashChain on a finite run: the edges that enter the set of databases with a clash or a witness -/
noncomputable section
set_option linter.unusedSectionVars false
open Classical Finset
namespace Common.Walk.LinkRun
open Compressed
variable {C V T : Type} [Fintype C] [Fintype V] [Nonempty V] {D E : DB C V} {j : C} {u : V}
variable {Γ : HashChain.Game Unit C V T} {z : HashChain.Sizes} {p : C → Prop}

/-- One witness for each database that holds one, and its last point. -/
def Has.wit (h : Has Γ p D) : Finset (C × V) := h.choose
def Has.last (h : Has Γ p D) : C := h.choose_spec.2.choose
theorem Has.spec (h : Has Γ p D) : h.wit ⊆ entries D ∧ Γ.wit () h.wit h.last ∧ p h.last :=
  ⟨h.choose_spec.1, h.choose_spec.2.choose_spec⟩
theorem not_sub (h : Has Γ p D) (h0 : ¬ Bad Γ p E) : ¬ h.wit ⊆ entries E := fun hs =>
  h0 (.inr ⟨_, hs, _, h.spec.2⟩)
/-- A row whose values lie among the heads H, where H is small once the row has an edge. -/
theorem row_le (hΓ : Γ.Ok z) {S : Set V} {H : Finset T} {k : ℕ} (hS : ∀ u ∈ S, Γ.head u ∈ H ∧ H.card ≤ k) :
    (chance S : ℝ) ≤ k * z.γ := by
  have g := gamma_nonneg hΓ
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · rw [chance_empty]; positivity
  · refine (chance_mono fun v hv => (hS v hv).1).trans ((chance_heads Γ.head (chance_head hΓ) H).trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hS u hu).2) g
/-- bil_count, where a small set covers the cells of the edges into each database. -/
theorem bil_cover (Ed : DB C V → C → V → Prop) (x : ℝ) (y : ℕ) (hx : 0 ≤ x) (h0 : ∀ E j u, Ed E j u → E j = none)
    (hr : ∀ E j, (chance {u | Ed E j u} : ℝ) ≤ x)
    (hc : ∀ D : DB C V, ∃ S : Finset C, S.card ≤ y ∧ ∀ j u, D j = some u → Ed (D.drop j) j u → j ∈ S) : Bil Ed √(x * y) := by
  refine bil_count Ed x y hx h0 hr fun D => ?_
  obtain ⟨S, hS, h⟩ := hc D
  refine (card_le_card fun j hj => ?_).trans hS
  obtain ⟨u, hu, e⟩ := (mem_filter.1 hj).2
  exact h j u hu e
variable (Rc : DB C V) (s : ℕ)
theorem bil_clash (hΓ : Γ.Ok z) :
    Bil (fun E j u => Cre (Bad Γ p) Rc s E j u ∧ Cl Γ (E.put j u)) √(s * z.γ * (2 : ℕ)) := by
  have g := gamma_nonneg hΓ
  refine bil_cover _ _ 2 (by positivity) (fun E j u h => h.1.2.1) (fun E j => row_le hΓ (H := heads Γ E) fun u h =>
    ⟨new_clash h.1.2.1 (fun c => h.1.2.2.2.1 (.inl c)) h.2, card_heads (atMost_of_put h.1.2.2.1)⟩) fun D => ?_
  by_cases hD : Cl Γ D
  · obtain ⟨a, ha, b, hb, hn, he⟩ := hD
    refine ⟨{a.1, b.1}, card_le_two, fun j u _ ⟨h, _⟩ => ?_⟩
    by_contra c
    simp only [mem_insert, mem_singleton, not_or] at c
    exact h.2.2.2.1 (.inl ⟨a, mem_drop ha (Ne.symm c.1), b, mem_drop hb (Ne.symm c.2), hn, he⟩)
  · exact ⟨∅, by simp, fun j u hu ⟨_, h⟩ => (hD (put_drop hu ▸ h)).elim⟩
theorem bil_last (hΓ : Γ.Ok z) {ε : ℝ} (hε : 0 ≤ ε) (hz : ∀ r < z.R, z.ε r ≤ ε) :
    Bil (fun E j u => Cre (Bad Γ p) Rc s E j u ∧ ∃ h : Has Γ p (E.put j u), h.last = j) √(ε * (1 : ℕ)) := by
  refine bil_cover _ _ 1 hε (fun E j u h => h.1.2.1) (fun E j => ?_) fun D => ?_
  · rcases Set.eq_empty_or_nonempty {u | Cre (Bad Γ p) Rc s E j u ∧ ∃ h : Has Γ p (E.put j u), h.last = j}
      with e | ⟨v, hv, _⟩
    · rw [e, chance_empty]; exact hε
    · refine le_trans (chance_mono fun u hu => ?_)
        ((chance_last hΓ hε hz hv.2.1 fun c => hv.2.2.2.1 (.inl c)).trans (by split_ifs; exacts [le_rfl, hε]))
      obtain ⟨_, h, e⟩ := hu
      have := h.spec.2.1
      rw [e] at this
      exact ⟨_, h.spec.1, this⟩
  · by_cases hD : Has Γ p D
    · refine ⟨{hD.last}, by simp, fun j u hu ⟨_, h⟩ => ?_⟩
      rw [put_drop hu] at h
      exact mem_singleton.2 h.2.symm
    · exact ⟨∅, by simp, fun j u hu ⟨_, h, _⟩ => (hD (put_drop hu ▸ h)).elim⟩
theorem bil_named (hΓ : Γ.Ok z) :
    Bil (fun E j u => Cre (Bad Γ p) Rc s E j u ∧ ∃ h : Has Γ p (E.put j u), h.last ≠ j)
      √((s * z.ν : ℕ) * z.γ * (z.R + z.l : ℕ)) := by
  have g := gamma_nonneg hΓ
  refine bil_cover _ _ _ (by positivity) (fun E j u h => h.1.2.1) (fun E j => row_le hΓ (H := named Γ E)
    fun u ⟨c, h, e⟩ => ⟨new_named hΓ c.2.1 h.spec.1 h.spec.2.1 (not_sub h c.2.2.2.1) e,
      card_named hΓ (atMost_of_put c.2.2.1)⟩) fun D => ?_
  by_cases hD : Has Γ p D
  · refine ⟨hD.wit.image Prod.fst, card_image_le.trans (card_wit hΓ hD.spec.2.1), fun j u _ ⟨h, _⟩ => ?_⟩
    by_contra c
    exact not_sub hD h.2.2.2.1 fun a ha => mem_drop (hD.spec.1 ha) fun e => c (mem_image.2 ⟨a, ha, e⟩)
  · exact ⟨∅, by simp, fun j u hu ⟨_, h, _⟩ => (hD (put_drop hu ▸ h)).elim⟩
/-- The rate of a layer. Edges into databases with a clash add in squares to the others. -/
theorem rate_bad (hΓ : Γ.Ok z) {ε : ℝ} (hε : 0 ≤ ε) (hz : ∀ r < z.R, z.ε r ≤ ε) :
    Rate (ind (Bad Γ p)) Rc s (√ε + √(((z.R + z.l) * z.ν + 2) * s * z.γ)) 0 := by
  have g := gamma_nonneg hΓ
  refine rate_mono _ _ _ _ ?_ fun E j u _ hE h => h.mono (entries_put hE) fun _ => id
  set a : ℝ := (s * z.ν : ℕ) * z.γ * (z.R + z.l : ℕ) with ha
  set b : ℝ := s * z.γ * (2 : ℕ) with hb
  have a0 : 0 ≤ a := by positivity
  have b0 : 0 ≤ b := by positivity
  have w : Bil (fun E j u => Cre (Bad Γ p) Rc s E j u ∧ ¬ Cl Γ (E.put j u)) √((√ε + √a) ^ 2) := by
    refine (bil_add (bil_last (p := p) Rc s hΓ hε hz) (bil_named (p := p) Rc s hΓ)).mono (fun E j u h => ?_) ?_
    · have hw := h.1.2.2.2.2.resolve_left h.2
      by_cases e : hw.last = j
      exacts [.inl ⟨h.1, hw, e⟩, .inr ⟨h.1, hw, e⟩]
    · rw [Real.sqrt_sq (by positivity)]; simp [ha]
  refine (Bil.union (Cl Γ) (bil_clash (p := p) Rc s hΓ) w b0 (sq_nonneg _) (fun _ _ _ h => h.2) fun _ _ _ h => h.2).mono
    (fun E j u h => ?_) ?_
  · by_cases c : Cl Γ (E.put j u)
    exacts [.inl ⟨h, c⟩, .inr ⟨h, c⟩]
  · have e : ((z.R + z.l : ℝ) * z.ν + 2) * s * z.γ = a + b := by rw [ha, hb]; push_cast; ring
    rw [e, ← hb]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have m : √a ≤ √(a + b) := Real.sqrt_le_sqrt (by linarith)
    nlinarith [Real.sq_sqrt a0, Real.sq_sqrt (add_nonneg a0 b0), Real.sqrt_nonneg ε,
      mul_le_mul_of_nonneg_left m (Real.sqrt_nonneg ε)]
end Common.Walk.LinkRun
