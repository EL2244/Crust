import LowerBounds.Votes.Proof.Cert.Knowledge
/-! The greedy process: test likely secrets, then read the owner of the first secret still open. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

variable {Ω Party S X Pub : Type} [Fintype Ω] {m : ℕ}

namespace World

def clo (W : World Ω Party S X Pub m) (θ : ℝ) (E : Finset Ω) (ω : Ω) : Finset Ω :=
  match h : W.cand θ E with
  | some _ => clo W θ (W.cstep θ E ω) ω
  | none => E
termination_by E.card
decreasing_by exact W.cstep_lt h ω

def greedy (W : World Ω Party S X Pub m) (θ : ℝ) (E : Finset Ω) (ω : Ω) : ℕ × ℕ :=
  match h : W.cand θ E with
  | some _ => ((greedy W θ (W.cstep θ E ω) ω).1 + 1, (greedy W θ (W.cstep θ E ω) ω).2)
  | none =>
    match h' : W.firstU E with
    | some a => ((greedy W θ (W.addSt E (W.own a) ω) ω).1, (greedy W θ (W.addSt E (W.own a) ω) ω).2 + 1)
    | none => (0, 0)
termination_by E.card
decreasing_by
  all_goals first
    | exact W.cstep_lt h ω
    | exact W.addSt_lt (W.firstU_some h').1 ω

variable (W : World Ω Party S X Pub m) {θ : ℝ}

theorem clo_some {E : Finset Ω} {p : Fin m × X} (h : W.cand θ E = some p) (ω : Ω) :
    W.clo θ E ω = W.clo θ (W.cstep θ E ω) ω := by
  rw [clo]; split <;> simp_all

theorem clo_none {E : Finset Ω} (h : W.cand θ E = none) (ω : Ω) : W.clo θ E ω = E := by
  rw [clo]; split <;> simp_all

theorem greedy_some {E : Finset Ω} {p : Fin m × X} (h : W.cand θ E = some p) (ω : Ω) :
    W.greedy θ E ω = ((W.greedy θ (W.cstep θ E ω) ω).1 + 1, (W.greedy θ (W.cstep θ E ω) ω).2) := by
  rw [greedy]; split <;> simp_all <;> split <;> simp_all

theorem greedy_state {E : Finset Ω} {a : Fin m} (h : W.cand θ E = none) (h' : W.firstU E = some a) (ω : Ω) :
    W.greedy θ E ω = ((W.greedy θ (W.addSt E (W.own a) ω) ω).1,
      (W.greedy θ (W.addSt E (W.own a) ω) ω).2 + 1) := by
  rw [greedy]; split <;> simp_all <;> split <;> simp_all

theorem greedy_stop {E : Finset Ω} (h : W.cand θ E = none) (h' : W.firstU E = none) (ω : Ω) :
    W.greedy θ E ω = (0, 0) := by
  rw [greedy]; split <;> simp_all <;> split <;> simp_all

theorem det_mono {E E' : Finset Ω} (hs : E' ⊆ E) {a : Fin m} (h : W.Det E a) : W.Det E' a :=
  fun u hu u' hu' => h u (hs hu) u' (hs hu')

theorem cstep_cell {E : Finset Ω} {ω ω' : Ω} (h : ω' ∈ W.cstep θ E ω) :
    W.cstep θ E ω' = W.cstep θ E ω := by
  cases hc : W.cand θ E with
  | none => simp only [cstep, hc]
  | some p =>
    simp only [cstep, hc, mem_filter] at h ⊢
    ext u; simp only [mem_filter]
    rw [h.2]

theorem addSt_cell {E : Finset Ω} {i : Party} {ω ω' : Ω} (h : ω' ∈ W.addSt E i ω) :
    W.addSt E i ω' = W.addSt E i ω := by
  unfold addSt at h ⊢
  simp only [mem_filter] at h
  ext u; simp only [mem_filter, h.2]

theorem clo_spec : ∀ (n : ℕ) (E : Finset Ω), E.card = n → ∀ ω,
    W.Closed θ (W.clo θ E ω) ∧ W.clo θ E ω ⊆ E ∧ (ω ∈ E → ω ∈ W.clo θ E ω) ∧
      ∀ ω', ω' ∈ W.clo θ E ω → W.clo θ E ω' = W.clo θ E ω := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hE ω
    cases hc : W.cand θ E with
    | none =>
      rw [W.clo_none hc]
      exact ⟨W.cand_none hc, subset_refl _, id, fun ω' _ => W.clo_none hc ω'⟩
    | some p =>
      have hlt := W.cstep_lt hc ω
      obtain ⟨h1, h2, h3, h4⟩ := ih _ (hE ▸ hlt) (W.cstep θ E ω) rfl ω
      rw [W.clo_some hc]
      refine ⟨h1, h2.trans (W.cstep_subset _ _ _), fun hω => h3 (W.mem_cstep hω), fun ω' hω' => ?_⟩
      have hc' : W.cstep θ E ω' = W.cstep θ E ω := W.cstep_cell (h2 hω')
      rw [W.clo_some hc ω', hc']
      exact h4 ω' hω'

theorem clo_closed (E : Finset Ω) (ω : Ω) : W.Closed θ (W.clo θ E ω) := (W.clo_spec _ E rfl ω).1
theorem clo_subset (E : Finset Ω) (ω : Ω) : W.clo θ E ω ⊆ E := (W.clo_spec _ E rfl ω).2.1
theorem mem_clo {E : Finset Ω} {ω : Ω} (h : ω ∈ E) : ω ∈ W.clo θ E ω := (W.clo_spec _ E rfl ω).2.2.1 h
theorem clo_cell {E : Finset Ω} {ω ω' : Ω} (h : ω' ∈ W.clo θ E ω) : W.clo θ E ω' = W.clo θ E ω :=
  (W.clo_spec _ E rfl ω).2.2.2 ω' h

theorem greedy_clo : ∀ (n : ℕ) (E : Finset Ω), E.card = n → ∀ ω,
    (W.greedy θ (W.clo θ E ω) ω).2 = (W.greedy θ E ω).2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hE ω
    cases hc : W.cand θ E with
    | none => rw [W.clo_none hc]
    | some p =>
      rw [W.clo_some hc, W.greedy_some hc]
      exact ih _ (hE ▸ W.cstep_lt hc ω) _ rfl ω

end World
end
end LowerBounds.Votes.Cert
