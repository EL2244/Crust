import ExactSeeds.Proof.ReducePlan
/-! # Comparing two ways to answer calls on the ledger -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal

section Support
variable {α β : Type} {Rel : α → β → Prop} {p : PMF α} {p' : PMF β}
/-- Each value on the left has a partner. -/
theorem coupled_left (c : Coupled Rel 1 0 p p') : ∀ a ∈ p.support, ∃ b, Rel a b := by
  have h := c (fun a => ind (¬ ∃ b, Rel a b)) (fun _ => 0) (fun _ => ind_le_one _) fun a b r => (ind_neg fun n => n ⟨b, r⟩).le
  simp only [mean_const, mul_zero, add_zero, nonpos_iff_eq_zero] at h
  exact fun a ha => not_not.1 ((mean_ind_eq_zero p _).1 h a ha)
/-- Each value on the right has a partner. -/
theorem coupled_right (c : Coupled Rel 1 0 p p') : ∀ b ∈ p'.support, ∃ a, Rel a b := by
  have h := c (fun _ => 1) (fun b => ind (∃ a, Rel a b)) (fun _ => le_rfl) fun a b r => (ind_pos ⟨a, r⟩).ge
  simp only [mean_const, one_mul, add_zero] at h
  have e := mean_ind_add_not p' fun b => ∃ a, Rel a b
  have e1 : mean p' (fun b => ind (∃ a, Rel a b)) = 1 := le_antisymm (mean_ind_le_one _ _) h
  rw [e1] at e
  have z : mean p' (fun b => ind (¬ ∃ a, Rel a b)) = 0 := by
    have := (ENNReal.add_right_inj ENNReal.one_ne_top).1 (e.trans (add_zero 1).symm)
    exact this
  exact fun b hb => not_not.1 ((mean_ind_eq_zero p' _).1 z b hb)
/-- A fact on the support of the left side joins the relation. -/
theorem coupled_and_left {k ε : ℝ≥0∞} (c : Coupled Rel k ε p p') {I : α → Prop} (h : ∀ a ∈ p.support, I a) :
    Coupled (fun a b => Rel a b ∧ I a) k ε p p' := fun F F' h1 hF => by
  have e : mean p F = mean p fun a => if I a then F a else 0 := mean_congr p fun a ha => (if_pos (h a ha)).symm
  rw [e]
  refine c _ F' (fun a => ?_) fun a b r => ?_
  · split_ifs
    · exact h1 a
    · exact zero_le_one
  · split_ifs with i
    · exact hF a b ⟨r, i⟩
    · exact zero_le
/-- A fact on the support of the right side joins the relation. -/
theorem coupled_and_right {k ε : ℝ≥0∞} (c : Coupled Rel k ε p p') {I : β → Prop} (h : ∀ b ∈ p'.support, I b) :
    Coupled (fun a b => Rel a b ∧ I b) k ε p p' := fun F F' h1 hF => by
  have e : mean p' F' = mean p' fun b => if I b then F' b else 1 := mean_congr p' fun b hb => (if_pos (h b hb)).symm
  rw [e]
  refine c F _ h1 fun a b r => ?_
  split_ifs with i
  · exact hF a b ⟨r, i⟩
  · exact h1 a
end Support

variable {X : Ctx} {τ τ' τ'' : Type} {op : Op X τ} {op' : Op X τ'} {op'' : Op X τ''} {t : τ} {t' : τ'} {t'' : τ''}
theorem Under.trans (h : Under op t op' t') (h' : Under op' t' op'' t'') : Under op t op'' t'' :=
  fun α D φ hφ => (h α D φ hφ).trans (h' α D φ hφ)
/-- Two ways whose answers to admitted calls are coupled, under a relation that reads the ledger. -/
theorem under_of_coupled (hK : Orderly) (Rel : Ledger X → τ → τ' → Prop) (h0 : Rel (Ledger.empty X) t t')
    (h : ∀ x L s s', L.Wf → L.Allowed x → Rel L s s' →
      Coupled (fun r r' => r.1 = r'.1 ∧ Rel (L.record x r.1) r.2 r'.2) 1 0 (op x L s) (op' x L s')) : Under op t op' t' := by
  intro α D φ hφ
  have key : ∀ (s : Ledger X × τ) (s' : Ledger X × τ'), s.1 = s'.1 → s.1.Wf → Rel s.1 s.2 s'.2 →
      mean (lawWith (guard op) D s) (fun r => φ r.1) ≤ mean (lawWith (guard op') D s') fun r => φ r.1 := by
    induction D with
    | ret a => intro s s' _ _ _; simp only [lawWith, mean_pure, le_refl]
    | draw p k ih => intro s s' e w r; simp only [lawWith, mean_bind]; exact mean_mono p fun b _ => ih b s s' e w r
    | ask x k ih =>
      rintro ⟨L, s⟩ ⟨L', s'⟩ (rfl : L = L') w r
      simp only [lawWith, mean_bind, guard]
      split_ifs with a
      · simp only [mean_map]
        have c := h x L s s' w a r _
          (fun u => mean (lawWith (guard op') (k (L.record x u.1)) (L.record x u.1, u.2)) fun v => φ v.1) (fun u => mean_le_one (lawWith (guard op) (k (L.record x u.1)) (L.record x u.1, u.2))
          fun v => hφ v.1) fun u u' e => ?_
        · simpa using c
        · rw [← e.1]; exact ih _ (_, u.2) (_, u'.2) rfl ((hK X).2 L x _ w a) e.2
      · simp only [mean_pure]; exact ih L (L, s) (L, s') rfl w r
  exact key _ _ rfl (hK X).1 h0
/-- Two ways that agree on admitted calls. -/
theorem under_of_eq (hK : Orderly) {op op' : Op X τ} (t : τ) (h : ∀ x L s, L.Wf → L.Allowed x → op x L s = op' x L s) :
    Under op t op' t :=
  under_of_coupled hK (fun _ s s' => s = s') rfl fun x L s s' w a e => by
    subst e; rw [h x L s w a]
    exact (Coupled.refl _).mono (fun r r' e => by subst e; exact ⟨rfl, rfl⟩) le_rfl le_rfl
end ExactSeeds.Proof.Reduce
