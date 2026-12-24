import Common.Tools.Law
/-! # A value that is drawn early and read late -/
noncomputable section
namespace Graupel.Keygen.Whole.Late
open Classical Common
open scoped ENNReal
variable {Q α γ σ : Type} {R : Q → Type}

/-- The value c is drawn from μ before a run under the host h c. While the state is not open, each step either has one law
for all c, or opens the state for all c. The potential Φ bounds the states that are not open, and Ψ c the open ones. Both
may read the count of marked calls that are left. -/
theorem late {μ : PMF γ} {h : γ → (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool} {Inv : γ → σ → Prop} {Op : σ → Prop}
    {Φ : ℕ → σ → ℝ≥0∞} {Ψ : γ → ℕ → σ → ℝ≥0∞} {φ : γ → α × σ → ℝ≥0∞}
    (keeps : ∀ c x s, Inv c s → ∀ r ∈ (h c x s).support, Inv c r.2)
    (step : ∀ x s n, (o x).toNat ≤ n → (∀ c, Inv c s) → ¬ Op s →
      (∃ l : PMF (R x × σ), (∀ c, h c x s = l) ∧ (∀ r ∈ l.support, ¬ Op r.2) ∧
        mean l (fun r => Φ (n - (o x).toNat) r.2) ≤ Φ n s) ∨
      ((∀ c, ∀ r ∈ (h c x s).support, Op r.2) ∧
        mean μ (fun c => mean (h c x s) fun r => Ψ c (n - (o x).toNat) r.2) ≤ Φ n s))
    (opened : ∀ c (p : Prog Q R α) n s, Law.Calls o p n → Inv c s → Op s → mean (lawWith (h c) p s) (φ c) ≤ Ψ c n s)
    (shut : ∀ a n s, (∀ c, Inv c s) → ¬ Op s → mean μ (fun c => φ c (a, s)) ≤ Φ n s)
    {p : Prog Q R α} {n : ℕ} (hp : Law.Calls o p n) {s : σ} (hs : ∀ c, Inv c s) (ho : ¬ Op s) :
    mean μ (fun c => mean (lawWith (h c) p s) (φ c)) ≤ Φ n s := by
  induction p generalizing n s with
  | ret a => simpa only [lawWith, mean_pure] using shut a n s hs ho
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact mean_le _ fun b hb => ih b (hp b hb) hs ho
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases step x s n hp.1 hs ho with ⟨l, same, closed, le⟩ | ⟨opens, le⟩
    · simp only [same]
      rw [mean_comm]
      exact (mean_mono _ fun r hr =>
        ih r.1 (hp.2 _) (fun c => keeps c x s (hs c) r (same c ▸ hr)) (closed r hr)).trans le
    · exact (mean_mono _ fun c _ => mean_mono _ fun r hr =>
        opened c _ _ _ (hp.2 _) (keeps c x s (hs c) r hr) (opens c r hr)).trans le

/-- A result as far as it may not depend on the value: whole if the state is not open, and else its part under π. -/
def seen {τ β : Type} (Op : σ → Prop) (π : σ → τ) (r : β × σ) : τ ⊕ β × σ := if Op r.2 then .inl (π r.2) else .inr r

/-- The same bound for steps that open the state on some results alone. The potential Ψ c reads an open state through π. -/
theorem late_seen {τ : Type} {μ : PMF γ} {h : γ → (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool} {Inv : γ → σ → Prop}
    {Op : σ → Prop} {π : σ → τ} {Φ : ℕ → σ → ℝ≥0∞} {Ψ : γ → ℕ → τ → ℝ≥0∞} {φ : γ → α × σ → ℝ≥0∞}
    (keeps : ∀ c x s, Inv c s → ∀ r ∈ (h c x s).support, Inv c r.2)
    (same : ∀ x s, (∀ c, Inv c s) → ¬ Op s → ∀ c c', (h c x s).map (seen Op π) = (h c' x s).map (seen Op π))
    (falls : ∀ c x s n, (o x).toNat ≤ n → Inv c s → mean (h c x s) (fun r => Φ (n - (o x).toNat) r.2) ≤ Φ n s)
    (opens : ∀ n s, Op s → mean μ (fun c => Ψ c n (π s)) ≤ Φ n s)
    (opened : ∀ c (p : Prog Q R α) n s, Law.Calls o p n → Inv c s → Op s → mean (lawWith (h c) p s) (φ c) ≤ Ψ c n (π s))
    (shut : ∀ a n s, (∀ c, Inv c s) → ¬ Op s → mean μ (fun c => φ c (a, s)) ≤ Φ n s)
    {p : Prog Q R α} {n : ℕ} (hp : Law.Calls o p n) {s : σ} (hs : ∀ c, Inv c s) (ho : ¬ Op s) :
    mean μ (fun c => mean (lawWith (h c) p s) (φ c)) ≤ Φ n s := by
  obtain ⟨c₀, -⟩ := μ.support_nonempty
  induction p generalizing n s with
  | ret a => simpa only [lawWith, mean_pure] using shut a n s hs ho
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact mean_le _ fun b hb => ih b (hp b hb) hs ho
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    let W (c : γ) : τ ⊕ R x × σ → ℝ≥0∞ :=
      Sum.elim (Ψ c (n - (o x).toNat)) fun r => mean (lawWith (h c) (k r.1) r.2) (φ c)
    calc _ ≤ mean μ fun c => mean ((h c x s).map (seen Op π)) (W c) := by
          refine mean_mono _ fun c _ => (mean_mono _ fun r hr => ?_).trans (Eq.ge (mean_map ..))
          by_cases e : Op r.2
          · rw [seen, if_pos e]; exact opened c _ _ _ (hp.2 _) (keeps c x s (hs c) r hr) e
          · rw [seen, if_neg e]; rfl
      _ = mean (h c₀ x s) fun r => mean μ fun c => W c (seen Op π r) := by
          simp only [same x s hs ho _ c₀, mean_map]; exact mean_comm ..
      _ ≤ mean (h c₀ x s) fun r => Φ (n - (o x).toNat) r.2 := by
          refine mean_mono _ fun r hr => ?_
          by_cases e : Op r.2
          · rw [seen, if_pos e]; exact opens _ _ e
          · rw [seen, if_neg e]
            refine ih r.1 (hp.2 _) (fun c => keeps c x s (hs c) r ?_) e
            have : seen Op π r ∈ ((h c x s).map (seen Op π)).support :=
              same x s hs ho c c₀ ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
            obtain ⟨r', hr', e'⟩ := (PMF.mem_support_map_iff ..).1 this
            rw [seen, seen, if_neg e] at e'
            split at e'
            · cases e'
            · exact Sum.inr.inj e' ▸ hr'
      _ ≤ _ := falls c₀ x s n hp.1 (hs c₀)

/-- A function on a finite group that takes each shift of its value from a shift of its argument meets a given value with
the chance one in the number of values. -/
theorem mean_shift {G H : Type} [AddGroup G] [AddGroup H] {_ : Fintype G} {_ : Nonempty G} [Fintype H] (f : G → H)
    (hf : ∀ a, ∃ g, ∀ x, f (g + x) = a + f x) (y : H) : mean (unif G) (fun x => ind (f x = y)) = (Fintype.card H : ℝ≥0∞)⁻¹ := by
  choose g hg using hf
  calc _ = mean (unif H) fun a => mean (unif G) fun x => ind (a + f x = y) := by
        refine (mean_const ..).symm.trans (mean_congr _ fun a _ => ?_)
        simp only [← hg]
        exact (mean_unif_equiv (Equiv.addLeft (g a)) fun x => ind (f x = y)).symm
    _ = _ := by
        rw [mean_comm]
        refine (mean_congr _ fun x _ => ?_).trans (mean_const ..)
        simp only [← eq_sub_iff_add_eq, mean_ind_eq, unif_apply]
end Graupel.Keygen.Whole.Late
