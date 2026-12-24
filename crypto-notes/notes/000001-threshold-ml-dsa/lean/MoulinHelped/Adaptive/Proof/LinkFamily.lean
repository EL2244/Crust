import MoulinHelped.Adaptive.Proof.LinkDefs
/-! # Means over families of states -/
open Common Common.Hop
noncomputable section
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {D : Type} [Fintype D] [Nonempty D] {α β : Type}

/-- If each y δ keeps up with x along R δ, the family keeps up with x in the mean. -/
theorem avg_family (x : PMF α) (y : D → PMF β) (R : D → α → β → Prop)
    (cov : ∀ δ (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞), (∀ a b, R δ a b → F a ≤ F' b) → avg x F ≤ avg (y δ) F') (H : α → ℝ≥0∞) (F' : D → β → ℝ≥0∞)
    (h : ∀ a (t : D → β), (∀ δ, R δ a (t δ)) → H a ≤ avg (unif D) fun δ => F' δ (t δ)) : avg x H ≤ avg (unif D) fun δ => avg (y δ) (F' δ) := by
  let I (δ : D) (a : α) : ℝ≥0∞ := ⨅ b : {b // R δ a b}, F' δ b
  refine (Up.mean_mono _ fun a _ => ?_).trans ((Up.mean_comm x (unif D) fun a δ => I δ a).trans_le
    (Up.mean_mono _ fun δ _ => cov δ _ _ fun a b r => iInf_le (fun b : {b // R δ a b} => F' δ b) ⟨b, r⟩))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε fin => ?_
  have near (δ : D) : ∃ b, R δ a b ∧ F' δ b ≤ I δ a + ε := by
    have lt : I δ a < ⊤ := by
      by_contra c
      refine fin.ne (top_le_iff.1 ?_)
      refine le_trans ?_ (ENNReal.le_tsum δ)
      dsimp only
      rw [top_le_iff.1 (not_lt.1 c), ENNReal.mul_top]
      exact (PMF.mem_support_iff ..).1 (PMF.mem_support_uniformOfFintype δ)
    obtain ⟨b, hb⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right lt.ne (ENNReal.coe_ne_zero.2 hε.ne'))
    exact ⟨b, b.2, hb.le⟩
  choose t ht using near
  refine (h a t fun δ => (ht δ).1).trans ((Up.mean_mono _ fun δ _ => (ht δ).2).trans_eq ?_)
  rw [Up.mean_add, Up.mean_const]

/-- An induction over the adversary for two families of states. -/
theorem val_le_family {Q σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (Rel : (D → σ) → (D → τ) → Prop) (Dead : σ → Prop) (zero : ∀ a s, Dead s → fin a s = 0)
    (stays : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2)
    (last : ∀ a s t, Rel s t → avg (unif D) (fun u => fin a (s u)) ≤ avg (unif D) fun u => fin' a (t u))
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t → (∀ r s', Dead s' → F (r, s') = 0) →
      (∀ r s' t', Rel s' t' → avg (unif D) (fun u => F (r, s' u)) ≤ avg (unif D) fun u => F' (r, t' u)) →
      avg (unif D) (fun u => avg (h x (s u)) F) ≤ avg (unif D) fun u => avg (h' x (t u)) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → avg (unif D) (fun u => Hop.val h fin p (s u)) ≤ avg (unif D) fun u => Hop.val h' fin' p (t u) := by
  have dead (p : Prog Q R α) : ∀ s, Dead s → Hop.val h fin p s = 0 := by
    induction p with
    | ret a => intro s d; rw [val_ret, zero a s d]
    | draw q k ih => intro s d; rw [val_draw]; exact le_zero_iff.1 (Up.mean_le _ fun b _ => (ih b s d).le)
    | ask x k ih => intro s d; rw [val_ask]; exact le_zero_iff.1 (Up.mean_le _ fun r hr => (ih r.1 r.2 (stays x s d r hr)).le)
  induction p with
  | ret a => intro s t r; simp only [val_ret]; exact last a s t r
  | draw q k ih =>
    intro s t r
    simp only [val_draw]
    rw [Up.mean_comm, Up.mean_comm (unif D)]
    exact Up.mean_mono _ fun b _ => ih b s t r
  | ask x k ih =>
    intro s t r
    simp only [val_ask]
    exact step x s t _ _ r (fun r s' d => dead _ s' d) fun r s' t' => ih r s' t'

/-- One place of a uniform vector may be drawn apart. -/
theorem mean_update {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (F : (ι → D) → ℝ≥0∞) :
    avg (unif (ι → D)) F = avg (unif D) fun d => avg (unif (ι → D)) fun u => F (update u i d) := by
  let e : D × (ι → D) ≃ D × (ι → D) := ⟨fun x => (x.2 i, update x.2 i x.1), fun x => (x.2 i, update x.2 i x.1),
    fun x => by simp, fun x => by simp⟩
  rw [← Up.mean_unif_prod fun x : D × (ι → D) => F (update x.2 i x.1)]
  have one : avg (unif (D × (ι → D))) (fun x => F x.2) = avg (unif (ι → D)) F := by rw [Up.mean_unif_prod]; dsimp only; exact Up.mean_const ..
  exact one.symm.trans (Up.mean_unif_equiv e fun x => F x.2).symm
end MoulinHelped.Adaptive.Link
