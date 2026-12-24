import Common.Tools.Ratio
import Common.Tools.Law

/-! # Late draws cell by cell, and factors that a potential pays

An eager host keeps a secret cell for each name. A late host keeps public data alone, and gives each cell a distribution given these
data. If each call reads one cell, and the two hosts agree on this cell, they agree on whole runs. No product over the cells is formed:
the distribution of all cells is only asked to stay the same when one cell is drawn again. -/
noncomputable section
namespace MoulinCores
open Common Function Classical
open scoped ENNReal
variable {Q α υ σ ι β : Type} {R : Q → Type}

/-- Draws the cell `a` again, from `p`. -/
def redraw (a : ι) (p : PMF β) (μ : PMF (ι → β)) : PMF (ι → β) := μ.bind fun m => p.map (update m a)
theorem redraw_redraw (a : ι) (p p' : PMF β) (μ : PMF (ι → β)) : redraw a p (redraw a p' μ) = redraw a p μ := by
  simp only [redraw, PMF.bind_bind, PMF.bind_map]
  refine congrArg μ.bind (funext fun m => ?_)
  have : (fun m' => p.map (update m' a)) ∘ update m a = fun _ => p.map (update m a) :=
    funext fun h => congrArg p.map (funext fun h' => update_idem ..)
  rw [this, PMF.bind_const]
theorem redraw_comm {a b : ι} (h : a ≠ b) (p p' : PMF β) (μ : PMF (ι → β)) :
    redraw a p (redraw b p' μ) = redraw b p' (redraw a p μ) := by
  simp only [redraw, PMF.bind_bind, PMF.bind_map]
  refine congrArg μ.bind (funext fun m => ?_)
  simp only [PMF.map, comp_def]
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun x => congrArg _ (funext fun y => by rw [update_comm h]))
theorem redraw_pure (a : ι) (m : ι → β) : redraw a (.pure (m a)) (.pure m) = .pure m := by
  simp [redraw, PMF.pure_map]

/-- One call reads and changes the cell `a` alone, as `f` says, and the late host draws the reply first and the cell after it. -/
structure OneCell (L : (x : Q) → υ → PMF (R x × υ)) (E : (x : Q) → σ × (ι → β) → PMF (R x × σ × (ι → β))) (pr : υ → σ)
    (post : υ → ι → PMF β) (x : Q) (u : υ) (a : ι) (f : β → PMF (R x × σ × β)) : Prop where
  reads : ∀ m, E x (pr u, m) = (f (m a)).map fun r => (r.1, r.2.1, update m a r.2.2)
  agrees : (post u a).bind f = (L x u).bind fun r => (post r.2 a).map fun h => (r.1, pr r.2, h)
  others : ∀ r ∈ (L x u).support, ∀ b, b ≠ a → post r.2 b = post u b

variable {L : (x : Q) → υ → PMF (R x × υ)} {E : (x : Q) → σ × (ι → β) → PMF (R x × σ × (ι → β))} {pr : υ → σ} {post : υ → ι → PMF β}
/-- A call that reads no cell. -/
theorem OneCell.idle {x : Q} {u : υ} (a : ι) (h : ∀ m, E x (pr u, m) = (L x u).map fun r => (r.1, pr r.2, m))
    (same : ∀ r ∈ (L x u).support, ∀ b, post r.2 b = post u b) :
    OneCell L E pr post x u a fun c => (L x u).map fun r => (r.1, pr r.2, c) where
  reads m := by rw [h, PMF.map_comp]; simp [comp_def]
  agrees := by
    simp only [PMF.map, comp_def]
    rw [PMF.bind_comm]
    exact bind_congr_support _ fun r hr => by rw [same r hr]
  others r hr b _ := same r hr b

/-- **Late draws.** The result and the public state have one distribution under both hosts. -/
theorem lawWith_late (Inv : υ → Prop) (keeps : ∀ x u, Inv u → ∀ r ∈ (L x u).support, Inv r.2)
    (step : ∀ x u, Inv u → ∃ a f, OneCell L E pr post x u a f) (D : Prog Q R α) :
    ∀ (u : υ) (μ : PMF (ι → β)), Inv u → (∀ a, redraw a (post u a) μ = μ) →
      (μ.bind fun m => (lawWith E D (pr u, m)).map fun r => (r.1, r.2.1)) = (lawWith L D u).map fun r => (r.1, pr r.2) := by
  induction D with
  | ret a => intro u μ _ _; simp [lawWith, PMF.pure_map]
  | draw d k ih =>
    intro u μ hu hμ
    simp only [lawWith, PMF.map_bind]
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun b => ih b u μ hu hμ)
  | ask x k ih =>
    intro u μ hu hμ
    obtain ⟨a, f, c⟩ := step x u hu
    let G (r : R x) (s : σ × (ι → β)) := (lawWith E (k r) s).map fun r => (r.1, r.2.1)
    have e1 (m : ι → β) : ((post u a).bind fun h => (E x (pr u, update m a h)).bind fun r => G r.1 r.2) =
        (L x u).bind fun r => (post r.2 a).bind fun h => G r.1 (pr r.2, update m a h) := by
      have := congrArg (fun z => z.bind fun r : R x × σ × β => G r.1 (r.2.1, update m a r.2.2)) c.agrees
      simp only [PMF.bind_bind, PMF.bind_map, comp_def] at this
      rw [← this]
      refine congrArg _ (funext fun h => ?_)
      rw [c.reads, PMF.bind_map]
      simp only [comp_def, update_self, update_idem]
    calc (μ.bind fun m => (lawWith E (.ask x k) (pr u, m)).map fun r => (r.1, r.2.1))
        = (redraw a (post u a) μ).bind fun m => (E x (pr u, m)).bind fun r => G r.1 r.2 := by
          rw [hμ]; simp only [lawWith, PMF.map_bind, G]
      _ = (L x u).bind fun r => (redraw a (post r.2 a) μ).bind fun m => G r.1 (pr r.2, m) := by
          simp only [redraw, PMF.bind_bind, PMF.bind_map, comp_def, e1]
          rw [PMF.bind_comm]
      _ = _ := by
          simp only [lawWith, PMF.map_bind]
          refine bind_congr_support _ fun r hr => ih r.1 r.2 _ (keeps x u hu r hr) fun b => ?_
          by_cases hb : b = a
          · rw [hb, redraw_redraw]
          · rw [c.others r hr b hb, redraw_comm hb, hμ]

/-- The same from a start at which all cells are fixed. -/
theorem lawWith_late_start (Inv : υ → Prop) (keeps : ∀ x u, Inv u → ∀ r ∈ (L x u).support, Inv r.2)
    (step : ∀ x u, Inv u → ∃ a f, OneCell L E pr post x u a f) (D : Prog Q R α) (u : υ) (m : ι → β) (hu : Inv u)
    (hm : ∀ a, post u a = .pure (m a)) : (lawWith E D (pr u, m)).map (·.1) = (lawWith L D u).map (·.1) := by
  have := congrArg (PMF.map Prod.fst) (lawWith_late Inv keeps step D u (.pure m) hu fun a => by rw [hm, redraw_pure])
  simpa only [PMF.pure_bind, PMF.map_comp, comp_def] using this

/-- **A potential pays the factors.** Two hosts on one state agree at each call, or differ by the ratio `k` at a call that lowers `left`. -/
theorem ratioLe_left {h h' : (x : Q) → σ → PMF (R x × σ)} {k : ℝ≥0∞} (k1 : 1 ≤ k) (Inv : σ → Prop) (left : σ → ℕ)
    (step : ∀ x s, Inv s → (∀ r ∈ (h x s).support, Inv r.2) ∧ (h x s = h' x s ∧ (∀ r ∈ (h x s).support, left r.2 ≤ left s) ∨
      RatioLe k (h x s) (h' x s) ∧ ∀ r ∈ (h x s).support, left r.2 < left s)) (D : Prog Q R α) (φ : α × σ → ℝ≥0∞) :
    ∀ s, Inv s → mean (lawWith h D s) φ ≤ k ^ left s * mean (lawWith h' D s) φ := by
  induction D with
  | ret a => intro s _; exact le_mul_of_one_le_left' (one_le_pow₀ k1)
  | draw d f ih =>
    intro s hs
    simp only [lawWith, mean_bind]
    rw [← mean_mul]
    exact mean_mono _ fun b _ => ih b s hs
  | ask x f ih =>
    intro s hs
    obtain ⟨keeps, ⟨e, hl⟩ | ⟨e, hl⟩⟩ := step x s hs
    · simp only [lawWith, mean_bind, ← e]
      rw [← mean_mul]
      exact mean_mono _ fun r hr => (ih r.1 r.2 (keeps r hr)).trans (by gcongr; exact hl r hr)
    · simp only [lawWith, mean_bind]
      by_cases h0 : left s = 0
      · obtain ⟨r, hr⟩ := (h x s).support_nonempty
        exact absurd (hl r hr) (by omega)
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
      calc _ ≤ mean (h x s) fun r => k ^ n * mean (lawWith h' (f r.1) r.2) φ :=
            mean_mono _ fun r hr => (ih r.1 r.2 (keeps r hr)).trans (by gcongr; have := hl r hr; omega)
        _ ≤ k * mean (h' x s) fun r => k ^ n * mean (lawWith h' (f r.1) r.2) φ := e.mean_le _
        _ = _ := by rw [mean_mul, hn, pow_succ', mul_assoc]

end MoulinCores
