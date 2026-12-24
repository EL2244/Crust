import Common.Tools.Coupled
import Common.Tools.Ratio

/-! # Runs from families of states over a hidden value, with weights -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Classical
open scoped ENNReal
variable {Q σ τ M M' α : Type} {R : Q → Type}

/-- A coupling may assume that both values can occur. -/
theorem coupled_support {β γ : Type} {Rel : β → γ → Prop} {k : ℝ≥0∞} {a : PMF β} {b : PMF γ} (c : Coupled Rel k 0 a b) :
    Coupled (fun x y => Rel x y ∧ x ∈ a.support ∧ y ∈ b.support) k 0 a b := fun F F' h1 hF => by
  have := c (fun x => if x ∈ a.support then F x else 0) (fun y => if y ∈ b.support then F' y else ⊤)
    (fun x => by split_ifs; exacts [h1 x, zero_le]) fun x y r => by
      split_ifs with hx hy
      exacts [hF x y ⟨r, hx, hy⟩, le_top, zero_le, zero_le]
  rwa [mean_congr a (g' := F) fun x hx => if_pos hx, mean_congr b (g' := F') fun y hy => if_pos hy] at this

section
variable (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ)) (D : PMF M) (D' : PMF M')
  (I : σ → Prop) (I' : τ → Prop) (Dead : σ → Prop) (Fam : (M → σ) → (M' → τ) → ℝ≥0∞ → Prop)
/-- Two tests compare on all families. -/
def Compare {β : Type} (F : β × σ → ℝ≥0∞) (F' : β × τ → ℝ≥0∞) : Prop := (∀ r, F r ≤ 1) ∧ (∀ a u, I u → Dead u → F (a, u) = 0) ∧
  ∀ a s t k, Fam s t k → (∀ μ, I (s μ)) → (∀ b, I' (t b)) → mean D (fun μ => F (a, s μ)) ≤ k * mean D' fun b => F' (a, t b)
/-- One call keeps the comparison. -/
def Step (x : Q) : Prop := ∀ s t k, Fam s t k → (∀ μ, I (s μ)) → (∀ b, I' (t b)) → ∀ F F', Compare D D' I I' Dead Fam F F' →
  mean D (fun μ => mean (h x (s μ)) F) ≤ k * mean D' fun b => mean (h' x (t b)) F'
variable {h h' D D' I I' Dead Fam}
theorem run (step : ∀ x, Step h h' D D' I I' Dead Fam x) (keeps : ∀ x u, I u → ∀ r ∈ (h x u).support, I r.2 ∧ (Dead u → Dead r.2))
    {G : α × σ → ℝ≥0∞} {G' : α × τ → ℝ≥0∞} (last : Compare D D' I I' Dead Fam G G') (P : Prog Q R α) :
    Compare (β := Unit) D D' I I' Dead Fam (fun u => mean (lawWith h P u.2) G) fun u => mean (lawWith h' P u.2) G' := by
  refine ⟨fun _ => mean_le_one _ last.1, fun _ u hu hd => le_antisymm (mean_le _ fun r hr => ?_) zero_le, fun _ => ?_⟩
  · have := lawWith_inv (h := h) (Inv := fun u => I u ∧ Dead u) (fun x u hu r hr => ⟨(keeps x u hu.1 r hr).1, (keeps x u hu.1 r hr).2 hu.2⟩) P ⟨hu, hd⟩ r hr
    exact (last.2.1 r.1 r.2 this.1 this.2).le
  induction P with
  | ret a => intro s t k f i i'; simpa [lawWith] using last.2.2 a s t k f i i'
  | draw l c ih =>
    intro s t k f i i'
    simp only [lawWith, mean_bind]
    rw [mean_comm, mean_comm D', ← mean_mul]
    exact mean_mono _ fun b _ => ih b s t k f i i'
  | ask x c ih =>
    intro s t k f i i'
    simp only [lawWith, mean_bind]
    refine step x s t k f i i' (fun r => mean (lawWith h (c r.1) r.2) G) (fun r => mean (lawWith h' (c r.1) r.2) G')
      ⟨fun _ => mean_le_one _ last.1, fun a u hu hd => le_antisymm (mean_le _ fun r hr => ?_) zero_le, fun a => ih a⟩
    have := lawWith_inv (h := h) (Inv := fun u => I u ∧ Dead u) (fun x u hu r hr => ⟨(keeps x u hu.1 r hr).1, (keeps x u hu.1 r hr).2 hu.2⟩) (c a) ⟨hu, hd⟩ r hr
    exact (last.2.1 r.1 r.2 this.1 this.2).le

/-- A step whose draws do not read the hidden value. -/
theorem of_source {β Ω Ω' : Type} {ω : PMF Ω} {ω' : PMF Ω'} {Rel : Ω → Ω' → Prop} {κ k k' : ℝ≥0∞} (c : Coupled Rel κ 0 ω ω') (hk : κ * k' ≤ k)
    (f : Ω → M → β × σ) (f' : Ω' → M' → β × τ) {F : β × σ → ℝ≥0∞} {F' : β × τ → ℝ≥0∞} (cmp : Compare D D' I I' Dead Fam F F')
    (next : ∀ w w', Rel w w' → w ∈ ω.support → w' ∈ ω'.support → (∀ μ, I (f w μ).2) ∧ (∀ b, I' (f' w' b).2) ∧ ∃ a, (∀ μ, (f w μ).1 = a) ∧ (∀ b, (f' w' b).1 = a) ∧
      Fam (fun μ => (f w μ).2) (fun b => (f' w' b).2) k') :
    mean D (fun μ => mean ω fun w => F (f w μ)) ≤ k * mean D' fun b => mean ω' fun w => F' (f' w b) := by
  rw [mean_comm, mean_comm D']
  have := coupled_support c (fun w => mean D fun μ => F (f w μ)) (fun w => k' * mean D' fun b => F' (f' w b)) (fun _ => mean_le_one _ fun _ => cmp.1 _)
    fun w w' r => by
      obtain ⟨i, i', a, e, e', fam⟩ := next w w' r.1 r.2.1 r.2.2
      have := cmp.2.2 a _ _ _ fam i i'
      have e₁ : (fun μ => F (a, (f w μ).2)) = fun μ => F (f w μ) := funext fun μ => by rw [← e μ]
      have e₂ : (fun b => F' (a, (f' w' b).2)) = fun b => F' (f' w' b) := funext fun b => by rw [← e' b]
      rwa [e₁, e₂] at this
  rw [add_zero, mean_mul, ← mul_assoc] at this
  exact this.trans (mul_le_mul_left hk _)
/-- A step from dead states. -/
theorem of_dead (keeps : ∀ x u, I u → ∀ r ∈ (h x u).support, I r.2 ∧ (Dead u → Dead r.2)) {x : Q} {s : M → σ} (i : ∀ μ, I (s μ)) (d : ∀ μ, Dead (s μ))
    {F : R x × σ → ℝ≥0∞} {F' : R x × τ → ℝ≥0∞} (cmp : Compare D D' I I' Dead Fam F F') (y : ℝ≥0∞) : mean D (fun μ => mean (h x (s μ)) F) ≤ y :=
  (mean_le _ fun μ _ => mean_le _ fun r hr => (cmp.2.1 r.1 r.2 (keeps x _ (i μ) r hr).1 ((keeps x _ (i μ) r hr).2 (d μ))).le).trans zero_le
end

end LargeTables.Run.Blank
