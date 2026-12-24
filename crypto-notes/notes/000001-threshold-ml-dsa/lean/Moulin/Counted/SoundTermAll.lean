import Cost.Proof.Table
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Common Cost.Val Function
open Cost.Data (code)
open scoped ENNReal
variable {I Q α β γ I' Q' α' : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R}

theorem Sim.nearBy' {X Y : Type} {P : α → γ → ℕ → Prop} {l l' : PMF X} (K : ℕ)
    (h : ∀ s, l.toOuterMeasure s ≤ l'.toOuterMeasure s + δ * K) (f : X → Y) {k : X → Prog Q R α} {k' : Y → Run γ}
    (H : ∀ x ∈ l'.support, Sim δ J (fun a y g => P a y (g + K)) (k x) (k' (f x))) :
    Sim δ J P (.draw l k) (.draw (l'.map f) k') := by
  have e : l'.map f = (l'.map fun x => (x, f x)).map Prod.snd := by rw [PMF.map_comp]; rfl
  rw [e]
  refine .draw _ K (fun s => ?_) fun z hz => ?_
  · rw [show (l'.map fun x => (x, f x)).map Prod.fst = l' by rw [PMF.map_comp]; exact PMF.map_id l']; exact h s
  · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact H x hx
variable [Data Q'] [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α]
  [Data I'] [Data α'] [Nonempty α'] [Inj I] [∀ x, Inj (R x)] [Inj Q'] [Inj α']
theorem slack_le' (x : NNReal) {n T : ℕ} (h : n ≤ T) : (x : ℝ≥0∞) * n ≤ .ofReal (x * T) := by
  rw [ENNReal.ofReal_mul x.coe_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_right (Nat.cast_le.2 h) _
end Cost
