import Common.Tools.Law

/-! # Two hosts that read a fixed table through a view

Two hosts keep a table that they never change. The first reads the table as it is, and the second reads it through a view that
depends on the state. If each view of a uniform table is uniform, and a step changes the view only at cells that were not read
before, the two runs have the same distribution. -/
noncomputable section
namespace Pingo.Game.Splitting
open Common
open scoped ENNReal
variable {Q α σ τ ρ A B : Type} {R : Q → Type}

theorem mean_weight (μ : PMF A) (w : A → ℝ≥0∞) (g : A → PMF α) (F : A → α → ℝ≥0∞) :
    mean μ (fun a => w a * mean (g a) (F a)) = ∑' y, mean μ fun a => w a * g a y * F a y := by
  unfold mean
  simp only [← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

/-- Here `E r` relates two tables that agree on all cells that are known in the state `r`. The weight `w` reads known cells only. -/
theorem run_view {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (g : (x : Q) → ρ → A → PMF (R x × ρ))
    (e : ρ → A → σ) (e' : ρ → B → τ) (view : ρ → B → A) {μ : PMF A} {ν : PMF B} (E : ρ → A → A → Prop) {Inv : ρ → Prop}
    (one : ∀ x r a, Inv r → h x (e r a) = (g x r a).map fun y => (y.1, e y.2 a))
    (two : ∀ x r b, Inv r → h' x (e' r b) = (g x r (view r b)).map fun y => (y.1, e' y.2 b))
    (reads : ∀ x r a a', Inv r → E r a a' → g x r a = g x r a')
    (keep : ∀ x r a, Inv r → ∀ y ∈ (g x r a).support,
      Inv y.2 ∧ (∀ a a', E y.2 a a' → E r a a') ∧ ∀ b, E r (view r b) (view y.2 b))
    (push : ∀ r, Inv r → ν.map (view r) = μ) {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (ψ : α → ρ → ℝ≥0∞)
    (last : ∀ v r a, φ (v, e r a) = ψ v r) (last' : ∀ v r b, φ' (v, e' r b) = ψ v r)
    (p : Prog Q R α) {r : ρ} (hr : Inv r) (w : A → ℝ≥0∞) (hw : ∀ a a', E r a a' → w a = w a') :
    mean μ (fun a => w a * mean (lawWith h p (e r a)) φ) =
      mean ν fun b => w (view r b) * mean (lawWith h' p (e' r b)) φ' := by
  induction p generalizing r w with
  | ret v => simp only [lawWith, mean_pure, last, last']; rw [← push r hr, mean_map]
  | draw l k ih =>
    simp only [lawWith, mean_bind, ← mean_mul l]
    rw [mean_comm, mean_comm ν]
    exact mean_congr _ fun b _ => ih b hr w hw
  | ask x k ih =>
    simp only [lawWith, mean_bind, one x r _ hr, two x r _ hr, mean_map]
    rw [mean_weight, mean_weight ν (fun b => w (view r b)) fun b => g x r (view r b)]
    refine tsum_congr fun y => ?_
    by_cases hy : ∃ a, y ∈ (g x r a).support
    · obtain ⟨a, hy⟩ := hy
      obtain ⟨i, m, v⟩ := keep x r a hr y hy
      rw [ih y.1 i (fun a => w a * g x r a y) fun a a' t => by rw [hw a a' (m a a' t), reads x r a a' hr (m a a' t)]]
      exact mean_congr _ fun b _ => by rw [hw _ _ (v b), reads x r _ _ hr (v b)]
    · have z a : g x r a y = 0 := by_contra fun t => hy ⟨a, t⟩
      simp only [z, mul_zero, zero_mul, mean_const]

/-- A uniform table, read at distinct cells, is uniform. -/
theorem unif_reads {γ κ ι : Type} {Y : γ → Type} [Fintype ((c : γ) → ι → Y c)] [Fintype ((c : γ) → κ → Y c)] [Finite γ] [Finite ι]
    [∀ c, Finite (Y c)] [∀ c, Nonempty (Y c)] (s : γ → κ → ι) (hs : ∀ c, Function.Injective (s c)) (F : _ → ℝ≥0∞) :
    mean (unif ((c : γ) → ι → Y c)) (fun f => F fun c k => f c (s c k)) = mean (unif ((c : γ) → κ → Y c)) F := by
  classical
  let O c := (Set.range (s c))ᶜ
  let t c : κ ⊕ O c ≃ ι := ((Equiv.ofInjective _ (hs c)).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have : Fintype ((c : γ) → O c → Y c) := Fintype.ofFinite _
  let u : ((c : γ) → ι → Y c) ≃ ((c : γ) → κ → Y c) × ((c : γ) → O c → Y c) :=
    (Equiv.piCongrRight fun c => ((t c).symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow ..)).trans
      (Equiv.arrowProdEquivProdArrow ..)
  refine (mean_unif_congr u fun y => F y.1).trans ?_
  rw [mean_unif_prod]; simp only [mean_const]
end Pingo.Game.Splitting
