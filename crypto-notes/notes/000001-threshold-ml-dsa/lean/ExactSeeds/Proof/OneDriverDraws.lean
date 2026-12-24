import ExactSeeds.Proof.OneDriver
/-! # Drivers that draw nothing suffice

For two hosts with hidden states, each program has a pruned form with no draw at which the gap between the two values is
no smaller. The proof goes by induction on the program, over pairs of finite measures on the states. At a draw, some branch
has a gap of at least the mean. At a call, each answer splits off its part of both measures. -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common Online
open LowerBounds.Exact (law fixedHash Plain law_bind law_draw)
open scoped BigOperators ENNReal

section General
variable {Q α σ σ₁ σ₂ : Type} {R : Q → Type}

/-- The value of a program under a host whose first state has the measure `μ`. -/
def weighed (h : (x : Q) → σ → Plain (R x × σ)) (g : α × σ → ℝ≥0∞) (P : Prog Q R α) (μ : σ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' s, μ s * mean (law (P.serve h s)) g
/-- The measure on states after the call `x` got the answer `r`. -/
def stepped (h : (x : Q) → σ → Plain (R x × σ)) (μ : σ → ℝ≥0∞) (x : Q) (r : R x) : σ → ℝ≥0∞ :=
  fun s' => ∑' s, μ s * law (h x s) (r, s')

theorem weighed_le (h : (x : Q) → σ → Plain (R x × σ)) {g : α × σ → ℝ≥0∞} (hg : ∀ r, g r ≤ 1) (P : Prog Q R α)
    (μ : σ → ℝ≥0∞) : weighed h g P μ ≤ ∑' s, μ s :=
  ENNReal.tsum_le_tsum fun _ => mul_le_of_le_one_right' (mean_le_one _ hg)

theorem weighed_ne_top (h : (x : Q) → σ → Plain (R x × σ)) {g : α × σ → ℝ≥0∞} (hg : ∀ r, g r ≤ 1) (P : Prog Q R α)
    {μ : σ → ℝ≥0∞} (hμ : ∑' s, μ s ≠ ⊤) : weighed h g P μ ≠ ⊤ := ne_top_of_le_ne_top hμ (weighed_le h hg P μ)

theorem stepped_le (h : (x : Q) → σ → Plain (R x × σ)) (μ : σ → ℝ≥0∞) (x : Q) (r : R x) :
    ∑' s', stepped h μ x r s' ≤ ∑' s, μ s := by
  unfold stepped
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun s => ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_of_le_one_right' ?_
  rw [← (law (h x s)).tsum_coe]
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun s' => (r, s')) (fun _ _ e => (Prod.mk.inj e).2) _

theorem weighed_draw {β : Type} (h : (x : Q) → σ → Plain (R x × σ)) (g : α × σ → ℝ≥0∞) (p : PMF β)
    (k : β → Prog Q R α) (μ : σ → ℝ≥0∞) : weighed h g (.draw p k) μ = mean p fun b => weighed h g (k b) μ := by
  have e (s : σ) : mean (law ((Prog.draw p k).serve h s)) g = mean p fun b => mean (law ((k b).serve h s)) g := by
    show mean (law (.draw p fun b => (k b).serve h s)) g = _
    rw [law_draw, mean_bind]
  simp only [weighed, e]
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => tsum_congr fun s => tsum_congr fun r => ?_
  ring

theorem weighed_ask (h : (x : Q) → σ → Plain (R x × σ)) (g : α × σ → ℝ≥0∞) (x : Q) (k : R x → Prog Q R α)
    (μ : σ → ℝ≥0∞) : weighed h g (.ask x k) μ = ∑' r, weighed h g (k r) (stepped h μ x r) := by
  have e (s : σ) : mean (law ((Prog.ask x k).serve h s)) g =
      ∑' r, ∑' s', law (h x s) (r, s') * mean (law ((k r).serve h s')) g := by
    show mean (law (h x s >>= fun r => (k r.1).serve h r.2)) g = _
    rw [law_bind, mean_bind, mean, ENNReal.tsum_prod']
  simp only [weighed, e, stepped, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun s' => tsum_congr fun s => ?_
  ring

/-- Some value is at least as good as the mean, for a gap written with no subtraction. -/
theorem exists_branch {β : Type} (p : PMF β) (A B : β → ℝ≥0∞) (hA : mean p A ≠ ⊤) (hB : mean p B ≠ ⊤) :
    ∃ b, mean p A + B b ≤ A b + mean p B := by
  by_contra hn
  push Not at hn
  obtain ⟨b, hb⟩ := p.support_nonempty
  have lt : mean p (fun b => A b + mean p B) < mean p fun b => mean p A + B b := by
    refine ENNReal.tsum_lt_tsum (i := b) ?_ (fun a => mul_le_mul_right (hn a).le _) ?_
    · have : mean p (fun b => A b + mean p B) ≠ ⊤ := by
        rw [mean_add, mean_const]; exact ENNReal.add_ne_top.2 ⟨hA, hB⟩
      exact this
    · exact ENNReal.mul_lt_mul_right hb (PMF.apply_ne_top _ _) (hn b)
  rw [mean_add, mean_add, mean_const, mean_const] at lt
  exact lt_irrefl _ lt

/-- Each program has a form with no draw, no more calls and no smaller gap. -/
theorem exists_pruned (h₁ : (x : Q) → σ₁ → Plain (R x × σ₁)) (h₂ : (x : Q) → σ₂ → Plain (R x × σ₂))
    {g₁ : α × σ₁ → ℝ≥0∞} {g₂ : α × σ₂ → ℝ≥0∞} (b₁ : ∀ r, g₁ r ≤ 1) (b₂ : ∀ r, g₂ r ≤ 1) {k : ℝ≥0∞} (hk : k ≠ ⊤)
    (P : Prog Q R α) : ∀ (μ₁ : σ₁ → ℝ≥0∞) (μ₂ : σ₂ → ℝ≥0∞), ∑' s, μ₁ s ≠ ⊤ → ∑' s, μ₂ s ≠ ⊤ →
      ∃ P' : Prog Q R α, NoDraw P' ∧ (∀ mark n, P.Calls mark n → P'.Calls mark n) ∧
        weighed h₁ g₁ P μ₁ + k * weighed h₂ g₂ P' μ₂ ≤ weighed h₁ g₁ P' μ₁ + k * weighed h₂ g₂ P μ₂ := by
  induction P with
  | ret a => exact fun μ₁ μ₂ _ _ => ⟨.ret a, trivial, fun _ _ h => h, le_rfl⟩
  | draw p c ih =>
    intro μ₁ μ₂ f₁ f₂
    have t₁ := weighed_ne_top h₁ b₁ (.draw p c) f₁
    have t₂ := ENNReal.mul_ne_top hk (weighed_ne_top h₂ b₂ (.draw p c) f₂)
    rw [weighed_draw] at t₁
    rw [weighed_draw, ← mean_mul] at t₂
    obtain ⟨b, hb⟩ := exists_branch p _ _ t₁ t₂
    obtain ⟨P', nd, calls, le⟩ := ih b μ₁ μ₂ f₁ f₂
    refine ⟨P', nd, fun mark n h => calls mark n (h b), ?_⟩
    rw [weighed_draw, weighed_draw, ← mean_mul]
    have fin : weighed h₁ g₁ (c b) μ₁ + k * weighed h₂ g₂ (c b) μ₂ ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨weighed_ne_top h₁ b₁ _ f₁, ENNReal.mul_ne_top hk (weighed_ne_top h₂ b₂ _ f₂)⟩
    refine (ENNReal.add_le_add_iff_right fin).1 ?_
    refine le_trans (le_of_eq ?_) ((add_le_add hb le).trans (le_of_eq ?_)) <;> ring
  | ask x c ih =>
    intro μ₁ μ₂ f₁ f₂
    choose c' nd calls le using fun r => ih r (stepped h₁ μ₁ x r) (stepped h₂ μ₂ x r)
      (ne_top_of_le_ne_top f₁ (stepped_le h₁ μ₁ x r)) (ne_top_of_le_ne_top f₂ (stepped_le h₂ μ₂ x r))
    refine ⟨.ask x c', nd, fun mark n h => ⟨h.1, fun r => calls r mark _ (h.2 r)⟩, ?_⟩
    simp only [weighed_ask, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum le

theorem weighed_pure (h : (x : Q) → σ → Plain (R x × σ)) (g : α × σ → ℝ≥0∞) (P : Prog Q R α) (s : σ) :
    weighed h g P (PMF.pure s) = mean (law (P.serve h s)) g :=
  mean_pure s fun s => mean (law (P.serve h s)) g

/-- A bound between two hosts holds for all programs if it holds for those that draw nothing. -/
theorem le_of_noDraw (h₁ : (x : Q) → σ₁ → Plain (R x × σ₁)) (h₂ : (x : Q) → σ₂ → Plain (R x × σ₂)) (s₁ : σ₁) (s₂ : σ₂)
    {g₁ : α × σ₁ → ℝ≥0∞} {g₂ : α × σ₂ → ℝ≥0∞} (b₁ : ∀ r, g₁ r ≤ 1) (b₂ : ∀ r, g₂ r ≤ 1) {k e : ℝ≥0∞} (hk : k ≠ ⊤)
    (mark : Q → Bool) (n : ℕ)
    (h : ∀ P : Prog Q R α, NoDraw P → P.Calls mark n →
      mean (law (P.serve h₁ s₁)) g₁ ≤ k * mean (law (P.serve h₂ s₂)) g₂ + e)
    (P : Prog Q R α) (hP : P.Calls mark n) : mean (law (P.serve h₁ s₁)) g₁ ≤ k * mean (law (P.serve h₂ s₂)) g₂ + e := by
  obtain ⟨P', nd, calls, le⟩ := exists_pruned h₁ h₂ b₁ b₂ hk P (PMF.pure s₁) (PMF.pure s₂)
    (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top) (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  simp only [weighed_pure] at le
  have fin : k * mean (law (P'.serve h₂ s₂)) g₂ ≠ ⊤ := ENNReal.mul_ne_top hk (mean_ne_top _ b₂)
  refine (ENNReal.add_le_add_iff_right fin).1 (le.trans ?_)
  refine (add_le_add (h P' nd (calls mark n hP)) le_rfl).trans (le_of_eq ?_)
  ring
end General

theorem draws : Draws := fun S _ _ _ c₁ c₂ _ _ _ _ N b₁ b₂ hk h P hP =>
  le_of_noDraw (host S (fun y => call y) c₁) (host S (fun y => call y) c₂) ⟨[], []⟩ ⟨[], []⟩ b₁ b₂ hk _ N h P hP
end ExactSeeds.Proof.One
