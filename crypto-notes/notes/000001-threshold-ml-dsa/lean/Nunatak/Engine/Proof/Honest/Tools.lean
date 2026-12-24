import Common.Tools.Law
/-! # Runs compared up to the first mark

A host may mark its state (the kind of the first slip, in the engine), and a mark stays. The tests here read of a marked state
only its mark. Two facts compare runs under two hosts for such tests: a map of states that commutes with each step
(`abs_run`), and a family of hosts over a table drawn at the start, one of whose entries a step reads once (`once`). -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Function Common
open scoped ENNReal
variable {Q U U' K α Ω : Type} {R : Q → Type}

/-- The test reads of a marked state only its mark, through `g`. -/
def Marked (hd : U → Option K) (g : K → ℝ≥0∞) (Φ : α × U → ℝ≥0∞) : Prop := ∀ r k, hd r.2 = some k → Φ r = g k
/-- Each step keeps a mark. -/
def Sticks (h : (x : Q) → U → PMF (R x × U)) (hd : U → Option K) : Prop :=
  ∀ x u k, hd u = some k → ∀ r ∈ (h x u).support, hd r.2 = some k

theorem mean_eq_const (p : PMF α) {Φ : α → ℝ≥0∞} {k : ℝ≥0∞} (h : ∀ a ∈ p.support, Φ a = k) : mean p Φ = k := by
  rw [mean_congr p h]; exact mean_const _ _

theorem mean_marked {h : (x : Q) → U → PMF (R x × U)} {hd : U → Option K} {g : K → ℝ≥0∞} (hs : Sticks h hd)
    {Φ : α × U → ℝ≥0∞} (hΦ : Marked hd g Φ) (p : Prog Q R α) {u : U} {k : K} (hu : hd u = some k) :
    mean (lawWith h p u) Φ = g k :=
  mean_eq_const _ fun r hr => hΦ r k
    (lawWith_inv (Inv := fun u => hd u = some k) (fun x u hu r hr => hs x u k hu r hr) p hu r hr)

theorem marked_run {h : (x : Q) → U → PMF (R x × U)} {hd : U → Option K} {g : K → ℝ≥0∞} (hs : Sticks h hd)
    {Φ : α × U → ℝ≥0∞} (hΦ : Marked hd g Φ) {β : Type} (k : β → Prog Q R α) :
    Marked hd g fun r : β × U => mean (lawWith h (k r.1) r.2) Φ := fun _ _ hu => mean_marked hs hΦ _ hu

/-- **A map of states that commutes with each step** on unmarked states of an invariant commutes with a run. -/
theorem abs_run {h : (x : Q) → U → PMF (R x × U)} {h' : (x : Q) → U' → PMF (R x × U')} (abs : U → U')
    {hd : U → Option K} {hd' : U' → Option K} {g : K → ℝ≥0∞} {Inv : U → Prop} (hs : Sticks h hd) (hs' : Sticks h' hd')
    (hab : ∀ u, hd' (abs u) = hd u)
    (hi : ∀ x u, Inv u → hd u = none → ∀ r ∈ (h x u).support, hd r.2 = none → Inv r.2)
    (hstep : ∀ x u, Inv u → hd u = none → ∀ Φ : R x × U' → ℝ≥0∞, Marked hd' g Φ →
      mean (h x u) (fun r => Φ (r.1, abs r.2)) = mean (h' x (abs u)) Φ)
    (p : Prog Q R α) (u : U) (hu : Inv u) (hl : hd u = none) (Φ : α × U' → ℝ≥0∞) (hΦ : Marked hd' g Φ) :
    mean (lawWith h p u) (fun r => Φ (r.1, abs r.2)) = mean (lawWith h' p (abs u)) Φ := by
  induction p generalizing u with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_congr _ fun b _ => ih b u hu hl
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rw [← hstep x u hu hl _ (marked_run hs' hΦ k)]
    refine mean_congr _ fun r hr => ?_
    rcases e : hd r.2 with _ | j
    · exact ih r.1 r.2 (hi x u hu hl r hr e) e
    · have hm : Marked hd g fun r : α × U => Φ (r.1, abs r.2) := fun r k hk => hΦ _ k (by rw [hab]; exact hk)
      rw [mean_marked hs hm _ e, mean_marked hs' hΦ _ (by rw [hab]; exact e)]

theorem mean_mul_mean (μ : PMF Ω) (w : Ω → ℝ≥0∞) (p : Ω → PMF α) (A : Ω → α → ℝ≥0∞) :
    mean μ (fun Θ => w Θ * mean (p Θ) (A Θ)) = ∑' r, mean μ fun Θ => w Θ * p Θ r * A Θ r := by
  unfold mean
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun Θ => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  show w Θ * ∑' r, p Θ r * A Θ r = _
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun r => (mul_assoc _ _ _).symm

/-- A family of hosts whose steps give one mean to each marked test at two related tables, from states where the relation
stays, gives one mean along a run. -/
theorem run_local {h : Ω → (x : Q) → U → PMF (R x × U)} {hd : U → Option K} {g : K → ℝ≥0∞} {Inv : U → Prop}
    {Gn : U → Ω → Ω → Prop} (hs : ∀ Θ, Sticks (h Θ) hd)
    (hi : ∀ Θ x u, Inv u → hd u = none → ∀ r ∈ (h Θ x u).support, hd r.2 = none → Inv r.2)
    (gmono : ∀ Θ x u, Inv u → hd u = none → ∀ r ∈ (h Θ x u).support, hd r.2 = none →
      ∀ Θ₁ Θ₂, Gn u Θ₁ Θ₂ → Gn r.2 Θ₁ Θ₂)
    (gloc : ∀ x u, Inv u → hd u = none → ∀ Θ Θ', Gn u Θ Θ' → ∀ Φ : R x × U → ℝ≥0∞, Marked hd g Φ →
      mean (h Θ x u) Φ = mean (h Θ' x u) Φ)
    (p : Prog Q R α) (u : U) (hu : Inv u) (hl : hd u = none) {Θ Θ' : Ω} (hg : Gn u Θ Θ') (Φ : α × U → ℝ≥0∞)
    (hΦ : Marked hd g Φ) : mean (lawWith (h Θ) p u) Φ = mean (lawWith (h Θ') p u) Φ :=
  abs_run (h := h Θ) (h' := h Θ') id (Inv := fun u => Inv u ∧ Gn u Θ Θ') (hs Θ) (hs Θ') (fun _ => rfl)
    (fun x u hu hl r hr hl' => ⟨hi Θ x u hu.1 hl r hr hl', gmono Θ x u hu.1 hl r hr hl' _ _ hu.2⟩)
    (fun x u hu hl Φ hΦ => gloc x u hu.1 hl Θ Θ' hu.2 Φ hΦ) p u ⟨hu, hg⟩ hl Φ hΦ

/-- **An entry read once.** Two families of hosts over a table drawn from `μ`. `Fr u` relates two tables that differ only
where no step has read yet, and `Gn u` two tables that differ only where the second family never reads. The mass of an
unmarked result of the first family reads the table only where that result has read, and at each step the first family may
be swapped for the second under a weight that reads where the state has read and a test that ignores what the second family
never reads. Then the two families give one mean along a run. -/
theorem once (μ : PMF Ω) {h h' : Ω → (x : Q) → U → PMF (R x × U)} {hd : U → Option K} {g : K → ℝ≥0∞} {Inv : U → Prop}
    {Fr Gn : U → Ω → Ω → Prop} (hs : ∀ Θ, Sticks (h Θ) hd) (hs' : ∀ Θ, Sticks (h' Θ) hd)
    (hi : ∀ Θ x u, Inv u → hd u = none → ∀ r ∈ (h Θ x u).support, hd r.2 = none → Inv r.2)
    (hi' : ∀ Θ x u, Inv u → hd u = none → ∀ r ∈ (h' Θ x u).support, hd r.2 = none → Inv r.2)
    (mono : ∀ Θ x u, Inv u → hd u = none → ∀ r ∈ (h Θ x u).support, hd r.2 = none →
      ∀ Θ₁ Θ₂, Fr r.2 Θ₁ Θ₂ → Fr u Θ₁ Θ₂)
    (loc : ∀ x u, Inv u → hd u = none → ∀ r : R x × U, hd r.2 = none → ∀ Θ Θ', Fr r.2 Θ Θ' → h Θ x u r = h Θ' x u r)
    (gmono : ∀ Θ x u, Inv u → hd u = none → ∀ r ∈ (h' Θ x u).support, hd r.2 = none →
      ∀ Θ₁ Θ₂, Gn u Θ₁ Θ₂ → Gn r.2 Θ₁ Θ₂)
    (gloc : ∀ x u, Inv u → hd u = none → ∀ Θ Θ', Gn u Θ Θ' → ∀ Φ : R x × U → ℝ≥0∞, Marked hd g Φ →
      mean (h' Θ x u) Φ = mean (h' Θ' x u) Φ)
    (swap : ∀ x u, Inv u → hd u = none → ∀ w : Ω → ℝ≥0∞, (∀ Θ Θ', Fr u Θ Θ' → w Θ = w Θ') →
      ∀ B : Ω → R x × U → ℝ≥0∞, (∀ Θ, Marked hd g (B Θ)) →
      (∀ r, Inv r.2 → hd r.2 = none → ∀ Θ Θ', Gn r.2 Θ Θ' → B Θ r = B Θ' r) →
      mean μ (fun Θ => w Θ * mean (h Θ x u) (B Θ)) = mean μ fun Θ => w Θ * mean (h' Θ x u) (B Θ))
    (p : Prog Q R α) (u : U) (hu : Inv u) (hl : hd u = none) (w : Ω → ℝ≥0∞) (hw : ∀ Θ Θ', Fr u Θ Θ' → w Θ = w Θ')
    (Φ : α × U → ℝ≥0∞) (hΦ : Marked hd g Φ) :
    mean μ (fun Θ => w Θ * mean (lawWith (h Θ) p u) Φ) = mean μ fun Θ => w Θ * mean (lawWith (h' Θ) p u) Φ := by
  induction p generalizing u w with
  | ret a => rfl
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    simp only [← mean_mul l]
    rw [mean_comm, mean_comm μ]
    exact mean_congr _ fun b _ => ih b u hu hl w hw
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rw [← swap x u hu hl w hw (fun Θ r => mean (lawWith (h' Θ) (k r.1) r.2) Φ) (fun Θ => marked_run (hs' Θ) hΦ k)
      (fun r hr hl' Θ Θ' hg => run_local hs' hi' gmono gloc _ _ hr hl' hg Φ hΦ), mean_mul_mean, mean_mul_mean]
    refine tsum_congr fun r => ?_
    rcases e : hd r.2 with _ | j
    · by_cases hr : ∃ Θ, r ∈ (h Θ x u).support
      · obtain ⟨Θ₀, hr⟩ := hr
        exact ih r.1 r.2 (hi Θ₀ x u hu hl r hr e) e (fun Θ => w Θ * h Θ x u r) fun Θ Θ' hf => by
          rw [hw Θ Θ' (mono Θ₀ x u hu hl r hr e _ _ hf), loc x u hu hl r e Θ Θ' hf]
      · refine mean_congr _ fun Θ _ => ?_
        rw [(PMF.apply_eq_zero_iff _ _).2 fun hm => hr ⟨Θ, hm⟩, mul_zero, zero_mul, zero_mul]
    · refine mean_congr _ fun Θ _ => ?_
      rw [mean_marked (hs Θ) hΦ _ e, mean_marked (hs' Θ) hΦ _ e]
end Nunatak.Engine.Honest
