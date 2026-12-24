import Moulin.Proof.CoverAlgebra
import Moulin.Proof.Parallel
/-! # Conditional release

One host runs either game, by its state. We compare one attempt in its three stages, from the last to the first. After
`release` the games agree. After `check` the keys are uniform given the true sum `u`, so `δ` is 0 with probability `P^-3`
unless all claims and the returned sum are true. At `check` the mask `φ` makes `u` uniform. -/
noncomputable section
namespace Moulin.Cover
open Classical Common Finset Function Moulin.Proof
open scoped ENNReal
variable {M : Type} [CommRing M] [Algebra M F] {Rows : Type} [Fintype Rows] {κ : Rows → Type} [∀ ρ, Fintype (κ ρ)]

/-- `P^-3`. -/
def eps : ℝ≥0∞ := (Fintype.card F : ℝ≥0∞)⁻¹
abbrev Both (κ : Rows → Type) := Stage (Shares κ) ⊕ Stage (Prop × Shares κ × F)
def both (x : Call M κ) : Both κ → PMF (x.Reply × Both κ)
  | .inl s => (real x s).map fun r => (r.1, .inl r.2)
  | .inr s => (ideal x s).map fun r => (r.1, .inr r.2)

/-- Under a check value other than 0 the fourth message is uniform. -/
theorem covered {δ : F} (hδ : δ ≠ 0) (y y' : Vec 5 Fp) (g : Vec 5 Fp → ℝ≥0∞) :
    mean (unif (Fin 429 → F)) (fun Δ' => g (y + (cover δ Δ' - y'))) = mean (unif (Vec 5 Fp)) g := by
  rw [← mean_map (unif _) (cover δ) fun v => g (y + (v - y')), hides.2 δ hδ]
  exact mean_unif_equiv ((Equiv.subRight y').trans (Equiv.addLeft y)) g

omit [∀ ρ, Fintype (κ ρ)] in
/-- The fourth message, given the true sum `u`. -/
theorem fourth (e : Rows → F) (valid : Prop) (hv : valid ↔ ∀ ρ, e ρ = 0) (u sum : F) (z : Vec 5 Fp) (C : Shares κ) (g : Vec 5 Fp → ℝ≥0∞) (hg : ∀ y, g y ≤ 1) :
    Close eps (mean (unif (Rows → F)) fun Δ => mean (unif (Fin 429 → F)) fun Δ' =>
        g (z + (cover (∑ ρ, Δ ρ * e ρ - u + sum) Δ' - C.cover sum)))
      (mean (simRelease C sum (if valid ∧ sum = u then some z else none)) g) := by
  by_cases he : ∀ ρ, e ρ = 0
  · simp only [he, hv.2 he, mul_zero, sum_const_zero, mean_const, true_and]
    by_cases hs : sum = u
    · subst hs
      refine .rfl' ?_
      simp only [neg_add_cancel, cover_zero, mean_const, if_true, simRelease, mean_pure, sub_eq_add_neg, zero_add]
    · rw [if_neg hs, covered (by rw [zero_sub, neg_add_eq_sub]; exact sub_ne_zero.2 hs)]; exact .rfl' rfl
  · have hne : e ≠ 0 := fun h0 => he fun ρ => congrFun h0 ρ
    let φ (δ : F) := mean (unif (Fin 429 → F)) fun Δ' => g (z + (cover δ Δ' - C.cover sum))
    have e1 : (mean (unif (Rows → F)) fun Δ => φ (∑ ρ, Δ ρ * e ρ - u + sum)) = mean (unif F) φ := by
      rw [← mean_map (unif _) (fun Δ : Rows → F => ∑ ρ, Δ ρ * e ρ) fun v => φ (v - u + sum), macCheck Rows e hne]
      exact mean_unif_equiv ((Equiv.subRight u).trans (Equiv.addRight sum)) φ
    have e0 : mean (unif F) (fun δ => if δ = 0 then 1 else 0) = eps := by
      rw [mean_point, PMF.uniformOfFintype_apply, eps]
    have hU : mean (unif (Vec 5 Fp)) g ≤ 1 := mean_le_one _ hg
    rw [if_neg fun h => he (hv.1 h.1)]
    change Close eps (mean (unif (Rows → F)) fun Δ => φ (∑ ρ, Δ ρ * e ρ - u + sum)) (mean (unif _) g)
    rw [e1, ← e0]
    constructor
    · rw [← mean_const (unif F) (mean (unif (Vec 5 Fp)) g), ← mean_add]
      refine mean_mono _ fun δ => ?_
      by_cases h0 : δ = 0
      · rw [if_pos h0]; exact (mean_le_one _ fun _ => hg _).trans le_add_self
      · rw [if_neg h0, add_zero]; exact (covered h0 _ _ g).le
    · rw [← mean_const (unif F) (mean (unif (Vec 5 Fp)) g), ← mean_add]
      refine mean_mono _ fun δ => ?_
      by_cases h0 : δ = 0
      · rw [if_pos h0]; exact hU.trans le_add_self
      · rw [if_neg h0, add_zero]; exact (covered h0 _ _ g).ge

variable {n : ℕ} (i : Fin n)
abbrev Player (M : Type) (n : ℕ) (κ : Rows → Type) := Prog (Fin n × Call M κ) (fun x => x.2.Reply) Prop

theorem done_eq (A : Player M n κ) (s) :
    win (par both) A (update s i (.inl .done)) = win (par both) A (update s i (.inr .done)) := by
  have := close_of_step both i (.pure (.inl .done)) (.pure (.inr .done)) 0 (fun x k s ih => ?_) A s
  · simpa only [mean_pure] using this.eq
  · cases x <;> simpa only [mean_pure, both, real, ideal, mean_map] using ih none s

theorem checked_close (m : (ρ : Rows) → κ ρ → M) (C : Shares κ) (c : (ρ : Rows) → Claim (κ ρ)) (u : F) (A : Player M n κ) (s) :
    Close eps (mean (unif (Rows → F)) fun Δ => mean (unif (Fin 429 → F)) fun Δ' => win (par both) A
        (update s i (.inl (.checked (total m (Δ, ∑ ρ, Δ ρ * (c ρ).error (m ρ) - u, Δ') - C)))))
      (win (par both) A (update s i (.inr (.checked (∀ ρ, (c ρ).error (m ρ) = 0, C, u))))) := by
  have := close_of_step both i ((unif ((Rows → F) × (Fin 429 → F))).map fun K =>
      .inl (.checked (total m (K.1, ∑ ρ, K.1 ρ * (c ρ).error (m ρ) - u, K.2) - C)))
    (.pure (.inr (.checked (∀ ρ, (c ρ).error (m ρ) = 0, C, u)))) eps (fun x k s ih => ?_) A s
  · simpa only [mean_pure, mean_map, mean_unif_prod] using this
  · cases x with
    | check => simpa only [mean_pure, both, real, ideal, mean_map] using ih none s
    | release sum z =>
      simp only [mean_pure, both, real, ideal, mean_map, mean_unif_prod, shares_cover_sub, cover_total, done_eq]
      exact fourth (fun ρ => (c ρ).error (m ρ)) _ Iff.rfl u sum z C (fun y => win (par both) (k (some y)) (update s i (.inr .done))) fun _ => win_le_one _ _ _

theorem fresh_close (A : Player M n κ) (s) :
    Close eps (win (par both) A (update s i (.inl .fresh))) (win (par both) A (update s i (.inr .fresh))) := by
  have := close_of_step both i (.pure (.inl .fresh)) (.pure (.inr .fresh)) eps (fun x k s ih => ?_) A s
  · simpa only [mean_pure] using this
  · cases x with
    | release => simpa only [mean_pure, both, real, ideal, mean_map] using ih none s
    | check m C c =>
      simp only [mean_pure, both, real, ideal, mean_map, mean_unif_prod, masked_sub, masked_total, simCheck]
      let W (Δ : Rows → F) (φ : F) := mean (unif (Fin 429 → F)) fun Δ' =>
        win (par both) (k (some (∑ ρ, Δ ρ * (c ρ).error (m ρ) - φ - C.masked c)))
          (update s i (.inl (.checked (total m (Δ, φ, Δ') - C))))
      have e (Δ : Rows → F) : mean (unif F) (W Δ) = mean (unif F) fun u => W Δ (∑ ρ, Δ ρ * (c ρ).error (m ρ) - u) :=
        (mean_unif_equiv (Equiv.subLeft _) (W Δ)).symm
      change Close eps (mean (unif (Rows → F)) fun Δ => mean (unif F) (W Δ)) _
      simp only [e]
      rw [mean_comm]
      refine .mean _ fun u => ?_
      simp only [W, sub_sub_cancel]
      exact checked_close i m C c u _ s

omit [CommRing M] [Algebra M F] [Fintype Rows] [∀ ρ, Fintype (κ ρ)] in
theorem Pr_attempts {α : Type} (h : (x : Call M κ) → Stage α → PMF (x.Reply × Stage α)) (A : Player M n κ) :
    (attempts n h).Pr A = (win (par h) A fun _ => .fresh).toReal := by
  rw [Env.Pr, Env.law]; exact congrArg (fun p : PMF Prop => (p True).toReal) (PMF.pure_bind _ _)

theorem release : Release := fun M _ _ Rows _ κ _ n A => by
  have c := close_all (both (M := M) (κ := κ)) (.inl .fresh) (.inr .fresh) eps A fun i s => fresh_close i A s
  have e1 := win_par_embed real both Sum.inl (fun _ _ => rfl) A fun _ => .fresh
  have e2 := win_par_embed ideal both Sum.inr (fun _ _ => rfl) A fun _ => .fresh
  rw [Pr_attempts, Pr_attempts, ← e1, ← e2]
  refine (c.real (win_le_one _ _ _) (win_le_one _ _ _) (ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)))).trans_eq ?_
  rw [eps, fieldSize, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow,
    div_eq_mul_inv]
end Moulin.Cover
