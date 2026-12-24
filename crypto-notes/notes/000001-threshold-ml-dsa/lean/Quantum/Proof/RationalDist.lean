import Quantum.Proof.RationalCoin
import Common.Prog
import Common.Oracle
/-! # The law of a shadow, weighed by the mass of its vector

Weighed by the mass of the vector, the law of a shadow adds over the outcomes of an operation with no further factor.
So two trees of one shape can be compared on two vectors at once. -/
noncomputable section
namespace Quantum.Rat
open Classical Matrix Finset Common Approx
open scoped ENNReal
variable {Q α β γ σ : Type} {R : Q → Type} {S : Regs}

theorem mass_shift (l : Finset (Fin S.K)) (v : S.X → S.V) (ψ : S.Basis → ℂ) : mass (shift l v ψ) = mass ψ := by
  let e : S.Basis ≃ S.Basis :=
    { toFun := fun z => (z.1, fun i => if i ∈ l then z.2.1 i - v (z.1 i) else z.2.1 i, z.2.2)
      invFun := fun z => (z.1, fun i => if i ∈ l then z.2.1 i + v (z.1 i) else z.2.1 i, z.2.2)
      left_inv := fun z => by
        refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
        by_cases h : i ∈ l <;> simp [h]
      right_inv := fun z => by
        refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
        by_cases h : i ∈ l <;> simp [h] }
  exact e.sum_comp fun z => ‖ψ z‖ ^ 2
theorem mass_born {m : ℕ} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ} (h : ∑ o, (op o)ᴴ * op o = 1) (ψ : S.Basis → ℂ)
    (o : Fin (m + 1)) : ENNReal.ofReal (mass ψ) * born op ψ o = .ofReal (mass (op o *ᵥ ψ)) := by
  have sum := sum_mass h ψ
  rcases (mass_nonneg ψ).eq_or_lt with z | pos
  · have : mass (op o *ᵥ ψ) ≤ mass ψ := sum ▸ single_le_sum (f := fun o => mass (op o *ᵥ ψ)) (fun o _ => mass_nonneg _) (mem_univ o)
    rw [← z] at this
    rw [← z, ENNReal.ofReal_zero, zero_mul, ENNReal.ofReal_of_nonpos this]
  · have one : ∑ o, ENNReal.ofReal (mass (op o *ᵥ ψ) / mass ψ) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => div_nonneg (mass_nonneg _) pos.le, ← sum_div, sum, div_self pos.ne',
        ENNReal.ofReal_one]
    unfold born
    dsimp only
    rw [dif_pos one, PMF.ofFintype_apply, ← ENNReal.ofReal_mul pos.le, mul_div_cancel₀ _ pos.ne']
variable (host : (x : Q) → σ → PMF (R x × σ))
theorem lawWith_bind (p : Prog Q R β) (f : β → Prog Q R α) (s : σ) :
    lawWith host (p.bind f) s = (lawWith host p s).bind fun r => lawWith host (f r.1) r.2 := by
  induction p generalizing s with
  | ret b => exact (PMF.pure_bind (b, s) fun r : β × σ => lawWith host (f r.1) r.2).symm
  | draw q k ih => simp only [Prog.bind, lawWith, ih, PMF.bind_bind]
  | ask x k ih => simp only [Prog.bind, lawWith, ih, PMF.bind_bind]
/-- The law of the shadow, times the mass of the vector. -/
def weighed (t : Tree S Q R α) (ψ : S.Basis → ℂ) (s : σ) (a : α × σ) : ℝ≥0∞ := .ofReal (mass ψ) * lawWith host (t.shadow ψ) s a
theorem tsum_weighed (t : Tree S Q R α) (ψ : S.Basis → ℂ) (s : σ) : ∑' a, weighed host t ψ s a = .ofReal (mass ψ) := by
  unfold weighed; rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
theorem weighed_draw (p : PMF β) (k : β → Tree S Q R α) (ψ : S.Basis → ℂ) (s : σ) :
    weighed host (.draw p k) ψ s = fun a => ∑' b, p b * weighed host (k b) ψ s a := by
  funext a
  simp only [weighed, Tree.shadow, lawWith, PMF.bind_apply, ← ENNReal.tsum_mul_left, mul_left_comm]
theorem weighed_ask (x : Q) (k : R x → Tree S Q R α) (ψ : S.Basis → ℂ) (s : σ) :
    weighed host (.ask x k) ψ s = fun a => ∑' r, host x s r * weighed host (k r.1) ψ r.2 a := by
  funext a
  simp only [weighed, Tree.shadow, lawWith, PMF.bind_apply, ← ENNReal.tsum_mul_left, mul_left_comm]
theorem weighed_layer (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V) (k : Tree S Q R α) (ψ : S.Basis → ℂ) (s : σ) :
    weighed host (.layer l f k) ψ s = fun a => ∑' r, lawWith host (every f) s r * weighed host k (shift l r.1 ψ) r.2 a := by
  funext a
  have := lawWith_bind host (every f) (fun v => k.shadow (shift l v ψ)) s
  simp only [weighed, mass_shift]
  rw [show (Tree.layer l f k).shadow ψ = (every f).bind fun v => k.shadow (shift l v ψ) from rfl, this]
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left, mul_left_comm]
theorem weighed_act {m : ℕ} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ} (h : ∑ o, (op o)ᴴ * op o = 1)
    (k : Fin (m + 1) → Tree S Q R α) (ψ : S.Basis → ℂ) (s : σ) :
    weighed host (.act m op k) ψ s = fun a => ∑ o, weighed host (k o) (op o *ᵥ ψ) s a := by
  funext a
  simp only [weighed, Tree.shadow, lawWith, PMF.bind_apply, tsum_fintype, mul_sum, ← mul_assoc, mass_born h]

/-- The distance of two weighed laws. -/
def dist (u v : γ → ℝ≥0∞) : ℝ≥0∞ := ∑' c, Approx.gap (u c) (v c)
theorem dist_mix (p p' : PMF β) (u v : β → γ → ℝ≥0∞) {δ M : ℝ≥0∞} (h : ∀ b ∈ p.support, dist (u b) (v b) ≤ δ)
    (hM : ∀ b, ∑' c, v b c ≤ M) :
    dist (fun c => ∑' b, p b * u b c) (fun c => ∑' b, p' b * v b c) ≤ δ + far p p' * M := by
  calc _ ≤ ∑' c, ∑' b, (p b * Approx.gap (u b c) (v b c) + Approx.gap (p b) (p' b) * v b c) :=
        ENNReal.tsum_le_tsum fun c => (gap_tsum_le _ _).trans (ENNReal.tsum_le_tsum fun b => gap_mul_le ..)
    _ = ∑' b, (p b * dist (u b) (v b) + Approx.gap (p b) (p' b) * ∑' c, v b c) := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun b => ?_
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, dist]
    _ ≤ ∑' b, (p b * δ + Approx.gap (p b) (p' b) * M) := ENNReal.tsum_le_tsum fun b => by
        refine add_le_add ?_ (by gcongr; exact hM b)
        by_cases hb : b ∈ p.support
        · gcongr; exact h b hb
        · rw [PMF.mem_support_iff, not_not] at hb; simp [hb]
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, far]
theorem gap_add_le (a b c : ℝ≥0∞) : Approx.gap a (b + c) ≤ Approx.gap a b + c := by
  unfold Approx.gap
  calc a - (b + c) + (b + c - a) ≤ (a - b) + ((b - a) + c) :=
        add_le_add (tsub_le_tsub_left le_self_add _) add_tsub_le_tsub_add
    _ = _ := (add_assoc ..).symm
theorem dist_sum {ι : Type} [Fintype ι] (u v : ι → γ → ℝ≥0∞) (w : γ → ℝ≥0∞) :
    dist (fun c => ∑ o, u o c) (fun c => ∑ o, v o c + w c) ≤ ∑ o, dist (u o) (v o) + ∑' c, w c := by
  unfold dist
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun c => (gap_add_le ..).trans (add_le_add ?_ le_rfl)
  simpa only [tsum_fintype] using gap_tsum_le (fun o => u o c) fun o => v o c
theorem gap_ofReal (a b : ℝ) : Approx.gap (.ofReal a) (.ofReal b) ≤ .ofReal |a - b| := by
  unfold Approx.gap
  rcases le_total a b with h | h
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), tsub_le_iff_right]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), add_zero, abs_of_nonneg (sub_nonneg.2 h), tsub_le_iff_right]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
theorem dist_ret (a : α) (ψ ψ' : S.Basis → ℂ) (s : σ) :
    dist (weighed host (.ret a) ψ s) (weighed host (.ret a) ψ' s) ≤ .ofReal |mass ψ - mass ψ'| := by
  unfold dist
  rw [tsum_eq_single (a, s) fun c hc => by simp [weighed, Tree.shadow, lawWith, hc, gap_self]]
  simpa [weighed, Tree.shadow, lawWith] using gap_ofReal _ _
end Quantum.Rat
