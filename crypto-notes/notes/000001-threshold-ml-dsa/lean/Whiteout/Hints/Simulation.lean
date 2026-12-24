import Whiteout.Hints.Calls
import Whiteout.Hints.Invariant
/-! # The real machine against the simulated one -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

lemma run_within_left {S : Type} [MeasurableSpace S] (T T' : ℕ → Kernel S S) (e : ℝ≥0∞)
    (μ : Measure S) (h : ∀ n, ∀ᵐ p ∂(run T μ n), Within e (T n p) (T' n p)) (n : ℕ) :
    Within (e ^ n) (run T μ n) (run T' μ n) :=
  (run_within_same T' T e μ (fun n => (h n).mono fun _ hp => hp.symm) n).symm

variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [DecidableEq ι] [DecidableEq κ] [DecidableEq κ']
variable {X A Rec : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace A] [MeasurableSpace Rec]
  [MeasurableSingletonClass Rec]
variable {G : Type} [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
variable {J : Type} [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
variable {α : ℝ} {Abar : (κ → ℤ) →+ G}

noncomputable def viewReal (L : Layout ι κ X (κ → ℤ) Rec G J)
    (c : ℕ → Call ι κ' X A (κ → ℤ) Rec G J) (I : RingItems L α Abar) (d : ∀ n, HintData (c n) α)
    (s : E ι) (ν : Measure X) (n : ℕ) : Measure X :=
  (run (fun n => (c n).realZ L ((d n).real s) (I.real s))
    (ν.map fun x => (x, (fun _ : J => L.dflt.2, ()))) n).fst

noncomputable def viewSim (L : Layout ι κ X (κ → ℤ) Rec G J)
    (c : ℕ → Call ι κ' X A (κ → ℤ) Rec G J) (ν : Measure X) (γ : Measure (E ι)) (n : ℕ) :
    Measure X := (run (fun n => (c n).sim L) (initSim L ν γ) n).fst

/-- The views of a caller of the real and of the simulated hint machine lie within a small factor of each other. -/
theorem real_within_sim (L : Layout ι κ X (κ → ℤ) Rec G J) (c : ℕ → Call ι κ' X A (κ → ℤ) Rec G J)
    (I : RingItems L α Abar) (d : ∀ n, HintData (c n) α) (hα : 1 ≤ α)
    (hm : Fintype.card κ' ≤ Fintype.card κ) {T : Type} {s' : T → κ → ℝ} {ε : ℝ}
    (hL : SmoothAt Abar s' ε) {W : Matrix ι ι ℝ} (hW : W.PosDef) {B0 k β : ℝ} (hk : 0 < k) (hβ : 0 < β)
    (s : E ι) (ν : Measure X) [IsProbabilityMeasure ν]
    (h0 : ∀ᵐ x ∂ν, (∀ j, ¬ L.live j x) ∧ L.ledger W B0 k β x = 0)
    (req : ∀ n, ∀ᵐ x ∂(viewReal L c I d s ν n), (c n).PlainReq I s' W B0 k β x) (n : ℕ) :
    Within (ENNReal.ofReal (Real.exp
        (n * (2 * r0 α (Fintype.card κ) + lam1 α ε (Fintype.card κ)))))
      (viewReal L c I d s ν n)
      (viewSim L c ν (N (mv ((B0 + k * β) • W) s) ((B0 + k * β) • W)) n) := by
  obtain ⟨hlo, hratio⟩ := smooth_ratio (G := G) hα hL.nonneg hL.lt_one (Fintype.card κ)
  have hlo' : loG α ε κ G ≠ 0 := hlo.ne'
  have hφ : Measurable (mapSlots Prod.snd :
      X × ((J → E κ × (κ → ℤ)) × Unit) → X × ((J → (κ → ℤ)) × Unit)) :=
    measurable_mapSlots measurable_snd
  have hinit : (initReal L ν).map (mapSlots Prod.snd) =
      ν.map fun x => (x, (fun _ : J => L.dflt.2, ())) := by
    rw [initReal, Measure.map_map hφ (by fun_prop)]; rfl
  have req' : ∀ n, ∀ᵐ x ∂(viewReal L c I d s ν n), (c n).Req L k (loG α ε κ G) (hiG α ε κ G) x :=
    fun n => (req n).mono fun _ hx => (c n).req_of_plain I (d n) hα hL hW hk hβ hx
  have one : ∀ n, Within ((er0 α κ ^ 2) ^ n) (viewReal L c I d s ν n)
      (run (fun n => (c n).real L s) (initReal L ν) n).fst := fun n => by
    have h1 := run_within_left (fun n => (c n).realZ L ((d n).real s) (I.real s))
      (fun n => (c n).realZ L ((c n).hint.real s) (L.itemZ s)) (er0 α κ ^ 2)
      (ν.map fun x => (x, (fun _ : J => L.dflt.2, ()))) (fun n => by
        filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (req' n)] with p hp
        exact (c n).realZ_within L (one_le_er0 hα) ENNReal.ofReal_ne_top _ _ s p
          ((c n).close_of_req I (d n) hα hm s hk.le hlo' hp)) n
    have h2 := run_lump (fun n => (c n).real L s)
      (fun n => (c n).realZ L ((c n).hint.real s) (L.itemZ s)) hφ
      (fun n p => (c n).real_lump L s p) (initReal L ν) n
    rw [hinit] at h2
    rw [← h2] at h1
    have h3 := h1.map measurable_fst
    rw [Measure.map_map measurable_fst hφ] at h3
    exact h3
  have two := machine_within L c s hk.le hlo' (loG_le_hiG hα hL.nonneg hL.lt_one) ENNReal.ofReal_ne_top
    (P₀ := (B0 + k * β) • W) ν (h0.mono fun _ hx => ⟨hx.1, (sub_eq_zero.1 hx.2).symm⟩)
    (fun n => ae_of_le_smul (one n).2 (req' n)) n
  have h := (one n).trans two.symm
  have e : (er0 α κ ^ 2) ^ n * (hiG α ε κ G / loG α ε κ G) ^ n = ENNReal.ofReal (Real.exp
      (n * (2 * r0 α (Fintype.card κ) + lam1 α ε (Fintype.card κ)))) := by
    rw [hiG, loG, hratio, ← mul_pow, er0_pow, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← ENNReal.ofReal_pow (Real.exp_pos _).le, Real.exp_nat_mul]
    norm_num
  rw [e] at h
  exact h

theorem real_within_sim_one_hint (L : Layout ι κ X (κ → ℤ) Rec G J)
    (c : ℕ → Call ι κ' X A (κ → ℤ) Rec G J)
    (I : RingItems L α Abar) (d : ∀ n, HintData (c n) α) (hα : 1 ≤ α)
    (hm : Fintype.card κ' ≤ Fintype.card κ) {T : Type} {s' : T → κ → ℝ} {ε : ℝ}
    (hL : SmoothAt Abar s' ε) {W : Matrix ι ι ℝ} (hW : W.PosDef) {B0 k β : ℝ} (hB0 : 0 ≤ B0)
    (hk : 0 < k) (hβ : 0 < β) (s : E ι) (ν : Measure X) [IsProbabilityMeasure ν]
    (h0 : ∀ᵐ x ∂ν, (∀ j, ¬ L.live j x) ∧ L.ledger W B0 k β x = 0)
    (req : ∀ n, ∀ᵐ x ∂(viewReal L c I d s ν n), (c n).PlainReq I s' W B0 k β x) (n : ℕ) :
    Within (ENNReal.ofReal (Real.exp
        (n * (2 * r0 α (Fintype.card κ) + lam1 α ε (Fintype.card κ)))))
      (viewReal L c I d s ν n)
      (viewSim L c ν ((N s ((B0 + k * β) • W)⁻¹).map (mv ((B0 + k * β) • W))) n) := by
  rw [one_hint (hW.smul (by positivity))]
  exact real_within_sim L c I d hα hm hL hW hk hβ s ν h0 req n

end AdaptiveHints.Proof
