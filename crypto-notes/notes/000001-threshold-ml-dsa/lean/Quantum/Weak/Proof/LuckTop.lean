import Quantum.Weak.Proof.LuckCore
/-! # The search under weak tests in a game -/
noncomputable section
namespace Quantum.Weak
open Classical Common Matrix Reset Puncture
open Textbook (M pr ind pr_nonneg wsum_sum limit)
open scoped ENNReal

theorem ratio_tanh (y : ℝ) : (1 + Real.tanh y) / (1 - Real.tanh y) = Real.exp (2 * y) := by
  have c := Real.cosh_pos y
  rw [Real.tanh_eq_sinh_div_cosh, one_add_div c.ne', one_sub_div c.ne', div_div_div_cancel_right₀ c.ne', Real.cosh_add_sinh,
    Real.cosh_sub_sinh, ← Real.exp_sub]
  ring_nf
theorem tanh_lt_one' (y : ℝ) : Real.tanh y < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos y)]
  have := Real.cosh_sub_sinh y; have := Real.exp_pos (-y); linarith
theorem tanh_nonneg' {y : ℝ} (hy : 0 ≤ y) : 0 ≤ Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.2 hy) (Real.cosh_pos y).le

variable {I Q α I' Q' α' β : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {E : Env Q' R'} {i : I'}
  {A : Attacker I Q R α} {o c : Q → Bool} {a : Q' → Bool} {k q d n : ℕ}
/-- The run with weak tests and the sampled run, as terms. -/
def tterm (L : Layer I R α I' R' α') (A : Attacker I Q R α) (i : I') (hit stop : L.σ → Q → Prop) (w : ℝ) (b : Bool) : Term R' L.V :=
  ⟨(tested L A hit stop w).shadow i, isFound b⟩
def sterm (L : Layer I R α I' R' α') (A : Attacker I Q R α) (i : I') (hit stop : L.σ → Q → Prop) (j : ℕ) : Term R' L.V :=
  ⟨(sampled L A hit stop j).shadow i, met hit⟩
section
variable (F : Sits L E A o c a k q d n) {h : Host L} (hp : Law.Pointwise o (Sum.elim a fun _ => true) k h)
include F hp
theorem at_tterm (hit stop) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (b g e) : (tterm (withHost L h) A i hit stop w b).at E g e =
    ∑' r, first L E i g e r * fm (tab E g) (sure E g) (weak h L.last hit stop w (A.tree r.1.1) r.1.2) (isFound b) A.start r.2 :=
  at_after F (fun y => caps_weak h L.last hit stop h0 h1 (F.counts.2 y.1) (served hp) _) _ g e
theorem at_sterm (hit stop j g e) : (sterm (withHost L h) A i hit stop j).at E g e =
    ∑' r, first L E i g e r * fm (tab E g) (sure E g) (sample h hit stop (A.tree r.1.1) r.1.2 j) (met hit) A.start r.2 :=
  at_after F (fun y => caps_sample h hit stop (F.counts.2 y.1) (served hp) _ _) _ g e
end
theorem val_tterm (hit stop w b) : (tterm L A i hit stop w b).val E L.ν =
    .ofReal (chance L E i (tested L A hit stop w) (· = .found b)) := val_pr _ _ _ _
theorem val_sterm (hit stop j) : (sterm L A i hit stop j).val E L.ν =
    .ofReal (chance L E i (sampled L A hit stop j) fun r => ∃ y ∈ r, ∃ x ∈ y.1, hit y.2 x) := val_pr _ _ _ _

theorem luck : Luck := by
  intro I Q α I' Q' α' R R' L E i A o c a k q d n F h₀ hit stop y hy hp ag W
  have ag' : ∀ s x, ¬ hit s x → h₀ x s = (withHost L L.host).host x s := ag
  refine ⟨?_, fun w w0 w1 => ?_⟩
  · set w := Real.tanh y
    have w0 : 0 ≤ w := tanh_nonneg' hy
    have w1 : w < 1 := tanh_lt_one' y
    have c1 : 0 ≤ (1 - w ^ 2) / 2 := by nlinarith
    have c2 : 0 ≤ 2 * (1 + w) / (1 - w) := div_nonneg (by linarith) (by linarith)
    have lifted := F.lift (Finset.range d) (tterm (withHost L L.host) A i hit stop w true) (sterm (withHost L h₀) A i hit stop)
      (fun _ => .ofReal (4 * ((1 + w) / (1 - w)))) 0 0 fun E' F' g e => by
        rw [add_zero, add_zero, at_tterm F' F'.pointwise hit stop w0 w1.le]
        simp only [at_sterm F' hp, ← Finset.mul_sum]
        rw [← wsum_sum, ← wsum_mul]
        refine wsum_le fun r _ => ?_
        have core := luck_core (tab E' g) (sure E' g) ag' (halt := fun s x => hit s x ∨ stop s x) (fun s x hx => Or.inl hx) w0 w1 (F'.counts.2 r.1.1) A.start A.start r.1.2 r.2
        have smp := wt_le_sample (tab E' g) (sure E' g) h₀ hit stop (F'.counts.2 r.1.1) A.start r.1.2 r.2
        rw [sub_self, mass_zero, ENNReal.ofReal_zero, zero_add] at core
        rw [fm_found _ _ _ _ (by nlinarith)]
        have e1 : ENNReal.ofReal (1 - w ^ 2) = 2 * .ofReal ((1 - w ^ 2) / 2) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
        have e2 : ENNReal.ofReal (4 * ((1 + w) / (1 - w))) = 2 * .ofReal (2 * (1 + w) / (1 - w)) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
        rw [e1, e2, mul_assoc, mul_assoc]
        exact mul_le_mul_right (core.trans (mul_le_mul_right smp _)) _
    rw [add_zero, add_zero, val_tterm] at lifted
    have hv : ∀ j, (sterm (withHost L h₀) A i hit stop j).val E L.ν = .ofReal (chance (withHost L h₀) E i
        (sampled (withHost L h₀) A hit stop j) fun r => ∃ y ∈ r, ∃ x ∈ y.1, hit y.2 x) := fun j => val_sterm (L := withHost L h₀) hit stop j
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun j _ => hv j] at lifted
    rw [← ENNReal.ofReal_sum_of_nonneg (f := fun j => chance (withHost L h₀) E i (sampled (withHost L h₀) A hit stop j)
        fun r => ∃ y ∈ r, ∃ x ∈ y.1, hit y.2 x) fun _ _ => pr_nonneg _ _, ← ENNReal.ofReal_mul (by positivity)] at lifted
    have hnn : 0 ≤ 4 * ((1 + w) / (1 - w)) * ∑ j ∈ Finset.range d, chance (withHost L h₀) E i (sampled (withHost L h₀) A hit stop j)
        (fun r => ∃ y ∈ r, ∃ x ∈ y.1, hit y.2 x) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by exact pr_nonneg _ _)
    refine ((ENNReal.ofReal_le_ofReal_iff hnn).1 lifted).trans (le_of_eq ?_)
    rw [← ratio_tanh y]; rfl
  · have W0 : 0 ≤ W := Finset.sum_nonneg fun j _ => by exact pr_nonneg _ _
    have C0 : 0 ≤ calls (withHost L h₀) E i A hit stop 1 := pr_nonneg _ _
    have V0 : 0 ≤ calls L E i A hit stop w := pr_nonneg _ _
    have lin : ∀ τ : ℝ, 0 < τ → calls L E i A hit stop w ≤
        (1 + τ) * calls (withHost L h₀) E i A hit stop 1 + (1 + 1 / τ) * (4 * d * W) := fun τ hτ => by
      have all : ∀ x : ℝ, 0 < x → calls L E i A hit stop w ≤
          (1 + τ) * calls (withHost L h₀) E i A hit stop 1 + (x + d) * (4 * (1 + 1 / τ) * W) := fun x hx => by
        set K : ℝ := (1 + 1 / τ) * (4 * (x + d))
        have K0 : 0 ≤ K := by positivity
        let tt : Option ℕ → Term R' L.V := fun
          | none => tterm (withHost L h₀) A i hit stop 1 false
          | some j => sterm (withHost L h₀) A i hit stop j
        let cc : Option ℕ → ℝ≥0∞ := fun | none => .ofReal (1 + τ) | some _ => .ofReal K
        have lifted := F.lift (Finset.insertNone (Finset.range d)) (tterm (withHost L L.host) A i hit stop w false) tt cc 0 0
          fun E' F' g e => by
            rw [add_zero, add_zero, Finset.sum_insertNone, at_tterm F' F'.pointwise hit stop w0 w1]
            simp only [tt, cc, at_tterm F' hp hit stop zero_le_one le_rfl, at_sterm F' hp, ← Finset.mul_sum]
            rw [← wsum_sum, ← wsum_mul, ← wsum_mul, ← wsum_add]
            refine wsum_le fun r _ => ?_
            have core := calls_core (tab E' g) (sure E' g) L.host L.last ag' (stop := stop) w0 w1 hτ (A.tree r.1.1)
              A.start A.start r.1.2 r.2 x hx (F'.counts.2 r.1.1)
            have smp := wt_le_sample (tab E' g) (sure E' g) h₀ hit stop (F'.counts.2 r.1.1) A.start r.1.2 r.2
            rw [sub_self, mass_zero, mul_zero, ENNReal.ofReal_zero, zero_add] at core
            refine core.trans (add_le_add le_rfl ?_)
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            exact mul_le_mul_right smp _
        rw [add_zero, add_zero, val_tterm, Finset.sum_insertNone] at lifted
        simp only [tt, cc] at lifted
        have hv0 : (tterm (withHost L h₀) A i hit stop 1 false).val E L.ν = .ofReal (calls (withHost L h₀) E i A hit stop 1) :=
          val_tterm (L := withHost L h₀) hit stop 1 false
        have hv : ∀ j, (sterm (withHost L h₀) A i hit stop j).val E L.ν = .ofReal (chance (withHost L h₀) E i
            (sampled (withHost L h₀) A hit stop j) fun r => ∃ y ∈ r, ∃ x ∈ y.1, hit y.2 x) :=
          fun j => val_sterm (L := withHost L h₀) hit stop j
        rw [hv0, Finset.sum_congr rfl fun j _ => by rw [hv j], ← Finset.mul_sum,
          ← ENNReal.ofReal_sum_of_nonneg (f := fun j => chance (withHost L h₀) E i (sampled (withHost L h₀) A hit stop j)
            fun r => ∃ y ∈ r, ∃ x ∈ y.1, hit y.2 x) fun _ _ => pr_nonneg _ _,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at lifted
        have l2 : ENNReal.ofReal (calls L E i A hit stop w) ≤ .ofReal ((1 + τ) * calls (withHost L h₀) E i A hit stop 1 + K * W) :=
          lifted.trans (le_of_eq (by rw [ENNReal.ofReal_add (by positivity) (mul_nonneg K0 W0)]; rfl))
        have := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity) (mul_nonneg K0 W0))).1 l2
        have e : (x + d) * (4 * (1 + 1 / τ) * W) = K * W := by simp only [K]; ring
        rw [e]; exact this
      have := limit (x := calls L E i A hit stop w) (y := (1 + τ) * calls (withHost L h₀) E i A hit stop 1)
        (z := 4 * (1 + 1 / τ) * W) (d := d) (by positivity) fun x hx => all x hx
      linarith [this]
    have s := sqrt_le_of_linear C0 (by positivity) lin
    rw [show √(4 * d * W) = 2 * √(d * W) by
      rw [show (4 : ℝ) * d * W = 2 ^ 2 * (d * W) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]] at s
    rw [← Real.sq_sqrt V0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) s 2
end Quantum.Weak
