import RejectionSampling
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Leftover-hash lemma, finite abstract form. -/
set_option linter.unusedSectionVars false
open Finset
namespace ListRejectionSig.ListSignerMasking

variable {K X S Y : Type*} [Fintype K] [Fintype X] [Fintype S] [Fintype Y] [DecidableEq Y]

theorem jensen (w g : K → ℝ) (hw : IsLaw w) : ∑ k, w k * |g k| ≤ Real.sqrt (∑ k, w k * g k ^ 2) := by
  set m := ∑ k, w k * |g k| with hm
  apply Real.le_sqrt_of_sq_le
  have h0 : 0 ≤ ∑ k, w k * (|g k| - m) ^ 2 := sum_nonneg fun k _ => mul_nonneg (hw.nonneg k) (sq_nonneg _)
  have : ∀ k, w k * (|g k| - m) ^ 2 = w k * g k ^ 2 - 2 * m * (w k * |g k|) + m ^ 2 * w k := fun k => by
    rw [← sq_abs (g k)]; ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hw.sum, ← hm] at h0
  nlinarith

theorem jensen_sqrt (w g : K → ℝ) (hw : IsLaw w) (hg : ∀ k, 0 ≤ g k) :
    ∑ k, w k * Real.sqrt (g k) ≤ Real.sqrt (∑ k, w k * g k) := by
  have := jensen w (fun k => Real.sqrt (g k)) hw
  simpa only [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hg _)] using this

theorem IsLaw.prod {μ : K → ℝ} {ν : Y → ℝ} (h : IsLaw μ) (h' : IsLaw ν) :
    IsLaw (fun p : K × Y => μ p.1 * ν p.2) :=
  ⟨fun p => mul_nonneg (h.nonneg _) (h'.nonneg _), by
    rw [Fintype.sum_prod_type]; simp only [← mul_sum, h'.sum, mul_one, h.sum]⟩

def ind (a b : Y) : ℝ := if a = b then 1 else 0

/-- mass of {g = u}: X_u (unnormalised) -/
def hit (g : X → Y) (p : X → ℝ) (u : Y) : ℝ := ∑ x, p x * ind (g x) u

/-- second moment E_{k~mu, u~nu} (|Y| X_u - sum_x p x)^2 -/
def mom2 (μ : K → ℝ) (ν : Y → ℝ) (g : K → X → Y) (p : X → ℝ) : ℝ :=
  ∑ k, μ k * ∑ u, ν u * (Fintype.card Y * hit (g k) p u - ∑ x, p x) ^ 2

/-- two-sample kernel -/
def kern (μ : K → ℝ) (ν : Y → ℝ) (g : K → X → Y) (x x' : X) : ℝ :=
  ∑ k, μ k * ∑ u, ν u * ((Fintype.card Y * ind (g k x) u - 1) * (Fintype.card Y * ind (g k x') u - 1))

/-- expansion over two samples, exact -/
theorem mom2_eq (μ : K → ℝ) (ν : Y → ℝ) (g : K → X → Y) (p : X → ℝ) :
    mom2 μ ν g p = ∑ x, ∑ x', p x * p x' * kern μ ν g x x' := by
  have e : ∀ k u, (Fintype.card Y * hit (g k) p u - ∑ x, p x) ^ 2 = ∑ x, ∑ x', p x * p x' *
      ((Fintype.card Y * ind (g k x) u - 1) * (Fintype.card Y * ind (g k x') u - 1)) := fun k u => by
    have : Fintype.card Y * hit (g k) p u - ∑ x, p x
        = ∑ x, p x * (Fintype.card Y * ind (g k x) u - 1) := by
      rw [hit, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [this, sq, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by ring
  simp only [mom2, kern, e, mul_sum]
  calc _ = ∑ k, ∑ x, ∑ u, ∑ x', _ := sum_congr rfl fun k _ => sum_comm
    _ = ∑ x, ∑ k, ∑ u, ∑ x', _ := sum_comm
    _ = _ := sum_congr rfl fun x _ => ?_
  calc _ = ∑ k, ∑ x', ∑ u, _ := sum_congr rfl fun k _ => sum_comm
    _ = ∑ x', ∑ k, ∑ u, _ := sum_comm
    _ = _ := sum_congr rfl fun x' _ => sum_congr rfl fun k _ => sum_congr rfl fun u _ => by ring

theorem l1_le_mom2 {μ : K → ℝ} {ν : Y → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) (g : K → X → Y) (p : X → ℝ) :
    ∑ k, μ k * ∑ u, ν u * |Fintype.card Y * hit (g k) p u - ∑ x, p x| ≤ Real.sqrt (mom2 μ ν g p) := by
  have := jensen _ (fun q : K × Y => Fintype.card Y * hit (g q.1) p q.2 - ∑ x, p x) (hμ.prod hν)
  simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum] at this
  exact this

noncomputable def unif (Y : Type*) [Fintype Y] : Y → ℝ := fun _ => 1 / Fintype.card Y

theorem unif_isLaw [Nonempty Y] : IsLaw (unif Y) :=
  ⟨fun _ => by unfold unif; positivity, by simp [unif]⟩

/-- u uniform on all of Y: kernel = |Y| Pr[collision] - 1 -/
theorem kern_unif [Nonempty Y] {μ : K → ℝ} (hμ : IsLaw μ) (g : K → X → Y) (x x' : X) :
    kern μ (unif Y) g x x' = Fintype.card Y * ∑ k, μ k * ind (g k x) (g k x') - 1 := by
  have hN : (Fintype.card Y : ℝ) ≠ 0 := by positivity
  have : ∀ a b : Y, ∑ u, unif Y u * ((Fintype.card Y * ind a u - 1) * (Fintype.card Y * ind b u - 1))
      = Fintype.card Y * ind a b - 1 := fun a b => by
    have h1 : ∀ a : Y, ∑ u, ind a u = 1 := fun a => by simp [ind]
    have h2 : ∑ u, ind a u * ind b u = ind a b := by simp [ind]
    have : ∀ u, unif Y u * ((Fintype.card Y * ind a u - 1) * (Fintype.card Y * ind b u - 1))
      = Fintype.card Y * (ind a u * ind b u) - ind a u - ind b u + 1 / Fintype.card Y := fun u => by
      unfold unif; field_simp; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2]
    simp
  simp only [kern, this]
  simp only [mul_sub, sum_sub_distrib, mul_one, hμ.sum, mul_sum]
  congr 1; exact sum_congr rfl fun k _ => by ring

def Universal (μ : K → ℝ) (f : K → X → Y) : Prop :=
  ∀ x x', x ≠ x' → ∑ k, μ k * ind (f k x) (f k x') ≤ 1 / Fintype.card Y

/-- marginal of the side information -/
def marg (P : X × S → ℝ) (s : S) : ℝ := ∑ x, P (x, s)
theorem push_side (g : S → X → Y) (P : X × S → ℝ) (u : Y) (s : S) :
    push (fun z : X × S => (g z.2 z.1, z.2)) P (u, s) = hit (g s) (fun x => P (x, s)) u := by
  classical
  simp only [push, hit, ind, Fintype.sum_prod_type, Prod.mk.injEq]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single s] <;> simp +contextual

noncomputable def unifOn (T : Finset Y) (u : Y) : ℝ := if u ∈ T then 1 / T.card else 0

theorem unifOn_isLaw {T : Finset Y} (hT : T.Nonempty) : IsLaw (unifOn T) :=
  ⟨fun _ => by unfold unifOn; split_ifs <;> positivity, by
    have : (T.card : ℝ) ≠ 0 := by have := hT.card_pos; positivity
    simp [unifOn, this]⟩

/-- weight P (already restricted to the spectral-norm event on r, total mass its probability) conditioned on g ∈ T -/
noncomputable def condT (g : S → X → Y) (T : Finset Y) (P : X × S → ℝ) (z : X × S) : ℝ :=
  (if g z.2 z.1 ∈ T then P z else 0) / ∑ z : X × S, if g z.2 z.1 ∈ T then P z else 0

theorem cond_fixed (g : S → X → Y) {T : Finset Y} (hT : T.Nonempty) (P : X × S → ℝ) (hP : ∀ z, 0 ≤ P z)
    (hm : 0 < ∑ z, P z) :
    tv (push (fun z : X × S => (g z.2 z.1, z.2)) (condT g T P))
       (fun v => unifOn T v.1 * (marg P v.2 / ∑ z, P z))
      ≤ (∑ s, ∑ u, unifOn T u * |Fintype.card Y * hit (g s) (fun x => P (x, s)) u - ∑ x, P (x, s)|)
        / ∑ z, P z := by
  have : Nonempty Y := ⟨hT.choose⟩
  have hN : (0 : ℝ) < Fintype.card Y := by positivity
  have hc : (0 : ℝ) < T.card := by have := hT.card_pos; positivity
  have hν := unifOn_isLaw hT
  have hb : ∑ v : Y × S, unifOn T v.1 * marg P v.2 = ∑ z, P z := by
    simp only [Fintype.sum_prod_type_right, ← sum_mul, hν.sum, one_mul, marg]
  have hh : ∀ s u, 0 ≤ hit (g s) (fun x => P (x, s)) u := fun s u =>
    sum_nonneg fun x _ => mul_nonneg (hP _) (by unfold ind; split_ifs <;> norm_num)
  have key : ∀ s u, unifOn T u * (Fintype.card Y * hit (g s) (fun x => P (x, s)) u)
      = Fintype.card Y / T.card * hit (g s) (fun x => if g s x ∈ T then P (x, s) else 0) u := fun s u => by
    simp only [hit, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    unfold ind unifOn
    by_cases h : g s x = u
    · subst h; split_ifs <;> simp_all; field_simp
    · simp [h]
  have ha : ∑ v : Y × S, unifOn T v.1 * (Fintype.card Y * hit (g v.2) (fun x => P (x, v.2)) v.1)
      = Fintype.card Y / T.card * ∑ z : X × S, if g z.2 z.1 ∈ T then P z else 0 := by
    simp only [key, ← mul_sum, Fintype.sum_prod_type_right]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    simp only [hit]; rw [sum_comm]; simp [ind]
  have := tv_normalise
    (fun v : Y × S => unifOn T v.1 * (Fintype.card Y * hit (g v.2) (fun x => P (x, v.2)) v.1))
    (fun v => unifOn T v.1 * marg P v.2)
    (fun v => mul_nonneg (hν.nonneg _) (mul_nonneg hN.le (hh _ _))) (hb ▸ hm)
  rw [hb, ha] at this
  convert this using 2
  · funext ⟨u, s⟩
    rw [push_side, key, mul_div_mul_left _ _ (div_pos hN hc).ne']
    simp only [hit, condT, sum_div]
    exact sum_congr rfl fun x _ => by ring
  · funext v; ring
  · rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun s _ => sum_congr rfl fun u _ => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (hν.nonneg u), marg]

end ListRejectionSig.ListSignerMasking

#print axioms ListRejectionSig.ListSignerMasking.mom2_eq
#print axioms ListRejectionSig.ListSignerMasking.kern_unif
