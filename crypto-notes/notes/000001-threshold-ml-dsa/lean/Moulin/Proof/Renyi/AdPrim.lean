import Moulin.Proof.Renyi.AdPrimA
import Moulin.Proof.Renyi.LpShift

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}

namespace PrimP

open Moulin.Proof.Renyi.Ad.TameP Moulin.Proof.Renyi.Ad.MgP Moulin.Proof.Renyi.Ad.Upd

lemma lr_inv_pow (v z : ι → ℝ) (θ : ℕ) :
    (lr v z)⁻¹ ^ θ = wl ((θ : ℝ) • v) z * Real.exp (θ * (θ + 1) * sq v / 2) := by
  unfold lr wl
  rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  have h1 : z ⬝ᵥ ((θ : ℝ) • v) = θ * (v ⬝ᵥ z) := by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have h2 : sq ((θ : ℝ) • v) = (θ : ℝ) ^ 2 * sq v := by
    simp only [sq, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]
  have h3 : v ⬝ᵥ v = sq v := by simp [sq, dotProduct, pow_two]
  rw [h1, h2, h3]; ring

lemma ell_pos (ρ : ℝ) (A : Acts Y V) (s : St ι J V) : 0 < ell ρ A s := Real.exp_pos _

lemma sq_nonneg' (u : ι → ℝ) : 0 ≤ sq u := sum_nonneg fun _ _ => sq_nonneg _

lemma supG_ellinv (ρ Smax gb β : ℝ) (A : Acts Y V) (hB : Base ρ Smax gb A)
    (hβ : ∀ j b, sq (A.vt ρ j b) ≤ β) (θ : ℕ) :
    SupG A (Real.exp (θ * (θ + 1) * β / 2)) fun s => (ell ρ A s)⁻¹ ^ θ := by
  have hacc : ∀ (s : St ι J V) j b, s.1 j = none → ∀ z,
      (ell ρ A (accU Y s j b z))⁻¹ ^ θ = (ell ρ A s)⁻¹ ^ θ *
        (wl ((θ : ℝ) • A.vt ρ j b) z * Real.exp (θ * (θ + 1) * sq (A.vt ρ j b) / 2)) := by
    intro s j b hs z
    rw [ell_acc ρ A s j hs b z, mul_inv, mul_pow, lr_inv_pow]
  refine ⟨fun d => ((tame_ell ρ A d).meas.inv).pow_const θ, fun s j b hs => ?_, fun s j b hs => ?_⟩
  · simp_rw [hacc s j b hs]
    exact (((tame_wl _).mul_const _).const_mul _).integrable
  · unfold Estep
    beta_reduce
    rw [ell_rej ρ A s j hs b]
    simp_rw [hacc s j b hs]
    rw [integral_const_mul, integral_mul_const, integral_wl, one_mul]
    have hg0 := (hB.g_pos j b).le
    have hg1 : A.g j b ≤ 1 := (hB.g_le j b).trans hB.gb_lt.le
    have hθ : (0 : ℝ) ≤ θ * (θ + 1) := by positivity
    have hE : Real.exp (θ * (θ + 1) * sq (A.vt ρ j b) / 2) ≤ Real.exp (θ * (θ + 1) * β / 2) := by
      refine Real.exp_le_exp.2 ?_
      have := hβ j b
      have := mul_le_mul_of_nonneg_left this hθ
      linarith
    have hβ0 : 0 ≤ β := (sq_nonneg' _).trans (hβ j b)
    have h1 : 1 ≤ Real.exp (θ * (θ + 1) * β / 2) := Real.one_le_exp (by positivity)
    have hx : 0 ≤ (ell ρ A s)⁻¹ ^ θ := pow_nonneg (inv_nonneg.2 (ell_pos ρ A s).le) θ
    set X := (ell ρ A s)⁻¹ ^ θ
    set E := Real.exp (θ * (θ + 1) * β / 2)
    calc A.g j b * (X * Real.exp (θ * (θ + 1) * sq (A.vt ρ j b) / 2)) + (1 - A.g j b) * X
        ≤ A.g j b * (X * E) + (1 - A.g j b) * (X * E) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hx) hg0)
            (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hx h1) (by linarith))
      _ = E * X := by ring

lemma NP_acc_int (ρ Smax gb : ℝ) (A : Acts Y V) (q : ℕ) {G : (ι → ℝ) → ℝ} (hG : Tame G)
    (s : St ι J V) (j : J) (hs : s.1 j = none) (b : V) :
    ∫ z, lr (A.vt ρ j b) z * NP ρ Smax gb A q G (accU Y s j b z) ∂(γ ι) = NP ρ Smax gb A q G s := by
  have hH : Tame fun w => TP ρ Smax gb A s.1 G w ^ (2 * q) := (tame_TP ρ Smax gb A s.1 hG).pow _
  have hvU : ∀ i ∈ Unt Y (Function.update s.1 j (some (b, true))), A.vt ρ j b i = 0 := fun i hi =>
    vt_supp A ρ j b fun hij => Finset.disjoint_left.1 (disj_unt_acc s.1 j b) hij hi
  have hvI : ∀ i, i ∉ Y.I j → A.vt ρ j b i = 0 := fun i hi => vt_supp A ρ j b hi
  have e1 : ∀ z, NP ρ Smax gb A q G (accU Y s j b z) =
      mg (Unt Y (Function.update s.1 j (some (b, true))))
        (fun w => TP ρ Smax gb A s.1 G w ^ (2 * q)) (merge (Y.I j) s.2 (z - A.vt ρ j b)) := by
    intro z
    show mg (Unt Y (Function.update s.1 j (some (b, true))))
      (fun w => TP ρ Smax gb A (Function.update s.1 j (some (b, true))) G w ^ (2 * q))
        (merge (Y.I j) s.2 z) = _
    unfold mg
    congr 1; funext z'
    beta_reduce
    rw [TP_acc ρ Smax gb A s.1 j hs b, ← merge_sub_of_zero hvU, merge_sub_of_zero_off hvI]
  simp_rw [e1]
  have hm : Measurable fun z => mg (Unt Y (Function.update s.1 j (some (b, true))))
      (fun w => TP ρ Smax gb A s.1 G w ^ (2 * q)) (merge (Y.I j) s.2 (z - A.vt ρ j b)) :=
    ((hH.mgT _).merge_left (Y.I j) s.2).meas.comp (measurable_id.sub_const _)
  rw [LpShift.integral_lr_mul (A.vt ρ j b) hm]
  simp only [add_sub_cancel_right]
  show mg (Y.I j) (mg _ _) s.2 = _
  rw [mg_mg _ _ hH, ← unt_acc s.1 j hs b]
  rfl

lemma NP_rej_le (ρ Smax gb ω1 : ℝ) (A : Acts Y V) (hω1 : 0 ≤ ω1)
    (hW : ∀ j b, ∫ y, W1 ρ Smax gb A j b y ^ 2 ∂(γ ι) ≤ ω1 ^ 2) (q : ℕ) {G : (ι → ℝ) → ℝ}
    (hG : Tame G) (s : St ι J V) (j : J) (hs : s.1 j = none) (b : V) :
    NP ρ Smax gb A q G (rejU s j b) ≤ ω1 ^ (2 * q) * NP ρ Smax gb A q G s := by
  set H0 := TP ρ Smax gb A s.1 G
  have hH0 : Tame H0 := tame_TP ρ Smax gb A s.1 hG
  have hW1 := tame_W1 ρ Smax gb A j b
  set U'' := Unt Y (Function.update s.1 j (some (b, false)))
  have ptw : ∀ w, mg (Y.I j) (fun z => W1 ρ Smax gb A j b z * H0 z) w ^ (2 * q) ≤
      ω1 ^ (2 * q) * mg (Y.I j) (fun z => H0 z ^ (2 * q)) w := by
    intro w
    have e : mg (Y.I j) (fun z => W1 ρ Smax gb A j b z * H0 z) w =
        ∫ z, W1 ρ Smax gb A j b z * H0 (merge (Y.I j) w z) ∂(γ ι) := by
      unfold mg; congr 1; funext z
      beta_reduce
      rw [dep_W1 ρ Smax gb A j b (merge (Y.I j) w z) z fun a ha => by simp [merge, ha]]
    rw [e]
    refine (cs_pow hW1 (hH0.merge_left (Y.I j) w) q).trans ?_
    have h1 : (∫ y, W1 ρ Smax gb A j b y ^ 2 ∂(γ ι)) ^ q ≤ ω1 ^ (2 * q) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) (hW j b) q
    have h2 : 0 ≤ ∫ z, H0 (merge (Y.I j) w z) ^ (2 * q) ∂(γ ι) :=
      integral_nonneg fun z => (even_two_mul q).pow_nonneg _
    exact mul_le_mul_of_nonneg_right h1 h2
  show mg U'' (fun w => TP ρ Smax gb A (Function.update s.1 j (some (b, false))) G w ^ (2 * q))
      s.2 ≤ _
  rw [TP_rej ρ Smax gb A s.1 j hs b hG]
  have hl : Tame fun w => mg (Y.I j) (fun z => W1 ρ Smax gb A j b z * H0 z) w ^ (2 * q) :=
    ((hW1.mul hH0).mgT _).pow _
  have hr : Tame fun w => ω1 ^ (2 * q) * mg (Y.I j) (fun z => H0 z ^ (2 * q)) w :=
    ((hH0.pow _).mgT _).const_mul _
  refine (mg_mono hl hr ptw s.2).trans (le_of_eq ?_)
  rw [mg_const_mul, mg_mg _ _ (hH0.pow _)]
  congr 2
  rw [unt_rej s.1 j hs b, union_comm]

lemma supG_ellNP (ρ Smax gb ω1 : ℝ) (A : Acts Y V) (hB : Base ρ Smax gb A) (hω1 : 1 ≤ ω1)
    (hW : ∀ j b, ∫ y, W1 ρ Smax gb A j b y ^ 2 ∂(γ ι) ≤ ω1 ^ 2) (q : ℕ) {G : (ι → ℝ) → ℝ}
    (hG : Tame G) :
    SupG A (ω1 ^ (2 * q)) fun s => ell ρ A s * NP ρ Smax gb A q G s := by
  refine ⟨fun d => (tame_ell ρ A d).meas.mul (tame_NP ρ Smax gb A q d hG).meas,
    fun s j b hs => ?_, fun s j b hs => ?_⟩
  · have e : (fun z => ell ρ A (accU Y s j b z) * NP ρ Smax gb A q G (accU Y s j b z)) =
        fun z => ell ρ A s * (lr (A.vt ρ j b) z *
          NP ρ Smax gb A q G (Function.update s.1 j (some (b, true)), merge (Y.I j) s.2 z)) := by
      funext z; rw [ell_acc ρ A s j hs b z]; unfold accU; ring
    rw [e]
    exact (((tame_lr _).mul ((tame_NP ρ Smax gb A q _ hG).merge_left (Y.I j) s.2)).const_mul _).integrable
  · unfold Estep
    have e : ∫ z, ell ρ A (accU Y s j b z) * NP ρ Smax gb A q G (accU Y s j b z) ∂(γ ι) =
        ell ρ A s * NP ρ Smax gb A q G s := by
      simp_rw [ell_acc ρ A s j hs b, mul_assoc]
      rw [integral_const_mul, NP_acc_int ρ Smax gb A q hG s j hs b]
    beta_reduce
    rw [e, ell_rej ρ A s j hs b]
    have hr := NP_rej_le ρ Smax gb ω1 A (by linarith) hW q hG s j hs b
    have hg0 := (hB.g_pos j b).le
    have hg1 : A.g j b ≤ 1 := (hB.g_le j b).trans hB.gb_lt.le
    have hω : 1 ≤ ω1 ^ (2 * q) := one_le_pow₀ hω1
    have hX : 0 ≤ ell ρ A s * NP ρ Smax gb A q G s :=
      mul_nonneg (ell_pos ρ A s).le (mg_nonneg _ (fun z => (even_two_mul q).pow_nonneg _) _)
    have h2 : ell ρ A s * NP ρ Smax gb A q G (rejU s j b) ≤
        ω1 ^ (2 * q) * (ell ρ A s * NP ρ Smax gb A q G s) := by
      calc ell ρ A s * NP ρ Smax gb A q G (rejU s j b)
          ≤ ell ρ A s * (ω1 ^ (2 * q) * NP ρ Smax gb A q G s) :=
            mul_le_mul_of_nonneg_left hr (ell_pos ρ A s).le
        _ = ω1 ^ (2 * q) * (ell ρ A s * NP ρ Smax gb A q G s) := by ring
    calc A.g j b * (ell ρ A s * NP ρ Smax gb A q G s) +
          (1 - A.g j b) * (ell ρ A s * NP ρ Smax gb A q G (rejU s j b))
        ≤ A.g j b * (ω1 ^ (2 * q) * (ell ρ A s * NP ρ Smax gb A q G s)) +
          (1 - A.g j b) * (ω1 ^ (2 * q) * (ell ρ A s * NP ρ Smax gb A q G s)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hX hω) hg0)
            (mul_le_mul_of_nonneg_left h2 (by linarith))
      _ = ω1 ^ (2 * q) * (ell ρ A s * NP ρ Smax gb A q G s) := by ring

lemma sup_NQ (A : Acts Y V) (hg : ∀ j b, 0 ≤ A.g j b ∧ A.g j b ≤ 1) (q : ℕ) {G : (ι → ℝ) → ℝ}
    (hG : Tame G) : Sup A (NQ Y q G) := by
  have hT : ∀ d : Dst J V, Tame fun w => TQ Y d G w ^ (2 * q) := fun d => (tame_TQ d hG).pow _
  refine ⟨fun d => (tame_NQ q d hG).meas, fun s j b hs => ?_, fun s j b hs => ?_⟩
  · exact (tame_NQ q _ hG).merge_left (Y.I j) s.2
      |>.integrable
  · unfold Estep
    have e : ∫ z, NQ Y q G (accU Y s j b z) ∂(γ ι) = NQ Y q G s := by
      show ∫ z, mg (Unt Y (Function.update s.1 j (some (b, true))))
          (fun w => TQ Y (Function.update s.1 j (some (b, true))) G w ^ (2 * q))
          (merge (Y.I j) s.2 z) ∂(γ ι) = _
      rw [TQ_acc s.1 j hs b]
      show mg (Y.I j) (mg _ _) s.2 = _
      rw [mg_mg _ _ (hT s.1), ← unt_acc s.1 j hs b]; rfl
    have hr : NQ Y q G (rejU s j b) ≤ NQ Y q G s := by
      show mg (Unt Y (Function.update s.1 j (some (b, false))))
        (fun w => TQ Y (Function.update s.1 j (some (b, false))) G w ^ (2 * q)) s.2 ≤ _
      rw [TQ_rej s.1 j hs b hG]
      have ptw : ∀ w, mg (Y.I j) (TQ Y s.1 G) w ^ (2 * q) ≤
          mg (Y.I j) (fun z => TQ Y s.1 G z ^ (2 * q)) w := fun w =>
        jensen_even ((tame_TQ s.1 hG).merge_left (Y.I j) w) (even_two_mul q)
      refine (mg_mono (((tame_TQ s.1 hG).mgT _).pow _) ((hT s.1).mgT _) ptw s.2).trans (le_of_eq ?_)
      rw [mg_mg _ _ (hT s.1)]
      congr 1
      rw [unt_rej s.1 j hs b, union_comm]
    rw [e, one_mul]
    have := hg j b
    nlinarith

lemma abs_le_t (x t : ℝ) (ht : 0 < t) (n : ℕ) : |x| ≤ t + |x| ^ (n + 1) / t ^ n := by
  by_cases hx : |x| ≤ t
  · have : 0 ≤ |x| ^ (n + 1) / t ^ n := by positivity
    linarith
  · push Not at hx
    have h1 : 1 ≤ (|x| / t) ^ n := one_le_pow₀ ((one_le_div ht).2 hx.le)
    have e : |x| ^ (n + 1) / t ^ n = |x| * (|x| / t) ^ n := by
      rw [div_pow, pow_succ]; ring
    have : |x| ≤ |x| * (|x| / t) ^ n := le_mul_of_one_le_right (abs_nonneg x) h1
    linarith

lemma pair_le (ρ Smax gb : ℝ) (A : Acts Y V) (q : ℕ) (hq : 1 ≤ q) {G : (ι → ℝ) → ℝ} (hG : Tame G)
    (s : St ι J V) (j : J) (Φ : (ι → ℝ) → ℝ) (m1 m2 t : ℝ) (hs : s.1 j = none)
    (hT : Test Y j Φ m1 m2) (ht : 0 < t) :
    mg (Unt Y s.1) (fun z => Φ z * TP ρ Smax gb A s.1 G z) s.2 ≤
      t * m1 + m2 * √(NP ρ Smax gb A q G s) / t ^ (q - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set U := Unt Y s.1
  set H := TP ρ Smax gb A s.1 G
  have hH : Tame H := tame_TP ρ Smax gb A s.1 hG
  have hΦ := hT.tame
  have hdep : Dep U Φ := dep_mono (I_sub_unt hs) hT.dep
  have htn : 0 < t ^ n := pow_pos ht n
  have ptw : ∀ z, Φ z * H z ≤ t * Φ z + Φ z * |H z| ^ (n + 1) / t ^ n := by
    intro z
    have h1 : H z ≤ t + |H z| ^ (n + 1) / t ^ n := (le_abs_self _).trans (abs_le_t _ t ht n)
    have h2 := mul_le_mul_of_nonneg_left h1 (hT.nonneg z)
    calc Φ z * H z ≤ Φ z * (t + |H z| ^ (n + 1) / t ^ n) := h2
      _ = t * Φ z + Φ z * |H z| ^ (n + 1) / t ^ n := by ring
  have hR : Tame fun z => t * Φ z + Φ z * |H z| ^ (n + 1) / t ^ n :=
    (hΦ.const_mul t).add ((hΦ.mul (hH.absT.pow _)).div_const _)
  refine (mg_mono (hΦ.mul hH) hR ptw s.2).trans ?_
  rw [mg_add (hΦ.const_mul t) ((hΦ.mul (hH.absT.pow _)).div_const _), mg_const_mul]
  have e2 : (fun z => Φ z * |H z| ^ (n + 1) / t ^ n) = fun z => (t ^ n)⁻¹ * (Φ z * |H z| ^ (n + 1)) := by
    funext z; rw [div_eq_inv_mul]
  rw [e2, mg_const_mul, mg_of_dep hdep]
  have hm1 : t * ∫ y, Φ y ∂(γ ι) ≤ t * m1 := mul_le_mul_of_nonneg_left hT.mean ht.le
  set g := fun z => |H (merge U s.2 z)| ^ (n + 1)
  have hg : Tame g := (hH.merge_left U s.2).absT.pow _
  have e3 : mg U (fun z => Φ z * |H z| ^ (n + 1)) s.2 = ∫ z, Φ z * g z ∂(γ ι) := by
    unfold mg; congr 1; funext z
    beta_reduce
    rw [hdep (merge U s.2 z) z fun a ha => by simp [merge, ha]]
  have e4 : ∫ z, g z ^ 2 ∂(γ ι) = NP ρ Smax gb A (n + 1) G s := by
    show _ = ∫ z, H (merge U s.2 z) ^ (2 * (n + 1)) ∂(γ ι)
    congr 1; funext z
    simp only [g]
    rw [← pow_mul, mul_comm (n + 1) 2, pow_abs, abs_of_nonneg ((even_two_mul _).pow_nonneg _)]
  have hcs := cs hΦ hg
  rw [e4] at hcs
  have hΦ2 : ∫ z, Φ z ^ 2 ∂(γ ι) ≤ m2 ^ 2 := hT.l2
  have hNP : 0 ≤ NP ρ Smax gb A (n + 1) G s := mg_nonneg _ (fun z => (even_two_mul _).pow_nonneg _) _
  have hsq : (∫ z, Φ z * g z ∂(γ ι)) ^ 2 ≤ (m2 * √(NP ρ Smax gb A (n + 1) G s)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hNP]
    exact hcs.trans (mul_le_mul_of_nonneg_right hΦ2 hNP)
  have hle : ∫ z, Φ z * g z ∂(γ ι) ≤ m2 * √(NP ρ Smax gb A (n + 1) G s) := by
    have h5 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg hT.m2_nonneg (Real.sqrt_nonneg _))] at h5
    exact (le_abs_self _).trans h5
  rw [e3]
  have h6 : (t ^ n)⁻¹ * ∫ z, Φ z * g z ∂(γ ι) ≤ m2 * √(NP ρ Smax gb A (n + 1) G s) / t ^ n := by
    rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right hle htn.le
  linarith

end PrimP

open Moulin.Proof.Renyi.Ad.PrimP Moulin.Proof.Renyi.Ad.TameP Moulin.Proof.Renyi.Ad.MgP Moulin.Proof.Renyi.Ad.Upd in
theorem specPrim (ι J V : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] :
    SpecPrim ι J V := by
  intro Y ρ Smax gb β ω1 A hB hβ hω1 hW
  refine ⟨fun θ => supG_ellinv ρ Smax gb β A hB hβ θ, ell_init ρ A, fun G q hG hq => ?_⟩
  refine ⟨supG_ellNP ρ Smax gb ω1 A hB hω1 hW q hG,
    sup_NQ A (fun j b => ⟨(hB.g_pos j b).le, (hB.g_le j b).trans hB.gb_lt.le⟩) q hG, ?_, ?_,
    fun s => ⟨?_, ?_, ?_, ?_⟩, fun s j Φ m1 m2 t hs hT ht => pair_le ρ Smax gb A q hq hG s j Φ m1 m2 t hs hT ht⟩
  · show mg (Unt Y (init ι J V).1) (fun w => TP ρ Smax gb A (init ι J V).1 G w ^ (2 * q))
      (init ι J V).2 = _
    simp only [unt_init, TP_init, mg_univ]
  · show mg (Unt Y (init ι J V).1) (fun w => TQ Y (init ι J V).1 G w ^ (2 * q))
      (init ι J V).2 = _
    simp only [unt_init, TQ_init, mg_univ]
  · exact mg_nonneg _ (fun z => (even_two_mul q).pow_nonneg _) _
  · exact mg_nonneg _ (fun z => (even_two_mul q).pow_nonneg _) _
  · exact jensen_even ((tame_TP ρ Smax gb A s.1 hG).merge_left _ s.2) (even_two_mul q)
  · exact jensen_even ((tame_TQ s.1 hG).merge_left _ s.2) (even_two_mul q)

end Moulin.Proof.Renyi.Ad
