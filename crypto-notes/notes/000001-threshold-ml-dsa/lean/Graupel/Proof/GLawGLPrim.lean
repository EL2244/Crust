import Graupel.Proof.GLawGLLin
import Graupel.Proof.Rejection.AdPrim
import Graupel.Proof.Rejection.LpShift
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (Acts St Dst init accU rejU Tame Unt RejC uD Estep ell Test QQ NQ TQ tame_ell tame_wl tame_lr tame_TQ tame_NQ)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {U : Type} {Y : Layout ι J}

namespace LPrimP

open Mldsa.LawG.Ad.TameP Mldsa.LawG.Ad.MgP Mldsa.LawG.Ad.Upd Mldsa.LawG.Ad.PrimP

lemma supG_ellinv (ρ β : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (hF : Fam ρ B W)
    (hβ : ∀ j b, normSq (B.vt ρ j b) ≤ β) (θ : ℕ) :
    Ad.SupG B (Real.exp (θ * (θ + 1) * β / 2)) fun s => (ell ρ B s)⁻¹ ^ θ := by
  have hacc : ∀ (s : St ι J U) j b, s.1 j = none → ∀ z,
      (ell ρ B (accU Y s j b z))⁻¹ ^ θ = (ell ρ B s)⁻¹ ^ θ *
        (wl ((θ : ℝ) • B.vt ρ j b) z * Real.exp (θ * (θ + 1) * normSq (B.vt ρ j b) / 2)) := by
    intro s j b hs z
    rw [ell_acc ρ B s j hs b z, mul_inv, mul_pow, lr_inv_pow]
  refine ⟨fun d => ((tame_ell ρ B d).meas.inv).pow_const θ, fun s j b hs => ?_, fun s j b hs => ?_⟩
  · simp_rw [hacc s j b hs]
    exact (((tame_wl _).mul_const _).const_mul _).integrable
  · unfold Estep
    beta_reduce
    rw [ell_rej ρ B s j hs b]
    simp_rw [hacc s j b hs]
    rw [integral_const_mul, integral_mul_const, integral_wl, one_mul]
    have hg0 := (hF.g_pos j b).le
    have hg1 : B.g j b ≤ 1 := (hF.g_lt j b).le
    have hθ : (0 : ℝ) ≤ θ * (θ + 1) := by positivity
    have hE : Real.exp (θ * (θ + 1) * normSq (B.vt ρ j b) / 2) ≤ Real.exp (θ * (θ + 1) * β / 2) := by
      refine Real.exp_le_exp.2 ?_
      have := hβ j b
      have := mul_le_mul_of_nonneg_left this hθ
      linarith
    have hβ0 : 0 ≤ β := (sq_nonneg' _).trans (hβ j b)
    have h1 : 1 ≤ Real.exp (θ * (θ + 1) * β / 2) := Real.one_le_exp (by positivity)
    have hx : 0 ≤ (ell ρ B s)⁻¹ ^ θ := pow_nonneg (inv_nonneg.2 (ell_pos ρ B s).le) θ
    set X := (ell ρ B s)⁻¹ ^ θ
    set E := Real.exp (θ * (θ + 1) * β / 2)
    calc B.g j b * (X * Real.exp (θ * (θ + 1) * normSq (B.vt ρ j b) / 2)) + (1 - B.g j b) * X
        ≤ B.g j b * (X * E) + (1 - B.g j b) * (X * E) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hx) hg0)
            (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hx h1) (by linarith))
      _ = E * X := by ring

lemma NP_acc_int (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (hF : Fam ρ B W) (q : ℕ) {G : (ι → ℝ) → ℝ} (hG : Tame G)
    (s : St ι J U) (j : J) (hs : s.1 j = none) (b : U) :
    ∫ z, lr (B.vt ρ j b) z * NP ρ B W q G (accU Y s j b z) ∂(gaussian ι) = NP ρ B W q G s := by
  have hH : Tame fun w => TP ρ B W s.1 G w ^ (2 * q) := (LinP.tame_TP hF s.1 hG).pow _
  have hvU : ∀ i ∈ Unt Y (Function.update s.1 j (some (b, true))), B.vt ρ j b i = 0 := fun i hi =>
    vt_supp B ρ j b fun hij => Finset.disjoint_left.1 (disj_unt_acc s.1 j b) hij hi
  have hvI : ∀ i, i ∉ Y.I j → B.vt ρ j b i = 0 := fun i hi => vt_supp B ρ j b hi
  have e1 : ∀ z, NP ρ B W q G (accU Y s j b z) =
      LawG.mg (Unt Y (Function.update s.1 j (some (b, true))))
        (fun w => TP ρ B W s.1 G w ^ (2 * q)) (merge (Y.I j) s.2 (z - B.vt ρ j b)) := by
    intro z
    show LawG.mg (Unt Y (Function.update s.1 j (some (b, true))))
      (fun w => TP ρ B W (Function.update s.1 j (some (b, true))) G w ^ (2 * q))
        (merge (Y.I j) s.2 z) = _
    unfold LawG.mg
    congr 1; funext z'
    beta_reduce
    rw [LinP.TP_acc hF s.1 j hs b, ← merge_sub_of_zero hvU, merge_sub_of_zero_off hvI]
  simp_rw [e1]
  have hm : Measurable fun z => LawG.mg (Unt Y (Function.update s.1 j (some (b, true))))
      (fun w => TP ρ B W s.1 G w ^ (2 * q)) (merge (Y.I j) s.2 (z - B.vt ρ j b)) :=
    ((hH.mgT _).merge_left (Y.I j) s.2).meas.comp (measurable_id.sub_const _)
  rw [LpShift.integral_lr_mul (B.vt ρ j b) hm]
  simp only [add_sub_cancel_right]
  show LawG.mg (Y.I j) (LawG.mg _ _) s.2 = _
  rw [mg_mg _ _ hH, ← unt_acc s.1 j hs b]
  rfl

lemma NP_rej_le (ρ ω1 : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (hF : Fam ρ B W) (hω1 : 0 ≤ ω1)
    (hW : ∀ j b, ∫ y, W j b y ^ 2 ∂(gaussian ι) ≤ ω1 ^ 2) (q : ℕ) {G : (ι → ℝ) → ℝ}
    (hG : Tame G) (s : St ι J U) (j : J) (hs : s.1 j = none) (b : U) :
    NP ρ B W q G (rejU s j b) ≤ ω1 ^ (2 * q) * NP ρ B W q G s := by
  set H0 := TP ρ B W s.1 G
  have hH0 : Tame H0 := LinP.tame_TP hF s.1 hG
  have hW1 := hF.tame j b
  set U'' := Unt Y (Function.update s.1 j (some (b, false)))
  have ptw : ∀ w, LawG.mg (Y.I j) (fun z => W j b z * H0 z) w ^ (2 * q) ≤
      ω1 ^ (2 * q) * LawG.mg (Y.I j) (fun z => H0 z ^ (2 * q)) w := by
    intro w
    have e : LawG.mg (Y.I j) (fun z => W j b z * H0 z) w =
        ∫ z, W j b z * H0 (merge (Y.I j) w z) ∂(gaussian ι) := by
      unfold LawG.mg; congr 1; funext z
      beta_reduce
      rw [hF.dep j b (merge (Y.I j) w z) z fun a ha => by simp [merge, ha]]
    rw [e]
    refine (cs_pow hW1 (hH0.merge_left (Y.I j) w) q).trans ?_
    have h1 : (∫ y, W j b y ^ 2 ∂(gaussian ι)) ^ q ≤ ω1 ^ (2 * q) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) (hW j b) q
    have h2 : 0 ≤ ∫ z, H0 (merge (Y.I j) w z) ^ (2 * q) ∂(gaussian ι) :=
      integral_nonneg fun z => (even_two_mul q).pow_nonneg _
    exact mul_le_mul_of_nonneg_right h1 h2
  show LawG.mg U'' (fun w => TP ρ B W (Function.update s.1 j (some (b, false))) G w ^ (2 * q))
      s.2 ≤ _
  rw [LinP.TP_rej hF s.1 j hs b hG]
  have hl : Tame fun w => LawG.mg (Y.I j) (fun z => W j b z * H0 z) w ^ (2 * q) :=
    ((hW1.mul hH0).mgT _).pow _
  have hr : Tame fun w => ω1 ^ (2 * q) * LawG.mg (Y.I j) (fun z => H0 z ^ (2 * q)) w :=
    ((hH0.pow _).mgT _).const_mul _
  refine (mg_mono hl hr ptw s.2).trans (le_of_eq ?_)
  rw [mg_const_mul, mg_mg _ _ (hH0.pow _)]
  congr 2
  rw [unt_rej s.1 j hs b, union_comm]

lemma supG_ellNP (ρ ω1 : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (hF : Fam ρ B W) (hω1 : 1 ≤ ω1)
    (hW : ∀ j b, ∫ y, W j b y ^ 2 ∂(gaussian ι) ≤ ω1 ^ 2) (q : ℕ) {G : (ι → ℝ) → ℝ}
    (hG : Tame G) :
    Ad.SupG B (ω1 ^ (2 * q)) fun s => ell ρ B s * NP ρ B W q G s := by
  refine ⟨fun d => (tame_ell ρ B d).meas.mul (LinP.tame_NP hF q d hG).meas,
    fun s j b hs => ?_, fun s j b hs => ?_⟩
  · have e : (fun z => ell ρ B (accU Y s j b z) * NP ρ B W q G (accU Y s j b z)) =
        fun z => ell ρ B s * (lr (B.vt ρ j b) z *
          NP ρ B W q G (Function.update s.1 j (some (b, true)), merge (Y.I j) s.2 z)) := by
      funext z; rw [ell_acc ρ B s j hs b z]; unfold accU; ring
    rw [e]
    exact (((tame_lr _).mul ((LinP.tame_NP hF q _ hG).merge_left (Y.I j) s.2)).const_mul _).integrable
  · unfold Estep
    have e : ∫ z, ell ρ B (accU Y s j b z) * NP ρ B W q G (accU Y s j b z) ∂(gaussian ι) =
        ell ρ B s * NP ρ B W q G s := by
      simp_rw [ell_acc ρ B s j hs b, mul_assoc]
      rw [integral_const_mul, NP_acc_int ρ B W hF q hG s j hs b]
    beta_reduce
    rw [e, ell_rej ρ B s j hs b]
    have hr := NP_rej_le ρ ω1 B W hF (by linarith) hW q hG s j hs b
    have hg0 := (hF.g_pos j b).le
    have hg1 : B.g j b ≤ 1 := (hF.g_lt j b).le
    have hω : 1 ≤ ω1 ^ (2 * q) := one_le_pow₀ hω1
    have hX : 0 ≤ ell ρ B s * NP ρ B W q G s :=
      mul_nonneg (ell_pos ρ B s).le (mg_nonneg _ (fun z => (even_two_mul q).pow_nonneg _) _)
    have h2 : ell ρ B s * NP ρ B W q G (rejU s j b) ≤
        ω1 ^ (2 * q) * (ell ρ B s * NP ρ B W q G s) := by
      calc ell ρ B s * NP ρ B W q G (rejU s j b)
          ≤ ell ρ B s * (ω1 ^ (2 * q) * NP ρ B W q G s) :=
            mul_le_mul_of_nonneg_left hr (ell_pos ρ B s).le
        _ = ω1 ^ (2 * q) * (ell ρ B s * NP ρ B W q G s) := by ring
    calc B.g j b * (ell ρ B s * NP ρ B W q G s) +
          (1 - B.g j b) * (ell ρ B s * NP ρ B W q G (rejU s j b))
        ≤ B.g j b * (ω1 ^ (2 * q) * (ell ρ B s * NP ρ B W q G s)) +
          (1 - B.g j b) * (ω1 ^ (2 * q) * (ell ρ B s * NP ρ B W q G s)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hX hω) hg0)
            (mul_le_mul_of_nonneg_left h2 (by linarith))
      _ = ω1 ^ (2 * q) * (ell ρ B s * NP ρ B W q G s) := by ring

lemma pair_le (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (hF : Fam ρ B W) (q : ℕ) (hq : 1 ≤ q) {G : (ι → ℝ) → ℝ} (hG : Tame G)
    (s : St ι J U) (j : J) (Φ : (ι → ℝ) → ℝ) (m1 m2 t : ℝ) (hs : s.1 j = none)
    (hT : Test Y j Φ m1 m2) (ht : 0 < t) :
    LawG.mg (Unt Y s.1) (fun z => Φ z * TP ρ B W s.1 G z) s.2 ≤
      t * m1 + m2 * √(NP ρ B W q G s) / t ^ (q - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set U := Unt Y s.1
  set H := TP ρ B W s.1 G
  have hH : Tame H := LinP.tame_TP hF s.1 hG
  have hΦ := hT.tame
  have hdep : Reads U Φ := dep_mono (I_sub_unt hs) hT.dep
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
  have hm1 : t * ∫ y, Φ y ∂(gaussian ι) ≤ t * m1 := mul_le_mul_of_nonneg_left hT.mean ht.le
  set g := fun z => |H (merge U s.2 z)| ^ (n + 1)
  have hg : Tame g := (hH.merge_left U s.2).absT.pow _
  have e3 : LawG.mg U (fun z => Φ z * |H z| ^ (n + 1)) s.2 = ∫ z, Φ z * g z ∂(gaussian ι) := by
    unfold LawG.mg; congr 1; funext z
    beta_reduce
    rw [hdep (merge U s.2 z) z fun a ha => by simp [merge, ha]]
  have e4 : ∫ z, g z ^ 2 ∂(gaussian ι) = NP ρ B W (n + 1) G s := by
    show _ = ∫ z, H (merge U s.2 z) ^ (2 * (n + 1)) ∂(gaussian ι)
    congr 1; funext z
    simp only [g]
    rw [← pow_mul, mul_comm (n + 1) 2, pow_abs, abs_of_nonneg ((even_two_mul _).pow_nonneg _)]
  have hcs := cs hΦ hg
  rw [e4] at hcs
  have hΦ2 : ∫ z, Φ z ^ 2 ∂(gaussian ι) ≤ m2 ^ 2 := hT.l2
  have hNP : 0 ≤ NP ρ B W (n + 1) G s := mg_nonneg _ (fun z => (even_two_mul _).pow_nonneg _) _
  have hsq : (∫ z, Φ z * g z ∂(gaussian ι)) ^ 2 ≤ (m2 * √(NP ρ B W (n + 1) G s)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hNP]
    exact hcs.trans (mul_le_mul_of_nonneg_right hΦ2 hNP)
  have hle : ∫ z, Φ z * g z ∂(gaussian ι) ≤ m2 * √(NP ρ B W (n + 1) G s) := by
    have h5 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg hT.m2_nonneg (Real.sqrt_nonneg _))] at h5
    exact (le_abs_self _).trans h5
  rw [e3]
  have h6 : (t ^ n)⁻¹ * ∫ z, Φ z * g z ∂(gaussian ι) ≤ m2 * √(NP ρ B W (n + 1) G s) / t ^ n := by
    rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right hle htn.le
  linarith

end LPrimP

open Mldsa.LawG.Lb.LPrimP Mldsa.LawG.Ad.PrimP Mldsa.LawG.Ad.TameP Mldsa.LawG.Ad.MgP Mldsa.LawG.Ad.Upd in
theorem specPrim (ι J U : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] :
    SpecPrim ι J U := by
  intro Y ρ β ω1 B W hF hβ hω1 hW
  refine ⟨fun θ => supG_ellinv ρ β B W hF hβ θ, ell_init ρ B, fun G q hG hq => ?_⟩
  refine ⟨supG_ellNP ρ ω1 B W hF hω1 hW q hG,
    sup_NQ B (fun j b => ⟨(hF.g_pos j b).le, (hF.g_lt j b).le⟩) q hG, ?_, ?_,
    fun s => ⟨?_, ?_, ?_, ?_⟩, fun s j Φ m1 m2 t hs hT ht => pair_le ρ B W hF q hq hG s j Φ m1 m2 t hs hT ht⟩
  · show LawG.mg (Unt Y (init ι J U).1) (fun w => TP ρ B W (init ι J U).1 G w ^ (2 * q))
      (init ι J U).2 = _
    simp only [unt_init, LinP.TP_init, mg_univ]
  · show LawG.mg (Unt Y (init ι J U).1) (fun w => TQ Y (init ι J U).1 G w ^ (2 * q))
      (init ι J U).2 = _
    simp only [unt_init, TQ_init, mg_univ]
  · exact mg_nonneg _ (fun z => (even_two_mul q).pow_nonneg _) _
  · exact mg_nonneg _ (fun z => (even_two_mul q).pow_nonneg _) _
  · exact jensen_even ((LinP.tame_TP hF s.1 hG).merge_left _ s.2) (even_two_mul q)
  · exact jensen_even ((tame_TQ s.1 hG).merge_left _ s.2) (even_two_mul q)

end Mldsa.LawG.Lb
