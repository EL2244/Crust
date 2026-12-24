import Graupel.Proof.GLawGLXiOne
import Graupel.Proof.Rejection.AdXi
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Mldsa
namespace LawG
namespace Lb
namespace LXiP

open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (Acts St Dst init accU rejU Tame Unt RejC AccC uD TQ QQ tame_TQ tame_wl Estep xiSq)
open Mldsa.LawG.Ad.TameP Mldsa.LawG.Ad.MgP Mldsa.LawG.Ad.Upd Mldsa.LawG.Ad.PrimP Mldsa.LawG.Ad.XiP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {U : Type}
variable {Y : Layout ι J}

noncomputable def XiL (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (p : MP ι) (cg cn la lam2 : ℝ) (s : St ι J U) : ℝ :=
  (1 + la) ^ (frees s.1).card * (E2L ρ B W p s + lam2 ^ (frees s.1).card *
    (cg * ∑ j' ∈ frees s.1, NP ρ B W 1 (wick (pderiv (Y.rep j') p)) s +
      (frees s.1).card * (cn * NP ρ B W 1 (wick p) s)))

lemma NPL_nonneg (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (G : (ι → ℝ) → ℝ) (s : St ι J U) :
    0 ≤ NP ρ B W 1 G s :=
  mg_nonneg _ (fun _ => by rw [show 2 * 1 = 2 from rfl]; exact sq_nonneg _) _

lemma E2L_nonneg (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (p : MP ι) (s : St ι J U) :
    0 ≤ E2L ρ B W p s := mg_nonneg _ (fun _ => sq_nonneg _) _

lemma tame_XiL {ρ : ℝ} {B : Acts Y U} {W : J → U → (ι → ℝ) → ℝ} (hF : Fam ρ B W) (p : MP ι)
    (cg cn la lam2 : ℝ) (d : Dst J U) :
    Tame fun y => XiL ρ B W p cg cn la lam2 ((d, y) : St ι J U) := by
  have h1 : Tame fun y => E2L ρ B W p ((d, y) : St ι J U) := (tame_E2fL hF p d).mgT (Unt Y d)
  have h2 : Tame fun y => ∑ j' ∈ frees d, NP ρ B W 1 (wick (pderiv (Y.rep j') p)) ((d, y) : St ι J U) :=
    Tame.sum _ fun j' _ => LinP.tame_NP hF 1 d (tame_wick _)
  have h3 : Tame fun y => NP ρ B W 1 (wick p) ((d, y) : St ι J U) := LinP.tame_NP hF 1 d (tame_wick p)
  have h4 := (h1.add (((h2.const_mul cg).add ((h3.const_mul cn).const_mul ((frees d).card : ℝ))).const_mul
    (lam2 ^ (frees d).card))).const_mul ((1 + la) ^ (frees d).card)
  exact h4

lemma int_accL {Φ : (ι → ℝ) → ℝ} (hΦ : Tame Φ) (s : St ι J U) (j : J) :
    Integrable (fun z => Φ (merge (Y.I j) s.2 z)) (gaussian ι) := hΦ.integrable_merge _ _

lemma frees_initL : frees (init ι J U).1 = univ := by ext j; simp [frees, init]

lemma E2L_init (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (p : MP ι) :
    E2L ρ B W p (init ι J U) = 0 := by
  unfold E2L
  simp only [LinP.TP_init, TQ_init, sub_self]
  rw [show (fun _ : ι → ℝ => (0 : ℝ) ^ 2) = fun _ => (0 : ℝ) by funext; ring, mg_const]

lemma NPL_init (ρ : ℝ) (B : Acts Y U) (W : J → U → (ι → ℝ) → ℝ) (q : MP ι) :
    NP ρ B W 1 (wick q) (init ι J U) = fis q q := by
  unfold NP
  rw [LinP.TP_init, unt_init, mg_univ, ← int_sq_wick]

set_option maxHeartbeats 1000000 in
theorem specXiL : SpecXi ι J U := by
  intro Y ρ gb β gam ω1 ψ1 ch la lam2 nk B W dd Um k hF hU hgb hvt hgam hβ hgam0 hgb0 hω1 hW hψ0 hψ
    hch hla hl1 hl2 hnk
  set p := FP dd Um 1 k with hp
  have hFr : FrK dd Um 1 k = wick p := (l2S0 ι).FrK_eq dd Um 1 k hU.orth
  rw [hFr] at hnk ⊢
  set cg := β * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) with hcg
  set cn := (1 + 1 / la) * 17 * ψ1 ^ 2 with hcn
  have hg0 : ∀ j b, 0 ≤ B.g j b := fun j b => (hF.g_pos j b).le
  have hg1 : ∀ j b, B.g j b < 1 := hF.g_lt
  have hω0 : 0 ≤ ω1 := by linarith
  have hlam0 : 1 ≤ lam2 := le_trans (by nlinarith) hl1
  have hcg0 : 0 ≤ cg := by
    have : 0 ≤ β * k := mul_nonneg hβ (Nat.cast_nonneg k)
    have : 0 ≤ 1 + 1 / la := by positivity
    positivity
  have hcn0 : 0 ≤ cn := by positivity
  have hL : 1 ≤ 1 + la := by linarith
  refine ⟨XiL ρ B W p cg cn la lam2, ⟨fun d => (tame_XiL hF p cg cn la lam2 d).meas,
    fun s j b _ => int_accL (tame_XiL hF p cg cn la lam2 _) s j, ?_⟩, ?_, ?_, ?_⟩
  ·
    intro s j b hd
    set d := s.1
    set F := frees d
    set m' := (F.erase j).card
    have hj : j ∈ F := mem_frees.2 hd
    have hm : F.card = m' + 1 := (Finset.card_erase_add_one hj).symm
    have hfa : ∀ z, frees (accU Y s j b z).1 = F.erase j := fun z => frees_upd d j (b, true)
    have hfr : frees (rejU s j b).1 = F.erase j := frees_upd d j (b, false)
    set P' := lam2 ^ m'
    set L' := (1 + la) ^ m'
    have eacc : ∀ z, XiL ρ B W p cg cn la lam2 (accU Y s j b z) = L' * (E2L ρ B W p (accU Y s j b z) +
        P' * (cg * ∑ j' ∈ F.erase j, NP ρ B W 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) +
          m' * (cn * NP ρ B W 1 (wick p) (accU Y s j b z)))) := fun z => by
      unfold XiL; rw [hfa z]
    have erej : XiL ρ B W p cg cn la lam2 (rejU s j b) = L' * (E2L ρ B W p (rejU s j b) +
        P' * (cg * ∑ j' ∈ F.erase j, NP ρ B W 1 (wick (pderiv (Y.rep j') p)) (rejU s j b) +
          m' * (cn * NP ρ B W 1 (wick p) (rejU s j b)))) := by
      unfold XiL; rw [hfr]
    have eXi : XiL ρ B W p cg cn la lam2 s = L' * (1 + la) * (E2L ρ B W p s + P' * lam2 *
        (cg * (NP ρ B W 1 (wick (pderiv (Y.rep j) p)) s +
          ∑ j' ∈ F.erase j, NP ρ B W 1 (wick (pderiv (Y.rep j') p)) s) +
          (m' + 1) * (cn * NP ρ B W 1 (wick p) s))) := by
      unfold XiL
      rw [show frees s.1 = F from rfl, hm, ← Finset.add_sum_erase F _ hj, pow_succ, pow_succ]
      push_cast; ring
    set d' := Function.update d j (some (b, true))
    have iE : Integrable (fun z => E2L ρ B W p (accU Y s j b z)) (gaussian ι) :=
      int_accL (Φ := fun y => E2L ρ B W p ((d', y) : St ι J U))
        ((tame_E2fL hF p d').mgT (Unt Y d')) s j
    have iN : ∀ r : MP ι, Integrable (fun z => NP ρ B W 1 (wick r) (accU Y s j b z)) (gaussian ι) :=
      fun r => int_accL (Φ := fun y => NP ρ B W 1 (wick r) ((d', y) : St ι J U))
        (LinP.tame_NP hF 1 d' (tame_wick r)) s j
    have iint : ∫ z, XiL ρ B W p cg cn la lam2 (accU Y s j b z) ∂(gaussian ι) =
        L' * (∫ z, E2L ρ B W p (accU Y s j b z) ∂(gaussian ι) +
          P' * (cg * ∑ j' ∈ F.erase j, ∫ z, NP ρ B W 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) ∂(gaussian ι) +
            m' * (cn * ∫ z, NP ρ B W 1 (wick p) (accU Y s j b z) ∂(gaussian ι)))) := by
      have iA : Integrable (fun z => cg * ∑ j' ∈ F.erase j,
          NP ρ B W 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z)) (gaussian ι) :=
        (integrable_finsetSum _ fun j' _ => iN _).const_mul cg
      have iB : Integrable (fun z => (m' : ℝ) * (cn * NP ρ B W 1 (wick p) (accU Y s j b z))) (gaussian ι) :=
        ((iN p).const_mul cn).const_mul _
      have iAB : Integrable (fun z => P' * (cg * ∑ j' ∈ F.erase j,
          NP ρ B W 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) +
          (m' : ℝ) * (cn * NP ρ B W 1 (wick p) (accU Y s j b z)))) (gaussian ι) := (iA.add iB).const_mul P'
      calc ∫ z, XiL ρ B W p cg cn la lam2 (accU Y s j b z) ∂(gaussian ι)
          = ∫ z, L' * (E2L ρ B W p (accU Y s j b z) + P' * (cg * ∑ j' ∈ F.erase j,
            NP ρ B W 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) +
            (m' : ℝ) * (cn * NP ρ B W 1 (wick p) (accU Y s j b z)))) ∂(gaussian ι) := by
            congr 1; funext z; exact eacc z
        _ = L' * ∫ z, (E2L ρ B W p (accU Y s j b z) + P' * (cg * ∑ j' ∈ F.erase j,
            NP ρ B W 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) +
            (m' : ℝ) * (cn * NP ρ B W 1 (wick p) (accU Y s j b z)))) ∂(gaussian ι) := integral_const_mul _ _
        _ = L' * (∫ z, E2L ρ B W p (accU Y s j b z) ∂(gaussian ι) + ∫ z, P' * (cg * ∑ j' ∈ F.erase j,
            NP ρ B W 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) +
            (m' : ℝ) * (cn * NP ρ B W 1 (wick p) (accU Y s j b z))) ∂(gaussian ι)) := by
            rw [integral_add iE iAB]
        _ = _ := by
            rw [integral_const_mul, integral_add iA iB, integral_const_mul, integral_const_mul,
              integral_const_mul, integral_finsetSum _ fun j' _ => iN _]
    have bE := step_E2L hF dd hU k hvt hgam hgam0 hg0 hgb hg1 hψ0 hψ hch hla s hd b
    have bN0 := step_NL hF k hvt hg0 hgb hg1 hω0 hW hch hl1 hl2 s hd b p (totalDegree_FP dd Um k)
      fun m hm i _ => allEv_FP dd Um k m hm i (mem_univ i)
    have bN : ∀ j' ∈ F.erase j, B.g j b * ∫ z, NP ρ B W 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) ∂(gaussian ι) +
        (1 - B.g j b) * NP ρ B W 1 (wick (pderiv (Y.rep j') p)) (rejU s j b) ≤
        lam2 * NP ρ B W 1 (wick (pderiv (Y.rep j') p)) s := by
      intro j' hj'
      have hne : j' ≠ j := Finset.ne_of_mem_erase hj'
      have ha : Y.rep j' ∉ Y.I j := disj_I_of_ne hne.symm (Y.rep_mem j')
      exact step_NL hF k hvt hg0 hgb hg1 hω0 hW hch hl1 hl2 s hd b _ (totalDegree_pderiv_FP dd Um k _)
        (allEv_pderiv ha fun m hm i _ => allEv_FP dd Um k m hm i (mem_univ i))
    unfold Estep
    rw [iint, erej, eXi]
    have hsum : B.g j b * (∑ j' ∈ F.erase j, ∫ z, NP ρ B W 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) ∂(gaussian ι)) +
        (1 - B.g j b) * ∑ j' ∈ F.erase j, NP ρ B W 1 (wick (pderiv (Y.rep j') p)) (rejU s j b) ≤
        lam2 * ∑ j' ∈ F.erase j, NP ρ B W 1 (wick (pderiv (Y.rep j') p)) s := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum bN
    exact assemble (pow_nonneg (by linarith) _) (one_le_pow₀ hlam0) hlam0 hla.le hcg0 hcn0 (Nat.cast_nonneg _)
      (NPL_nonneg _ _ _ _ _) (NPL_nonneg _ _ _ _ _)
      (Finset.sum_nonneg fun j' _ => NPL_nonneg _ _ _ _ _) bE hsum bN0
  ·
    intro s
    unfold XiL
    have hE := E2L_nonneg ρ B W p s
    have hSum : 0 ≤ ∑ j' ∈ frees s.1, NP ρ B W 1 (wick (pderiv (Y.rep j') p)) s :=
      Finset.sum_nonneg fun _ _ => NPL_nonneg _ _ _ _ _
    have hN := NPL_nonneg ρ B W (wick p) s
    have hl : 0 ≤ lam2 := by linarith
    exact mul_nonneg (pow_nonneg (by linarith) _) (add_nonneg hE (mul_nonneg (pow_nonneg hl _)
      (add_nonneg (mul_nonneg hcg0 hSum) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hcn0 hN)))))
  ·
    intro s
    have hPQ : PP ρ B W (wick p) s - QQ Y (wick p) s =
        ∫ z, wick (qPL ρ B W s p - qQ Y s p) z ∂(gaussian ι) := by
      unfold PP QQ
      rw [mg_apply, mg_apply]
      simp only [TP_resL hF, TQ_res]
      rw [← integral_sub ((tame_wick _).integrable) ((tame_wick _).integrable)]
      congr 1; funext z
      rw [(wickS0 ι).sub]
    have h1 : (PP ρ B W (wick p) s - QQ Y (wick p) s) ^ 2 ≤ E2L ρ B W p s := by
      rw [hPQ, E2L_eq hF]; exact sq_int_wick_le _
    refine h1.trans ?_
    unfold XiL
    have h2 : 0 ≤ lam2 ^ (frees s.1).card *
        (cg * ∑ j' ∈ frees s.1, NP ρ B W 1 (wick (pderiv (Y.rep j') p)) s +
          (frees s.1).card * (cn * NP ρ B W 1 (wick p) s)) := by
      have hSum : 0 ≤ ∑ j' ∈ frees s.1, NP ρ B W 1 (wick (pderiv (Y.rep j') p)) s :=
        Finset.sum_nonneg fun _ _ => NPL_nonneg _ _ _ _ _
      have hN := NPL_nonneg ρ B W (wick p) s
      have hl : 0 ≤ lam2 := by linarith
      exact mul_nonneg (pow_nonneg hl _)
        (add_nonneg (mul_nonneg hcg0 hSum) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hcn0 hN)))
    have h3 : 1 ≤ (1 + la) ^ (frees s.1).card := one_le_pow₀ hL
    have h4 := E2L_nonneg ρ B W p s
    exact (le_add_of_nonneg_right h2).trans (le_mul_of_one_le_left (add_nonneg h4 h2) h3)
  ·
    unfold XiL
    rw [frees_initL, E2L_init, card_univ]
    simp only [NPL_init]
    have hgr : ∀ a : ι, fis (pderiv a p) (pderiv a p) = (k / Fintype.card ι) * fis p p := by
      intro a
      have := (l6S0 ι).grad dd Um k (Pi.single a 1) hU
      rw [alg.dv_single] at this
      rw [this]
      have : sqn (Pi.single a (1 : ℝ) : ι → ℝ) = 1 := by
        unfold sqn; rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]; simp
      rw [this, one_mul]
    simp only [hgr, Finset.sum_const, card_univ, nsmul_eq_mul]
    have hpp : fis p p ≤ nk ^ 2 := by rw [← int_sq_wick]; exact hnk
    have hpp0 : 0 ≤ fis p p := alg.nonneg p
    unfold xiSq
    have : 0 ≤ (1 + la) ^ Fintype.card J * lam2 ^ Fintype.card J * (Fintype.card J : ℝ) *
        (cg * (k / Fintype.card ι) + cn) := by
      have : 0 ≤ lam2 := by linarith
      have : (0 : ℝ) ≤ k / Fintype.card ι := by positivity
      positivity
    calc (1 + la) ^ Fintype.card J * (0 + lam2 ^ Fintype.card J *
          (cg * ((Fintype.card J : ℝ) * (k / Fintype.card ι * fis p p)) +
            (Fintype.card J : ℝ) * (cn * fis p p)))
        = (1 + la) ^ Fintype.card J * lam2 ^ Fintype.card J * (Fintype.card J : ℝ) *
          (cg * (k / Fintype.card ι) + cn) * fis p p := by ring
      _ ≤ (1 + la) ^ Fintype.card J * lam2 ^ Fintype.card J * (Fintype.card J : ℝ) *
          (cg * (k / Fintype.card ι) + cn) * nk ^ 2 := mul_le_mul_of_nonneg_left hpp this
      _ = _ := by rw [hcg, hcn]

end LXiP

open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (Acts)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {U : Type}

theorem specXi (ι J U : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] :
    SpecXi ι J U := LXiP.specXiL

end Lb
end LawG
end Mldsa
