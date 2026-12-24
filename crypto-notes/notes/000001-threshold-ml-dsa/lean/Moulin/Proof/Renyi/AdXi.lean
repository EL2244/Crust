import Moulin.Proof.Renyi.AdXiOne

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.XiP

open Moulin.Proof.Renyi.Ad.TameP Moulin.Proof.Renyi.Ad.MgP Moulin.Proof.Renyi.Ad.Upd Moulin.Proof.Renyi.Ad.PrimP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Y : Layout ι J}

noncomputable def Xi (ρ Smax gb : ℝ) (A : Acts Y V) (p : MP ι) (cg cn la lam2 : ℝ) (s : St ι J V) : ℝ :=
  (1 + la) ^ (frees s.1).card * (E2 ρ Smax gb A p s + lam2 ^ (frees s.1).card *
    (cg * ∑ j' ∈ frees s.1, NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) s +
      (frees s.1).card * (cn * NP ρ Smax gb A 1 (wick p) s)))

lemma NP_nonneg (ρ Smax gb : ℝ) (A : Acts Y V) (G : (ι → ℝ) → ℝ) (s : St ι J V) :
    0 ≤ NP ρ Smax gb A 1 G s :=
  mg_nonneg _ (fun _ => by rw [show 2 * 1 = 2 from rfl]; exact sq_nonneg _) _

lemma E2_nonneg (ρ Smax gb : ℝ) (A : Acts Y V) (p : MP ι) (s : St ι J V) :
    0 ≤ E2 ρ Smax gb A p s := mg_nonneg _ (fun _ => sq_nonneg _) _

lemma tame_Xi (ρ Smax gb : ℝ) (A : Acts Y V) (p : MP ι) (cg cn la lam2 : ℝ) (d : Dst J V) :
    Tame fun y => Xi ρ Smax gb A p cg cn la lam2 ((d, y) : St ι J V) := by
  have h1 : Tame fun y => E2 ρ Smax gb A p ((d, y) : St ι J V) := (tame_E2f ρ Smax gb A p d).mgT (Unt Y d)
  have h2 : Tame fun y => ∑ j' ∈ frees d, NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) ((d, y) : St ι J V) :=
    Tame.sum _ fun j' _ => tame_NP ρ Smax gb A 1 d (tame_wick _)
  have h3 : Tame fun y => NP ρ Smax gb A 1 (wick p) ((d, y) : St ι J V) := tame_NP ρ Smax gb A 1 d (tame_wick p)
  have h4 := (h1.add (((h2.const_mul cg).add ((h3.const_mul cn).const_mul ((frees d).card : ℝ))).const_mul
    (lam2 ^ (frees d).card))).const_mul ((1 + la) ^ (frees d).card)
  exact h4

lemma int_acc {Φ : (ι → ℝ) → ℝ} (hΦ : Tame Φ) (s : St ι J V) (j : J) :
    Integrable (fun z => Φ (merge (Y.I j) s.2 z)) (γ ι) := hΦ.integrable_merge _ _

lemma frees_init : frees (init ι J V).1 = univ := by ext j; simp [frees, init]

lemma E2_init (ρ Smax gb : ℝ) (A : Acts Y V) (p : MP ι) : E2 ρ Smax gb A p (init ι J V) = 0 := by
  unfold E2
  simp only [TP_init, TQ_init, sub_self]
  rw [show (fun _ : ι → ℝ => (0 : ℝ) ^ 2) = fun _ => (0 : ℝ) by funext; ring, mg_const]

lemma NP_init (ρ Smax gb : ℝ) (A : Acts Y V) (q : MP ι) :
    NP ρ Smax gb A 1 (wick q) (init ι J V) = fis q q := by
  unfold NP
  rw [TP_init, unt_init, mg_univ, ← int_sq_wick]

lemma assemble {L' P' lam2 la cg cn m' g E0 Nj N0 S aE rE aS rS aN rN : ℝ} (hL' : 0 ≤ L') (hP'1 : 1 ≤ P')
    (hlam : 1 ≤ lam2) (hla : 0 ≤ la) (hcg : 0 ≤ cg) (hcn : 0 ≤ cn) (hm' : 0 ≤ m') (hNj : 0 ≤ Nj)
    (hN0 : 0 ≤ N0) (hS : 0 ≤ S)
    (bE : g * aE + (1 - g) * rE ≤ (1 + la) * E0 + cg * Nj + cn * N0)
    (bS : g * aS + (1 - g) * rS ≤ lam2 * S) (bN : g * aN + (1 - g) * rN ≤ lam2 * N0) :
    g * (L' * (aE + P' * (cg * aS + m' * (cn * aN)))) + (1 - g) * (L' * (rE + P' * (cg * rS + m' * (cn * rN)))) ≤
      1 * (L' * (1 + la) * (E0 + P' * lam2 * (cg * (Nj + S) + (m' + 1) * (cn * N0)))) := by
  have hP'0 : 0 ≤ P' := by linarith
  have e : g * (L' * (aE + P' * (cg * aS + m' * (cn * aN)))) + (1 - g) * (L' * (rE + P' * (cg * rS + m' * (cn * rN)))) =
      L' * ((g * aE + (1 - g) * rE) + P' * cg * (g * aS + (1 - g) * rS) + P' * m' * cn * (g * aN + (1 - g) * rN)) := by
    ring
  rw [e]
  have c1 := mul_le_mul_of_nonneg_left bS (mul_nonneg hP'0 hcg)
  have c2 := mul_le_mul_of_nonneg_left bN (mul_nonneg (mul_nonneg hP'0 hm') hcn)
  have hPl : 1 ≤ P' * lam2 := one_le_mul_of_one_le_of_one_le hP'1 hlam
  have hL : 1 ≤ 1 + la := by linarith
  have hLP : 1 ≤ (1 + la) * (P' * lam2) := one_le_mul_of_one_le_of_one_le hL hPl
  have d1 : cg * Nj ≤ (1 + la) * (P' * lam2) * (cg * Nj) := le_mul_of_one_le_left (mul_nonneg hcg hNj) hLP
  have d2 : cn * N0 ≤ (1 + la) * (P' * lam2) * (cn * N0) := le_mul_of_one_le_left (mul_nonneg hcn hN0) hLP
  have hX : 0 ≤ P' * cg * (lam2 * S) + P' * m' * cn * (lam2 * N0) := by
    have : 0 ≤ lam2 := by linarith
    positivity
  have d3 : P' * cg * (lam2 * S) + P' * m' * cn * (lam2 * N0) ≤
      (1 + la) * (P' * cg * (lam2 * S) + P' * m' * cn * (lam2 * N0)) := le_mul_of_one_le_left hX hL
  have inner : (g * aE + (1 - g) * rE) + P' * cg * (g * aS + (1 - g) * rS) + P' * m' * cn * (g * aN + (1 - g) * rN) ≤
      (1 + la) * (E0 + P' * lam2 * (cg * (Nj + S) + (m' + 1) * (cn * N0))) := by
    have eR : (1 + la) * (E0 + P' * lam2 * (cg * (Nj + S) + (m' + 1) * (cn * N0))) =
        (1 + la) * E0 + (1 + la) * (P' * lam2) * (cg * Nj) + (1 + la) * (P' * lam2) * (cn * N0) +
          (1 + la) * (P' * cg * (lam2 * S) + P' * m' * cn * (lam2 * N0)) := by ring
    rw [eR]
    linarith
  calc L' * ((g * aE + (1 - g) * rE) + P' * cg * (g * aS + (1 - g) * rS) + P' * m' * cn * (g * aN + (1 - g) * rN))
      ≤ L' * ((1 + la) * (E0 + P' * lam2 * (cg * (Nj + S) + (m' + 1) * (cn * N0)))) :=
        mul_le_mul_of_nonneg_left inner hL'
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem specXi' : SpecXi ι J V := by
  intro Y ρ Smax gb β gam ω1 ψ1 ch la lam2 nk A dd U k hB hU hvt hgam hβ hgam0 hgb0 hω1 hW hψ0 hψ
    hch hla hl1 hl2 hnk
  set p := FP dd U 1 k with hp
  have hF : FrK dd U 1 k = wick p := (l2S0 ι).FrK_eq dd U 1 k hU.orth
  rw [hF] at hnk ⊢
  set cg := β * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) with hcg
  set cn := (1 + 1 / la) * 17 * ψ1 ^ 2 with hcn
  have hg0 : ∀ j b, 0 ≤ A.g j b := fun j b => (hB.g_pos j b).le
  have hgb : ∀ j b, A.g j b ≤ gb := hB.g_le
  have hg1 : ∀ j b, A.g j b < 1 := fun j b => (hB.g_le j b).trans_lt hB.gb_lt
  have hω0 : 0 ≤ ω1 := by linarith
  have hlam0 : 1 ≤ lam2 := le_trans (by nlinarith) hl1
  have hcg0 : 0 ≤ cg := by
    have : 0 ≤ β * k := mul_nonneg hβ (Nat.cast_nonneg k)
    have : 0 ≤ 1 + 1 / la := by positivity
    positivity
  have hcn0 : 0 ≤ cn := by positivity
  have hL : 1 ≤ 1 + la := by linarith
  refine ⟨Xi ρ Smax gb A p cg cn la lam2, ⟨fun d => (tame_Xi ρ Smax gb A p cg cn la lam2 d).meas,
    fun s j b _ => int_acc (tame_Xi ρ Smax gb A p cg cn la lam2 _) s j, ?_⟩, ?_, ?_, ?_⟩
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
    have eacc : ∀ z, Xi ρ Smax gb A p cg cn la lam2 (accU Y s j b z) = L' * (E2 ρ Smax gb A p (accU Y s j b z) +
        P' * (cg * ∑ j' ∈ F.erase j, NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) +
          m' * (cn * NP ρ Smax gb A 1 (wick p) (accU Y s j b z)))) := fun z => by
      unfold Xi; rw [hfa z]
    have erej : Xi ρ Smax gb A p cg cn la lam2 (rejU s j b) = L' * (E2 ρ Smax gb A p (rejU s j b) +
        P' * (cg * ∑ j' ∈ F.erase j, NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) (rejU s j b) +
          m' * (cn * NP ρ Smax gb A 1 (wick p) (rejU s j b)))) := by
      unfold Xi; rw [hfr]
    have eXi : Xi ρ Smax gb A p cg cn la lam2 s = L' * (1 + la) * (E2 ρ Smax gb A p s + P' * lam2 *
        (cg * (NP ρ Smax gb A 1 (wick (pderiv (Y.rep j) p)) s +
          ∑ j' ∈ F.erase j, NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) s) +
          (m' + 1) * (cn * NP ρ Smax gb A 1 (wick p) s))) := by
      unfold Xi
      rw [show frees s.1 = F from rfl, hm, ← Finset.add_sum_erase F _ hj, pow_succ, pow_succ]
      push_cast; ring
    set d' := Function.update d j (some (b, true))
    have iE : Integrable (fun z => E2 ρ Smax gb A p (accU Y s j b z)) (γ ι) :=
      int_acc (Φ := fun y => E2 ρ Smax gb A p ((d', y) : St ι J V))
        ((tame_E2f ρ Smax gb A p d').mgT (Unt Y d')) s j
    have iN : ∀ r : MP ι, Integrable (fun z => NP ρ Smax gb A 1 (wick r) (accU Y s j b z)) (γ ι) :=
      fun r => int_acc (Φ := fun y => NP ρ Smax gb A 1 (wick r) ((d', y) : St ι J V))
        (tame_NP ρ Smax gb A 1 d' (tame_wick r)) s j
    have iint : ∫ z, Xi ρ Smax gb A p cg cn la lam2 (accU Y s j b z) ∂(γ ι) =
        L' * (∫ z, E2 ρ Smax gb A p (accU Y s j b z) ∂(γ ι) +
          P' * (cg * ∑ j' ∈ F.erase j, ∫ z, NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) ∂(γ ι) +
            m' * (cn * ∫ z, NP ρ Smax gb A 1 (wick p) (accU Y s j b z) ∂(γ ι)))) := by
      have iA : Integrable (fun z => cg * ∑ j' ∈ F.erase j,
          NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z)) (γ ι) :=
        (integrable_finsetSum _ fun j' _ => iN _).const_mul cg
      have iB : Integrable (fun z => (m' : ℝ) * (cn * NP ρ Smax gb A 1 (wick p) (accU Y s j b z))) (γ ι) :=
        ((iN p).const_mul cn).const_mul _
      have iAB : Integrable (fun z => P' * (cg * ∑ j' ∈ F.erase j,
          NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) +
          (m' : ℝ) * (cn * NP ρ Smax gb A 1 (wick p) (accU Y s j b z)))) (γ ι) := (iA.add iB).const_mul P'
      calc ∫ z, Xi ρ Smax gb A p cg cn la lam2 (accU Y s j b z) ∂(γ ι)
          = ∫ z, L' * (E2 ρ Smax gb A p (accU Y s j b z) + P' * (cg * ∑ j' ∈ F.erase j,
            NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) +
            (m' : ℝ) * (cn * NP ρ Smax gb A 1 (wick p) (accU Y s j b z)))) ∂(γ ι) := by
            congr 1; funext z; exact eacc z
        _ = L' * ∫ z, (E2 ρ Smax gb A p (accU Y s j b z) + P' * (cg * ∑ j' ∈ F.erase j,
            NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) +
            (m' : ℝ) * (cn * NP ρ Smax gb A 1 (wick p) (accU Y s j b z)))) ∂(γ ι) := integral_const_mul _ _
        _ = L' * (∫ z, E2 ρ Smax gb A p (accU Y s j b z) ∂(γ ι) + ∫ z, P' * (cg * ∑ j' ∈ F.erase j,
            NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) +
            (m' : ℝ) * (cn * NP ρ Smax gb A 1 (wick p) (accU Y s j b z))) ∂(γ ι)) := by
            rw [integral_add iE iAB]
        _ = _ := by
            rw [integral_const_mul, integral_add iA iB, integral_const_mul, integral_const_mul,
              integral_const_mul, integral_finsetSum _ fun j' _ => iN _]
    have bE := step_E2 dd hU k hvt hgam hgam0 hg0 hgb hg1 hψ0 hψ hch hla s hd b
    have bN0 := step_N k hvt hg0 hgb hg1 hω0 hW hch hl1 hl2 s hd b p (totalDegree_FP dd U k)
      fun m hm i _ => allEv_FP dd U k m hm i (mem_univ i)
    have bN : ∀ j' ∈ F.erase j, A.g j b * ∫ z, NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) ∂(γ ι) +
        (1 - A.g j b) * NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) (rejU s j b) ≤
        lam2 * NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) s := by
      intro j' hj'
      have hne : j' ≠ j := Finset.ne_of_mem_erase hj'
      have ha : Y.rep j' ∉ Y.I j := disj_I_of_ne hne.symm (Y.rep_mem j')
      exact step_N k hvt hg0 hgb hg1 hω0 hW hch hl1 hl2 s hd b _ (totalDegree_pderiv_FP dd U k _)
        (allEv_pderiv ha fun m hm i _ => allEv_FP dd U k m hm i (mem_univ i))
    unfold Estep
    rw [iint, erej, eXi]
    have hsum : A.g j b * (∑ j' ∈ F.erase j, ∫ z, NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) (accU Y s j b z) ∂(γ ι)) +
        (1 - A.g j b) * ∑ j' ∈ F.erase j, NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) (rejU s j b) ≤
        lam2 * ∑ j' ∈ F.erase j, NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) s := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum bN
    exact assemble (pow_nonneg (by linarith) _) (one_le_pow₀ hlam0) hlam0 hla.le hcg0 hcn0 (Nat.cast_nonneg _)
      (NP_nonneg _ _ _ _ _ _) (NP_nonneg _ _ _ _ _ _)
      (Finset.sum_nonneg fun j' _ => NP_nonneg _ _ _ _ _ _) bE hsum bN0
  ·
    intro s
    unfold Xi
    have hE := E2_nonneg ρ Smax gb A p s
    have hSum : 0 ≤ ∑ j' ∈ frees s.1, NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) s :=
      Finset.sum_nonneg fun _ _ => NP_nonneg _ _ _ _ _ _
    have hN := NP_nonneg ρ Smax gb A (wick p) s
    have hl : 0 ≤ lam2 := by linarith
    exact mul_nonneg (pow_nonneg (by linarith) _) (add_nonneg hE (mul_nonneg (pow_nonneg hl _)
      (add_nonneg (mul_nonneg hcg0 hSum) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hcn0 hN)))))
  ·
    intro s
    have hPQ : PP ρ Smax gb A (wick p) s - QQ Y (wick p) s =
        ∫ z, wick (qP ρ Smax gb A s p - qQ Y s p) z ∂(γ ι) := by
      unfold PP QQ
      rw [mg_apply, mg_apply]
      simp only [TP_res, TQ_res]
      rw [← integral_sub ((tame_wick _).integrable) ((tame_wick _).integrable)]
      congr 1; funext z
      rw [(wickS0 ι).sub]
    have h1 : (PP ρ Smax gb A (wick p) s - QQ Y (wick p) s) ^ 2 ≤ E2 ρ Smax gb A p s := by
      rw [hPQ, E2_eq]; exact sq_int_wick_le _
    refine h1.trans ?_
    unfold Xi
    have h2 : 0 ≤ lam2 ^ (frees s.1).card *
        (cg * ∑ j' ∈ frees s.1, NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) s +
          (frees s.1).card * (cn * NP ρ Smax gb A 1 (wick p) s)) := by
      have hSum : 0 ≤ ∑ j' ∈ frees s.1, NP ρ Smax gb A 1 (wick (pderiv (Y.rep j') p)) s :=
        Finset.sum_nonneg fun _ _ => NP_nonneg _ _ _ _ _ _
      have hN := NP_nonneg ρ Smax gb A (wick p) s
      have hl : 0 ≤ lam2 := by linarith
      exact mul_nonneg (pow_nonneg hl _)
        (add_nonneg (mul_nonneg hcg0 hSum) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hcn0 hN)))
    have h3 : 1 ≤ (1 + la) ^ (frees s.1).card := one_le_pow₀ hL
    have h4 := E2_nonneg ρ Smax gb A p s
    exact (le_add_of_nonneg_right h2).trans (le_mul_of_one_le_left (add_nonneg h4 h2) h3)
  ·
    unfold Xi
    rw [frees_init, E2_init, card_univ]
    simp only [NP_init]
    have hgr : ∀ a : ι, fis (pderiv a p) (pderiv a p) = (k / Fintype.card ι) * fis p p := by
      intro a
      have := (l6S0 ι).grad dd U k (Pi.single a 1) hU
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

end Moulin.Proof.Renyi.Ad.XiP
