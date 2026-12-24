import MoulinTracked.Proof.Gradient.C

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat ENNReal NNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Chaos.Ph2Hol

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.XiP
open Moulin.Proof.Renyi.Ad.TameP Moulin.Proof.Renyi.Ad.MgP Moulin.Proof.Renyi.Ad.Upd Moulin.Proof.Renyi.Ad.PrimP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Y : Layout ι J}

noncomputable def xiSqT (n H k : ℕ) (β gb gam ψ1 ch la lam2 nk t : ℝ) : ℝ :=
  (1 + la) ^ n * lam2 ^ n * n *
    (β * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) * (k / H) * t ^ (k - 1) +
      (1 + 1 / la) * 17 * ψ1 ^ 2 * t ^ k) * nk ^ 2

def SpecXiT (ι J V : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] : Prop :=
  ∀ (Y : Layout ι J) (ρ Smax gb β gam ω1 ψ1 ch la lam2 nk t : ℝ) (A : Acts Y V) (d : ℕ → ℝ)
    (U : Matrix ι ι ℝ) (k : ℕ), Base ρ Smax gb A → Flat U → (∀ j b, Moulin.Proof.Renyi.sq (A.vt ρ j b) ≤ β) →
    (∀ j b, A.g j b / (1 - A.g j b) ≤ gam) → 0 ≤ β → 0 ≤ gam → 0 ≤ gb → 1 ≤ ω1 →
    (∀ j b, ∫ y, W1 ρ Smax gb A j b y ^ 2 ∂(γ ι) ≤ ω1 ^ 2) → 0 ≤ ψ1 →
    (∀ j b, ∫ y, (gb * psi1 Smax (A.vt ρ j b) y / (1 - A.g j b)) ^ 2 ∂(γ ι) ≤ ψ1 ^ 2) →
    Real.cosh √(β * k) ≤ ch → 0 < la → 1 < t → ω1 ^ 2 ≤ lam2 →
    gb * Real.exp (β / (t - 1)) + (1 - gb) * ω1 ^ 2 ≤ lam2 →
    ∫ y, FrK d U 1 k y ^ 2 ∂(γ ι) ≤ nk ^ 2 →
    Pot A (fun s => (PP ρ Smax gb A (FrK d U 1 k) s - QQ Y (FrK d U 1 k) s) ^ 2)
      (xiSqT (Fintype.card J) (Fintype.card ι) k β gb gam ψ1 ch la lam2 nk t)

noncomputable def XiT (ρ Smax gb : ℝ) (A : Acts Y V) (t : ℝ) (p : MP ι) (cg cn la lam2 : ℝ) (s : St ι J V) : ℝ :=
  (1 + la) ^ (frees s.1).card * (E2 ρ Smax gb A p s + lam2 ^ (frees s.1).card *
    (cg * ∑ j' ∈ frees s.1, Phi ρ Smax gb A t (pderiv (Y.rep j') p) s +
      (frees s.1).card * (cn * Phi ρ Smax gb A t p s)))

lemma tame_XiT (ρ Smax gb : ℝ) (A : Acts Y V) (t : ℝ) (p : MP ι) (cg cn la lam2 : ℝ) (d : Dst J V) :
    Tame fun y => XiT ρ Smax gb A t p cg cn la lam2 ((d, y) : St ι J V) := by
  have h1 : Tame fun y => E2 ρ Smax gb A p ((d, y) : St ι J V) := (tame_E2f ρ Smax gb A p d).mgT (Unt Y d)
  have h2 : Tame fun y => ∑ j' ∈ frees d, Phi ρ Smax gb A t (pderiv (Y.rep j') p) ((d, y) : St ι J V) :=
    Tame.sum _ fun j' _ => tame_Phi ρ Smax gb A t _ d
  have h3 : Tame fun y => Phi ρ Smax gb A t p ((d, y) : St ι J V) := tame_Phi ρ Smax gb A t p d
  exact (h1.add (((h2.const_mul cg).add ((h3.const_mul cn).const_mul ((frees d).card : ℝ))).const_mul
    (lam2 ^ (frees d).card))).const_mul ((1 + la) ^ (frees d).card)

lemma totalDegree_pderiv_FP' (dd : ℕ → ℝ) (U : Matrix ι ι ℝ) (k : ℕ) (a : ι) :
    (pderiv a (FP dd U 1 k)).totalDegree ≤ k - 1 := by
  have h := alg.dv_hom (Pi.single a 1) k _ ((l2S0 ι).FP_hom dd U 1 k)
  rw [alg.dv_single] at h
  by_cases h0 : pderiv a (FP dd U 1 k) = 0
  · rw [h0, totalDegree_zero]; exact Nat.zero_le _
  · rw [h.totalDegree h0]

set_option maxHeartbeats 1600000 in
theorem specXiT : SpecXiT ι J V := by
  intro Y ρ Smax gb β gam ω1 ψ1 ch la lam2 nk t A dd U k hB hU hvt hgam hβ hgam0 hgb0 hω1 hW hψ0 hψ
    hch hla ht hl1 hl2 hnk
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
  have ht1 : 1 ≤ t := ht.le
  have hcg0 : 0 ≤ cg := by
    have : 0 ≤ β * k := mul_nonneg hβ (Nat.cast_nonneg k)
    have : 0 ≤ 1 + 1 / la := by positivity
    positivity
  have hcn0 : 0 ≤ cn := by positivity
  have hL : 1 ≤ 1 + la := by linarith
  refine ⟨XiT ρ Smax gb A t p cg cn la lam2, ⟨fun d => (tame_XiT ρ Smax gb A t p cg cn la lam2 d).meas,
    fun s j b _ => int_acc (tame_XiT ρ Smax gb A t p cg cn la lam2 _) s j, ?_⟩, ?_, ?_, ?_⟩
  · intro s j b hd
    set d := s.1
    set F := frees d
    set m' := (F.erase j).card
    have hj : j ∈ F := mem_frees.2 hd
    have hm : F.card = m' + 1 := (Finset.card_erase_add_one hj).symm
    have hfa : ∀ z, frees (accU Y s j b z).1 = F.erase j := fun z => frees_upd d j (b, true)
    have hfr : frees (rejU s j b).1 = F.erase j := frees_upd d j (b, false)
    set P' := lam2 ^ m'
    set L' := (1 + la) ^ m'
    have eacc : ∀ z, XiT ρ Smax gb A t p cg cn la lam2 (accU Y s j b z) = L' * (E2 ρ Smax gb A p (accU Y s j b z) +
        P' * (cg * ∑ j' ∈ F.erase j, Phi ρ Smax gb A t (pderiv (Y.rep j') p) (accU Y s j b z) +
          m' * (cn * Phi ρ Smax gb A t p (accU Y s j b z)))) := fun z => by
      unfold XiT; rw [hfa z]
    have erej : XiT ρ Smax gb A t p cg cn la lam2 (rejU s j b) = L' * (E2 ρ Smax gb A p (rejU s j b) +
        P' * (cg * ∑ j' ∈ F.erase j, Phi ρ Smax gb A t (pderiv (Y.rep j') p) (rejU s j b) +
          m' * (cn * Phi ρ Smax gb A t p (rejU s j b)))) := by
      unfold XiT; rw [hfr]
    have eXi : XiT ρ Smax gb A t p cg cn la lam2 s = L' * (1 + la) * (E2 ρ Smax gb A p s + P' * lam2 *
        (cg * (Phi ρ Smax gb A t (pderiv (Y.rep j) p) s +
          ∑ j' ∈ F.erase j, Phi ρ Smax gb A t (pderiv (Y.rep j') p) s) +
          (m' + 1) * (cn * Phi ρ Smax gb A t p s))) := by
      unfold XiT
      rw [show frees s.1 = F from rfl, hm, ← Finset.add_sum_erase F _ hj, pow_succ, pow_succ]
      push_cast; ring
    set d' := Function.update d j (some (b, true))
    have iE : Integrable (fun z => E2 ρ Smax gb A p (accU Y s j b z)) (γ ι) :=
      int_acc (Φ := fun y => E2 ρ Smax gb A p ((d', y) : St ι J V))
        ((tame_E2f ρ Smax gb A p d').mgT (Unt Y d')) s j
    have iN : ∀ r : MP ι, Integrable (fun z => Phi ρ Smax gb A t r (accU Y s j b z)) (γ ι) :=
      fun r => int_acc (Φ := fun y => Phi ρ Smax gb A t r ((d', y) : St ι J V))
        (tame_Phi ρ Smax gb A t r d') s j
    have iint : ∫ z, XiT ρ Smax gb A t p cg cn la lam2 (accU Y s j b z) ∂(γ ι) =
        L' * (∫ z, E2 ρ Smax gb A p (accU Y s j b z) ∂(γ ι) +
          P' * (cg * ∑ j' ∈ F.erase j, ∫ z, Phi ρ Smax gb A t (pderiv (Y.rep j') p) (accU Y s j b z) ∂(γ ι) +
            m' * (cn * ∫ z, Phi ρ Smax gb A t p (accU Y s j b z) ∂(γ ι)))) := by
      have iA : Integrable (fun z => cg * ∑ j' ∈ F.erase j,
          Phi ρ Smax gb A t (pderiv (Y.rep j') p) (accU Y s j b z)) (γ ι) :=
        (integrable_finsetSum _ fun j' _ => iN _).const_mul cg
      have iB : Integrable (fun z => (m' : ℝ) * (cn * Phi ρ Smax gb A t p (accU Y s j b z))) (γ ι) :=
        ((iN p).const_mul cn).const_mul _
      have iAB : Integrable (fun z => P' * (cg * ∑ j' ∈ F.erase j,
          Phi ρ Smax gb A t (pderiv (Y.rep j') p) (accU Y s j b z) +
          (m' : ℝ) * (cn * Phi ρ Smax gb A t p (accU Y s j b z)))) (γ ι) := (iA.add iB).const_mul P'
      calc ∫ z, XiT ρ Smax gb A t p cg cn la lam2 (accU Y s j b z) ∂(γ ι)
          = ∫ z, L' * (E2 ρ Smax gb A p (accU Y s j b z) + P' * (cg * ∑ j' ∈ F.erase j,
            Phi ρ Smax gb A t (pderiv (Y.rep j') p) (accU Y s j b z) +
            (m' : ℝ) * (cn * Phi ρ Smax gb A t p (accU Y s j b z)))) ∂(γ ι) := by
            congr 1; funext z; exact eacc z
        _ = L' * ∫ z, (E2 ρ Smax gb A p (accU Y s j b z) + P' * (cg * ∑ j' ∈ F.erase j,
            Phi ρ Smax gb A t (pderiv (Y.rep j') p) (accU Y s j b z) +
            (m' : ℝ) * (cn * Phi ρ Smax gb A t p (accU Y s j b z)))) ∂(γ ι) := integral_const_mul _ _
        _ = L' * (∫ z, E2 ρ Smax gb A p (accU Y s j b z) ∂(γ ι) + ∫ z, P' * (cg * ∑ j' ∈ F.erase j,
            Phi ρ Smax gb A t (pderiv (Y.rep j') p) (accU Y s j b z) +
            (m' : ℝ) * (cn * Phi ρ Smax gb A t p (accU Y s j b z))) ∂(γ ι)) := by
            rw [integral_add iE iAB]
        _ = _ := by
            rw [integral_const_mul, integral_add iA iB, integral_const_mul, integral_const_mul,
              integral_const_mul, integral_finsetSum _ fun j' _ => iN _]
    have bE0 : A.g j b * ∫ z, E2 ρ Smax gb A p (accU Y s j b z) ∂(γ ι) +
        (1 - A.g j b) * E2 ρ Smax gb A p (rejU s j b) ≤
        (1 + la) * E2 ρ Smax gb A p s + cg * NP ρ Smax gb A 1 (wick (pderiv (Y.rep j) p)) s +
          cn * NP ρ Smax gb A 1 (wick p) s := step_E2 dd hU k hvt hgam hgam0 hg0 hgb hg1 hψ0 hψ hch hla s hd b
    have bE : A.g j b * ∫ z, E2 ρ Smax gb A p (accU Y s j b z) ∂(γ ι) +
        (1 - A.g j b) * E2 ρ Smax gb A p (rejU s j b) ≤
        (1 + la) * E2 ρ Smax gb A p s + cg * Phi ρ Smax gb A t (pderiv (Y.rep j) p) s +
          cn * Phi ρ Smax gb A t p s := by
      refine bE0.trans ?_
      have a1 := NP_le_Phi ρ Smax gb A ht1 (pderiv (Y.rep j) p) s
      have a2 := NP_le_Phi ρ Smax gb A ht1 p s
      have : cg * NP ρ Smax gb A 1 (wick (pderiv (Y.rep j) p)) s ≤ cg * Phi ρ Smax gb A t (pderiv (Y.rep j) p) s :=
        mul_le_mul_of_nonneg_left a1 hcg0
      have : cn * NP ρ Smax gb A 1 (wick p) s ≤ cn * Phi ρ Smax gb A t p s := mul_le_mul_of_nonneg_left a2 hcn0
      linarith
    have bN0 := Phi_step ht hvt hg0 hgb hg1 hω0 hW hl1 hl2 s hd b p
    have bN : ∀ j' ∈ F.erase j, A.g j b * ∫ z, Phi ρ Smax gb A t (pderiv (Y.rep j') p) (accU Y s j b z) ∂(γ ι) +
        (1 - A.g j b) * Phi ρ Smax gb A t (pderiv (Y.rep j') p) (rejU s j b) ≤
        lam2 * Phi ρ Smax gb A t (pderiv (Y.rep j') p) s := fun j' _ =>
      Phi_step ht hvt hg0 hgb hg1 hω0 hW hl1 hl2 s hd b _
    unfold Estep
    rw [iint, erej, eXi]
    have hsum : A.g j b * (∑ j' ∈ F.erase j, ∫ z, Phi ρ Smax gb A t (pderiv (Y.rep j') p) (accU Y s j b z) ∂(γ ι)) +
        (1 - A.g j b) * ∑ j' ∈ F.erase j, Phi ρ Smax gb A t (pderiv (Y.rep j') p) (rejU s j b) ≤
        lam2 * ∑ j' ∈ F.erase j, Phi ρ Smax gb A t (pderiv (Y.rep j') p) s := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum bN
    exact assemble (pow_nonneg (by linarith) _) (one_le_pow₀ hlam0) hlam0 hla.le hcg0 hcn0 (Nat.cast_nonneg _)
      (Phi_nonneg _ _ _ _ _ _ _) (Phi_nonneg _ _ _ _ _ _ _)
      (Finset.sum_nonneg fun j' _ => Phi_nonneg _ _ _ _ _ _ _) bE hsum bN0
  · intro s
    unfold XiT
    have hE := E2_nonneg ρ Smax gb A p s
    have hSum : 0 ≤ ∑ j' ∈ frees s.1, Phi ρ Smax gb A t (pderiv (Y.rep j') p) s :=
      Finset.sum_nonneg fun _ _ => Phi_nonneg _ _ _ _ _ _ _
    have hN := Phi_nonneg ρ Smax gb A t p s
    have hl : 0 ≤ lam2 := by linarith
    exact mul_nonneg (pow_nonneg (by linarith) _) (add_nonneg hE (mul_nonneg (pow_nonneg hl _)
      (add_nonneg (mul_nonneg hcg0 hSum) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hcn0 hN)))))
  · intro s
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
    unfold XiT
    have h2 : 0 ≤ lam2 ^ (frees s.1).card *
        (cg * ∑ j' ∈ frees s.1, Phi ρ Smax gb A t (pderiv (Y.rep j') p) s +
          (frees s.1).card * (cn * Phi ρ Smax gb A t p s)) := by
      have hSum : 0 ≤ ∑ j' ∈ frees s.1, Phi ρ Smax gb A t (pderiv (Y.rep j') p) s :=
        Finset.sum_nonneg fun _ _ => Phi_nonneg _ _ _ _ _ _ _
      have hN := Phi_nonneg ρ Smax gb A t p s
      have hl : 0 ≤ lam2 := by linarith
      exact mul_nonneg (pow_nonneg hl _)
        (add_nonneg (mul_nonneg hcg0 hSum) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hcn0 hN)))
    have h3 : 1 ≤ (1 + la) ^ (frees s.1).card := one_le_pow₀ hL
    have h4 := E2_nonneg ρ Smax gb A p s
    exact (le_add_of_nonneg_right h2).trans (le_mul_of_one_le_left (add_nonneg h4 h2) h3)
  · unfold XiT
    rw [frees_init, E2_init, card_univ]
    have hgr : ∀ a : ι, fis (pderiv a p) (pderiv a p) = (k / Fintype.card ι) * fis p p := by
      intro a
      have := (l6S0 ι).grad dd U k (Pi.single a 1) hU
      rw [alg.dv_single] at this
      rw [this]
      have : sqn (Pi.single a (1 : ℝ) : ι → ℝ) = 1 := by
        unfold sqn; rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]; simp
      rw [this, one_mul]
    have hpp : fis p p ≤ nk ^ 2 := by rw [← int_sq_wick]; exact hnk
    have hpp0 : 0 ≤ fis p p := alg.nonneg p
    have hP1 : ∀ j : J, Phi ρ Smax gb A t (pderiv (Y.rep j) p) (init ι J V) ≤ t ^ (k - 1) * ((k / Fintype.card ι) * fis p p) :=
      fun j => (Phi_init ρ Smax gb A ht1 (totalDegree_pderiv_FP' dd U k _)).trans (le_of_eq (by rw [hgr]))
    have hP0 : Phi ρ Smax gb A t p (init ι J V) ≤ t ^ k * fis p p :=
      Phi_init ρ Smax gb A ht1 (totalDegree_FP dd U k)
    have hl : 0 ≤ lam2 := by linarith
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset J)) => hP1 j
    rw [Finset.sum_const, card_univ, nsmul_eq_mul] at hsum
    unfold xiSqT
    have hk0 : (0 : ℝ) ≤ k / Fintype.card ι := by positivity
    have htk : 0 ≤ t ^ (k - 1) := pow_nonneg (by linarith) _
    have htk' : 0 ≤ t ^ k := pow_nonneg (by linarith) _
    calc (1 + la) ^ Fintype.card J * (0 + lam2 ^ Fintype.card J *
          (cg * ∑ j' : J, Phi ρ Smax gb A t (pderiv (Y.rep j') p) (init ι J V) +
            (Fintype.card J : ℝ) * (cn * Phi ρ Smax gb A t p (init ι J V))))
        ≤ (1 + la) ^ Fintype.card J * (0 + lam2 ^ Fintype.card J *
          (cg * ((Fintype.card J : ℝ) * (t ^ (k - 1) * ((k / Fintype.card ι) * fis p p))) +
            (Fintype.card J : ℝ) * (cn * (t ^ k * fis p p)))) := by gcongr
      _ = (1 + la) ^ Fintype.card J * lam2 ^ Fintype.card J * (Fintype.card J : ℝ) *
          (cg * (k / Fintype.card ι) * t ^ (k - 1) + cn * t ^ k) * fis p p := by ring
      _ ≤ (1 + la) ^ Fintype.card J * lam2 ^ Fintype.card J * (Fintype.card J : ℝ) *
          (cg * (k / Fintype.card ι) * t ^ (k - 1) + cn * t ^ k) * nk ^ 2 := by
          refine mul_le_mul_of_nonneg_left hpp ?_
          positivity
      _ = _ := by rw [hcg, hcn]

end MoulinTracked.Proof.Chaos.Ph2Hol
