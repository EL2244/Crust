import MoulinTracked.Proof.Gradient.C
import MoulinTracked.Proof.Signs.XiA

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat ENNReal NNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Chaos.Ph2Hol

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.XiP Moulin.Proof.Renyi.Ad.XiG
open Moulin.Proof.Renyi.Ad.TameP Moulin.Proof.Renyi.Ad.MgP Moulin.Proof.Renyi.Ad.Upd Moulin.Proof.Renyi.Ad.PrimP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
variable {Y : Layout ι J}

noncomputable def xiSqGT (n k : ℕ) (β vb2 gb gam ψ1 ch la lam2 nd2 nk2 t : ℝ) : ℝ :=
  (1 + la) ^ n * lam2 ^ n *
    (vb2 * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) * nd2 * t ^ (k - 1) +
      n * ((1 + 1 / la) * 17 * ψ1 ^ 2) * nk2 * t ^ k)

noncomputable def SNT (ρ Smax gb : ℝ) (A : Acts Y V) (t : ℝ) (p : MP ι) (j' : J) (s : St ι J V) : ℝ :=
  ∑ i ∈ Y.I j', Phi ρ Smax gb A t (pderiv i p) s

lemma SNT_nonneg (ρ Smax gb : ℝ) (A : Acts Y V) (t : ℝ) (p : MP ι) (j' : J) (s : St ι J V) :
    0 ≤ SNT ρ Smax gb A t p j' s := Finset.sum_nonneg fun _ _ => Phi_nonneg _ _ _ _ _ _ _

lemma tame_SNT (ρ Smax gb : ℝ) (A : Acts Y V) (t : ℝ) (p : MP ι) (j' : J) (d : Dst J V) :
    Tame fun y => SNT ρ Smax gb A t p j' ((d, y) : St ι J V) :=
  Tame.sum _ fun _ _ => tame_Phi ρ Smax gb A t _ d

noncomputable def XiPotT (ρ Smax gb : ℝ) (A : Acts Y V) (t : ℝ) (p : MP ι) (cg cn la lam2 : ℝ) (s : St ι J V) : ℝ :=
  (1 + la) ^ (frees s.1).card * (E2 ρ Smax gb A p s + lam2 ^ (frees s.1).card *
    (cg * ∑ j' ∈ frees s.1, SNT ρ Smax gb A t p j' s +
      (frees s.1).card * (cn * Phi ρ Smax gb A t p s)))

lemma tame_XiPotT (ρ Smax gb : ℝ) (A : Acts Y V) (t : ℝ) (p : MP ι) (cg cn la lam2 : ℝ) (d : Dst J V) :
    Tame fun y => XiPotT ρ Smax gb A t p cg cn la lam2 ((d, y) : St ι J V) := by
  have h1 : Tame fun y => E2 ρ Smax gb A p ((d, y) : St ι J V) := (tame_E2f ρ Smax gb A p d).mgT (Unt Y d)
  have h2 : Tame fun y => ∑ j' ∈ frees d, SNT ρ Smax gb A t p j' ((d, y) : St ι J V) :=
    Tame.sum _ fun j' _ => tame_SNT ρ Smax gb A t p j' d
  have h3 : Tame fun y => Phi ρ Smax gb A t p ((d, y) : St ι J V) := tame_Phi ρ Smax gb A t p d
  exact (h1.add (((h2.const_mul cg).add ((h3.const_mul cn).const_mul ((frees d).card : ℝ))).const_mul
    (lam2 ^ (frees d).card))).const_mul ((1 + la) ^ (frees d).card)

set_option maxHeartbeats 1600000 in
theorem specXiGT_hom {ρ Smax gb β vb2 gam ω1 ψ1 ch la lam2 nk2 t : ℝ} {A : Acts Y V}
    {p : MP ι} {k : ℕ} (hB : Base ρ Smax gb A) (hph : p.IsHomogeneous k) (hpe : AllEv univ p)
    (hvt : ∀ j b, Moulin.Proof.Renyi.sq (A.vt ρ j b) ≤ β) (hvb : ∀ j b i, A.vt ρ j b i ^ 2 ≤ vb2)
    (hgam : ∀ j b, A.g j b / (1 - A.g j b) ≤ gam) (hβ : 0 ≤ β) (hvb0 : 0 ≤ vb2) (hgam0 : 0 ≤ gam)
    (hgb0 : 0 ≤ gb) (hω1 : 1 ≤ ω1) (hW : ∀ j b, ∫ y, W1 ρ Smax gb A j b y ^ 2 ∂(γ ι) ≤ ω1 ^ 2)
    (hψ0 : 0 ≤ ψ1) (hψ : ∀ j b, ∫ y, (gb * psi1 Smax (A.vt ρ j b) y / (1 - A.g j b)) ^ 2 ∂(γ ι) ≤ ψ1 ^ 2)
    (hch : Real.cosh √(β * k) ≤ ch) (hla : 0 < la) (ht : 1 < t) (hl1 : ω1 ^ 2 ≤ lam2)
    (hl2 : gb * Real.exp (β / (t - 1)) + (1 - gb) * ω1 ^ 2 ≤ lam2)
    (hnk : ∫ y, wick p y ^ 2 ∂(γ ι) ≤ nk2) :
    Pot A (fun s => (PP ρ Smax gb A (wick p) s - QQ Y (wick p) s) ^ 2)
      (xiSqGT (Fintype.card J) k β vb2 gb gam ψ1 ch la lam2 (k * nk2) nk2 t) := by
  have hnk' : fis p p ≤ nk2 := by rw [← int_sq_wick]; exact hnk
  have hpd : p.totalDegree ≤ k := by
    by_cases h0 : p = 0
    · rw [h0, totalDegree_zero]; exact Nat.zero_le _
    · exact (hph.totalDegree h0).le
  have hpd' : ∀ i, (pderiv i p).totalDegree ≤ k - 1 := fun i => by
    have h := alg.dv_hom (Pi.single i 1) k _ hph
    rw [alg.dv_single] at h
    by_cases h0 : pderiv i p = 0
    · rw [h0, totalDegree_zero]; exact Nat.zero_le _
    · rw [h.totalDegree h0]
  have hnd : ∑ i, fis (pderiv i p) (pderiv i p) ≤ k * nk2 := by
    rw [← alg.euler k p p hph]; exact mul_le_mul_of_nonneg_left hnk' (Nat.cast_nonneg k)
  set cg := vb2 * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) with hcg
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
  refine ⟨XiPotT ρ Smax gb A t p cg cn la lam2, ⟨fun d => (tame_XiPotT ρ Smax gb A t p cg cn la lam2 d).meas,
    fun s j b _ => int_acc (tame_XiPotT ρ Smax gb A t p cg cn la lam2 _) s j, ?_⟩, ?_, ?_, ?_⟩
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
    have eacc : ∀ z, XiPotT ρ Smax gb A t p cg cn la lam2 (accU Y s j b z) = L' * (E2 ρ Smax gb A p (accU Y s j b z) +
        P' * (cg * ∑ j' ∈ F.erase j, SNT ρ Smax gb A t p j' (accU Y s j b z) +
          m' * (cn * Phi ρ Smax gb A t p (accU Y s j b z)))) := fun z => by
      unfold XiPotT; rw [hfa z]
    have erej : XiPotT ρ Smax gb A t p cg cn la lam2 (rejU s j b) = L' * (E2 ρ Smax gb A p (rejU s j b) +
        P' * (cg * ∑ j' ∈ F.erase j, SNT ρ Smax gb A t p j' (rejU s j b) +
          m' * (cn * Phi ρ Smax gb A t p (rejU s j b)))) := by
      unfold XiPotT; rw [hfr]
    have eXi : XiPotT ρ Smax gb A t p cg cn la lam2 s = L' * (1 + la) * (E2 ρ Smax gb A p s + P' * lam2 *
        (cg * (SNT ρ Smax gb A t p j s + ∑ j' ∈ F.erase j, SNT ρ Smax gb A t p j' s) +
          (m' + 1) * (cn * Phi ρ Smax gb A t p s))) := by
      unfold XiPotT
      rw [show frees s.1 = F from rfl, hm, ← Finset.add_sum_erase F _ hj, pow_succ, pow_succ]
      push_cast; ring
    set d' := Function.update d j (some (b, true))
    have iE : Integrable (fun z => E2 ρ Smax gb A p (accU Y s j b z)) (γ ι) :=
      int_acc (Φ := fun y => E2 ρ Smax gb A p ((d', y) : St ι J V))
        ((tame_E2f ρ Smax gb A p d').mgT (Unt Y d')) s j
    have iN : ∀ r : MP ι, Integrable (fun z => Phi ρ Smax gb A t r (accU Y s j b z)) (γ ι) :=
      fun r => int_acc (Φ := fun y => Phi ρ Smax gb A t r ((d', y) : St ι J V))
        (tame_Phi ρ Smax gb A t r d') s j
    have iS : ∀ j', Integrable (fun z => SNT ρ Smax gb A t p j' (accU Y s j b z)) (γ ι) :=
      fun j' => int_acc (Φ := fun y => SNT ρ Smax gb A t p j' ((d', y) : St ι J V))
        (tame_SNT ρ Smax gb A t p j' d') s j
    have iint : ∫ z, XiPotT ρ Smax gb A t p cg cn la lam2 (accU Y s j b z) ∂(γ ι) =
        L' * (∫ z, E2 ρ Smax gb A p (accU Y s j b z) ∂(γ ι) +
          P' * (cg * ∑ j' ∈ F.erase j, ∫ z, SNT ρ Smax gb A t p j' (accU Y s j b z) ∂(γ ι) +
            m' * (cn * ∫ z, Phi ρ Smax gb A t p (accU Y s j b z) ∂(γ ι)))) := by
      have iA : Integrable (fun z => cg * ∑ j' ∈ F.erase j, SNT ρ Smax gb A t p j' (accU Y s j b z)) (γ ι) :=
        (integrable_finsetSum _ fun j' _ => iS j').const_mul cg
      have iB : Integrable (fun z => (m' : ℝ) * (cn * Phi ρ Smax gb A t p (accU Y s j b z))) (γ ι) :=
        ((iN p).const_mul cn).const_mul _
      have iAB : Integrable (fun z => P' * (cg * ∑ j' ∈ F.erase j, SNT ρ Smax gb A t p j' (accU Y s j b z) +
          (m' : ℝ) * (cn * Phi ρ Smax gb A t p (accU Y s j b z)))) (γ ι) := (iA.add iB).const_mul P'
      calc ∫ z, XiPotT ρ Smax gb A t p cg cn la lam2 (accU Y s j b z) ∂(γ ι)
          = ∫ z, L' * (E2 ρ Smax gb A p (accU Y s j b z) + P' * (cg * ∑ j' ∈ F.erase j,
            SNT ρ Smax gb A t p j' (accU Y s j b z) +
            (m' : ℝ) * (cn * Phi ρ Smax gb A t p (accU Y s j b z)))) ∂(γ ι) := by
            congr 1; funext z; exact eacc z
        _ = L' * ∫ z, (E2 ρ Smax gb A p (accU Y s j b z) + P' * (cg * ∑ j' ∈ F.erase j,
            SNT ρ Smax gb A t p j' (accU Y s j b z) +
            (m' : ℝ) * (cn * Phi ρ Smax gb A t p (accU Y s j b z)))) ∂(γ ι) := integral_const_mul _ _
        _ = L' * (∫ z, E2 ρ Smax gb A p (accU Y s j b z) ∂(γ ι) + ∫ z, P' * (cg * ∑ j' ∈ F.erase j,
            SNT ρ Smax gb A t p j' (accU Y s j b z) +
            (m' : ℝ) * (cn * Phi ρ Smax gb A t p (accU Y s j b z))) ∂(γ ι)) := by
            rw [integral_add iE iAB]
        _ = _ := by
            rw [integral_const_mul, integral_add iA iB, integral_const_mul, integral_const_mul,
              integral_const_mul, integral_finsetSum _ fun j' _ => iS j']
    have bE0 : A.g j b * ∫ z, E2 ρ Smax gb A p (accU Y s j b z) ∂(γ ι) +
        (1 - A.g j b) * E2 ρ Smax gb A p (rejU s j b) ≤
        (1 + la) * E2 ρ Smax gb A p s + cg * ∑ i ∈ Y.I j, NP ρ Smax gb A 1 (wick (pderiv i p)) s +
          cn * NP ρ Smax gb A 1 (wick p) s :=
      step_E2G hpd hpe hvt hvb hgam hgam0 hg0 hgb hg1 hψ0 hψ hch hla s hd b
    have bE : A.g j b * ∫ z, E2 ρ Smax gb A p (accU Y s j b z) ∂(γ ι) +
        (1 - A.g j b) * E2 ρ Smax gb A p (rejU s j b) ≤
        (1 + la) * E2 ρ Smax gb A p s + cg * SNT ρ Smax gb A t p j s + cn * Phi ρ Smax gb A t p s := by
      refine bE0.trans ?_
      have a1 : ∑ i ∈ Y.I j, NP ρ Smax gb A 1 (wick (pderiv i p)) s ≤ SNT ρ Smax gb A t p j s :=
        Finset.sum_le_sum fun i _ => NP_le_Phi ρ Smax gb A ht1 _ s
      have a2 := NP_le_Phi ρ Smax gb A ht1 p s
      have : cg * ∑ i ∈ Y.I j, NP ρ Smax gb A 1 (wick (pderiv i p)) s ≤ cg * SNT ρ Smax gb A t p j s :=
        mul_le_mul_of_nonneg_left a1 hcg0
      have : cn * NP ρ Smax gb A 1 (wick p) s ≤ cn * Phi ρ Smax gb A t p s := mul_le_mul_of_nonneg_left a2 hcn0
      linarith
    have bN0 := Phi_step ht hvt hg0 hgb hg1 hω0 hW hl1 hl2 s hd b p
    have bN : ∀ j' ∈ F.erase j, A.g j b * ∫ z, SNT ρ Smax gb A t p j' (accU Y s j b z) ∂(γ ι) +
        (1 - A.g j b) * SNT ρ Smax gb A t p j' (rejU s j b) ≤ lam2 * SNT ρ Smax gb A t p j' s := by
      intro j' _
      unfold SNT
      rw [integral_finsetSum _ fun i _ => iN _, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => Phi_step ht hvt hg0 hgb hg1 hω0 hW hl1 hl2 s hd b _
    unfold Estep
    rw [iint, erej, eXi]
    have hsum : A.g j b * (∑ j' ∈ F.erase j, ∫ z, SNT ρ Smax gb A t p j' (accU Y s j b z) ∂(γ ι)) +
        (1 - A.g j b) * ∑ j' ∈ F.erase j, SNT ρ Smax gb A t p j' (rejU s j b) ≤
        lam2 * ∑ j' ∈ F.erase j, SNT ρ Smax gb A t p j' s := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum bN
    exact assemble (pow_nonneg (by linarith) _) (one_le_pow₀ hlam0) hlam0 hla.le hcg0 hcn0 (Nat.cast_nonneg _)
      (SNT_nonneg _ _ _ _ _ _ _ _) (Phi_nonneg _ _ _ _ _ _ _)
      (Finset.sum_nonneg fun j' _ => SNT_nonneg _ _ _ _ _ _ _ _) bE hsum bN0
  · intro s
    unfold XiPotT
    have hE := E2_nonneg ρ Smax gb A p s
    have hSum : 0 ≤ ∑ j' ∈ frees s.1, SNT ρ Smax gb A t p j' s :=
      Finset.sum_nonneg fun _ _ => SNT_nonneg _ _ _ _ _ _ _ _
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
    unfold XiPotT
    have h2 : 0 ≤ lam2 ^ (frees s.1).card *
        (cg * ∑ j' ∈ frees s.1, SNT ρ Smax gb A t p j' s +
          (frees s.1).card * (cn * Phi ρ Smax gb A t p s)) := by
      have hSum : 0 ≤ ∑ j' ∈ frees s.1, SNT ρ Smax gb A t p j' s :=
        Finset.sum_nonneg fun _ _ => SNT_nonneg _ _ _ _ _ _ _ _
      have hN := Phi_nonneg ρ Smax gb A t p s
      have hl : 0 ≤ lam2 := by linarith
      exact mul_nonneg (pow_nonneg hl _)
        (add_nonneg (mul_nonneg hcg0 hSum) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hcn0 hN)))
    have h3 : 1 ≤ (1 + la) ^ (frees s.1).card := one_le_pow₀ hL
    have h4 := E2_nonneg ρ Smax gb A p s
    exact (le_add_of_nonneg_right h2).trans (le_mul_of_one_le_left (add_nonneg h4 h2) h3)
  · unfold XiPotT
    rw [frees_init, E2_init, card_univ]
    have hS : ∑ j' : J, SNT ρ Smax gb A t p j' (init ι J V) ≤ t ^ (k - 1) * (k * nk2) := by
      unfold SNT
      rw [← Finset.sum_biUnion (s := (univ : Finset J)) (t := Y.I)
        (f := fun i => Phi ρ Smax gb A t (pderiv i p) (init ι J V)) (fun j1 _ j2 _ h => Y.disj j1 j2 h)]
      calc ∑ i ∈ univ.biUnion Y.I, Phi ρ Smax gb A t (pderiv i p) (init ι J V)
          ≤ ∑ i : ι, Phi ρ Smax gb A t (pderiv i p) (init ι J V) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => Phi_nonneg _ _ _ _ _ _ _
        _ ≤ ∑ i : ι, t ^ (k - 1) * fis (pderiv i p) (pderiv i p) :=
            Finset.sum_le_sum fun i _ => Phi_init ρ Smax gb A ht1 (hpd' i)
        _ ≤ t ^ (k - 1) * (k * nk2) := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hnd (pow_nonneg (by linarith) _)
    have hP0 : Phi ρ Smax gb A t p (init ι J V) ≤ t ^ k * nk2 :=
      (Phi_init ρ Smax gb A ht1 hpd).trans (mul_le_mul_of_nonneg_left hnk' (pow_nonneg (by linarith) _))
    have hl : 0 ≤ lam2 := by linarith
    unfold xiSqGT
    have hpos : 0 ≤ (1 + la) ^ Fintype.card J * lam2 ^ Fintype.card J := by positivity
    have e0 : (1 + la) ^ Fintype.card J * (0 + lam2 ^ Fintype.card J *
        (cg * ∑ j' : J, SNT ρ Smax gb A t p j' (init ι J V) +
          (Fintype.card J : ℝ) * (cn * Phi ρ Smax gb A t p (init ι J V)))) =
        (1 + la) ^ Fintype.card J * lam2 ^ Fintype.card J *
          (cg * ∑ j' : J, SNT ρ Smax gb A t p j' (init ι J V) +
            (Fintype.card J : ℝ) * cn * Phi ρ Smax gb A t p (init ι J V)) := by ring
    rw [e0]
    refine mul_le_mul_of_nonneg_left ?_ hpos
    have a1 := mul_le_mul_of_nonneg_left hS hcg0
    have a2 := mul_le_mul_of_nonneg_left hP0 (by positivity : (0 : ℝ) ≤ (Fintype.card J : ℝ) * cn)
    have e1 : cg * (t ^ (k - 1) * (k * nk2)) = vb2 * ch ^ 2 * (gb + (1 + 1 / la) * (17 / 16) * gam * (β * k) / 4) *
        (k * nk2) * t ^ (k - 1) := by rw [hcg]; ring
    have e2 : (Fintype.card J : ℝ) * cn * (t ^ k * nk2) =
        (Fintype.card J : ℝ) * ((1 + 1 / la) * 17 * ψ1 ^ 2) * nk2 * t ^ k := by rw [hcn]; ring
    linarith

end MoulinTracked.Proof.Chaos.Ph2Hol
