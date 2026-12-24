import Rime.Proof.Figures.CheckStep
import Rime.Proof.Figures.Plan
import Rime.Proof.Lemmas.Gaussian.RsdEnThm3
import Rime.Proof.Lemmas.Hybrids.CT2
open Common Rime.Lemmas.Energy Rime.Lemmas.SampleInBall
set_option maxRecDepth 8000
namespace Rime.Constants
open Finset Shared.Games Rime.Lemmas.Hybrids.C Rime.Lemmas.Energy
open Common.Smoothing (rmul nega)
open Rime.Lemmas.SampleInBall (ball mem_ball)

theorem scale_part {n : ℕ} (c : Challenge) (v : Vec n ℤ) (l : Fin n) (k : Fin 256) :
    scale c v (finProdFinEquiv (l, k)) = rmul c (part v l) k := by
  have h := finProdFinEquiv.symm_apply_apply (l, k)
  rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  simp only [scale, ringMul, h.1, h.2, rmul, nega, Matrix.mulVec, dotProduct, part, Int.cast_id]
theorem sum_scale_sq {n : ℕ} (c : Challenge) (v : Vec n ℤ) : ∑ i, scale c v i ^ 2 = ∑ l, ∑ k, rmul c (part v l) k ^ 2 := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [scale_part]
def kp (nb nom lam : ℕ) (off : ℤ) : KP := ⟨5, 6, 1, 2, nb, nom, lam, off, s65, CUTf⟩
variable {nb nom lam : ℕ} {off : ℤ} {N : Pair}
theorem energy_Qint (c : Challenge) : Rime.energy c N = Qint (kp nb nom lam off) (part N.1) (part N.2) c := by
  simp only [Rime.energy, Qint, kp, sum_scale_sq, one_mul]; rfl
theorem energy_Qw (c : Challenge) : (Rime.energy c N : ℝ) = Qw (part N.1) (part N.2) c := by
  simp only [Rime.energy, sum_scale_sq, Qw, dotProduct]
  push_cast
  simp only [cast_rmul, sq]; rfl
theorem energy_nonneg (c : Challenge) : 0 ≤ Rime.energy c N := by unfold Rime.energy; positivity
theorem gW_getD (j : Fin 128) :
    (gW (kp nb nom lam off) (part N.1) (part N.2)).getD j 0 = gram N (j.castLE (by decide)) := by
  rw [gW, getD_fin]
  simp only [kp, gram, times_eq, conj_eq, one_mul]; rfl
theorem gW_gArr : gW (kp nb nom lam off) (part N.1) (part N.2) = gArr (part N.1) (part N.2) := by
  simp only [gW, gArr, kp, one_mul]; rfl
theorem library_check (h : Rime.keyCheck nb nom lam off N) :
    Lemmas.Energy.keyCheck (kp nb nom lam off) (part N.1) (part N.2) := by
  simp only [Rime.keyCheck, spread, Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨hr, ⟨h1, h2⟩, h3⟩ := h
  set g := gW (kp nb nom lam off) (part N.1) (part N.2) with hg
  set un : Vector ℤ 128 := .ofFn fun m => gram N (m.castLE (by decide)) * (2 ^ 88 / nom) / 2 ^ 48 with hun
  have hU : ∀ m : Fin 128, un[m] = UZ (2 ^ 88 / nom) g m := fun m => by
    simp only [hun, Fin.getElem_fin, Vector.getElem_ofFn, UZ, shr, hg, gW_getD]
  have hU0 : un[0] = UZ (2 ^ 88 / nom) g 0 := hU 0
  have hl := logMgf_eq (.ofFn fun m => lam * un[m] / 2 ^ 10)
    (Array.ofFn (n := 128) fun j => shr (lam * UZ (2 ^ 88 / nom) g j) 10) fun m _ => by
      rw [getD_fin, ← hU]; simp only [Fin.getElem_fin, Vector.getElem_ofFn, shr]
  rw [hl] at h1 h2
  simp only [hU, hU0] at h2 h3
  refine ⟨⟨fun l k => hr.1 _, fun l k => hr.2 _⟩, h1, h2, ?_⟩
  exact h3
theorem logMgfW_eq (a : Array ℤ) : logMgfW 49 CUTf a = Lemmas.Hybrids.C.logMgf CUTf a := rfl
theorem passes_of_parts (g : Array ℤ) (nom lam off : ℤ)
    (h1 : (logMgfW 49 CUTf (Array.ofFn (n := 128) fun j => shr (lam * UZ (2 ^ 88 / nom) g j) 10)).2 = true)
    (h2 : off + lam * meanZ 49 (2 ^ 88 / nom) g +
      (logMgfW 49 CUTf (Array.ofFn (n := 128) fun j => shr (lam * UZ (2 ^ 88 / nom) g j) 10)).1 ≤ 0)
    (h0 : 0 ≤ 4 * ONE - meanZ 49 (2 ^ 88 / nom) g)
    (h3 : shr (2 * 112896 * offZ (2 ^ 88 / nom) g) 20 <
      (4 * ONE - meanZ 49 (2 ^ 88 / nom) g) * (4 * ONE - meanZ 49 (2 ^ 88 / nom) g)) :
    passes (checkP2 nom lam off) g 56 = true := by
  have hu : (Array.ofFn (n := 128) fun j => shr (g.getD j 0 * (2 ^ 88 / nom)) (56 - 8)).getD 0 0 =
      UZ (2 ^ 88 / nom) g 0 := getD_fin _ 0
  rw [logMgfW_eq] at h1 h2
  simp only [meanZ, offZ, Nat.cast_ofNat] at h0 h2 h3
  simp only [passes, checkP2, Bool.and_eq_true, decide_eq_true_iff, List.any_cons, List.any_nil, Bool.or_false, getD_fin, hu]
  simp only [UZ] at h0 h1 h2 h3 ⊢
  refine ⟨⟨⟨h1, h2⟩, h0⟩, ?_⟩
  norm_num at h3 ⊢
  exact h3
theorem library_check₂ (hlam : 0 < lam) (hrow : 0 < off + 4 * lam * 2 ^ 30) (h : Rime.keyCheck nb nom lam off N) :
    keyCheck2 nb nom lam off (part N.1) (part N.2) = true := by
  have hK := library_check h
  have hf := kc_facts _ _ _ (by simpa [kp] using hlam) (by simpa [kp, s65, ONE] using hrow) (by simp [kp, s65]) hK
  obtain ⟨hr, h1, h2, h3⟩ := hK
  rw [gW_gArr] at hf h1 h2 h3
  rw [keyCheck2, Bool.and_eq_true]
  exact ⟨decide_eq_true hr, passes_of_parts _ _ _ _ h1 h2 hf.2.1 h3⟩
theorem times_conj (c : Challenge) (m : Fin 256) : times c (Rime.conj c) m = acZ c m := by
  unfold times Rime.conj acZ
  rw [← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.neg_apply, neg_neg, sub_neg_eq_add, Lemmas.Energy.eps]
  by_cases hk : k = 0
  · subst hk; simp
  · have hk' : -k ≠ 0 := neg_ne_zero.2 hk
    rw [if_neg hk']
    have hv : (k.val ≠ 0) := fun h => hk (Fin.ext h)
    have e : ((-k : Fin 256) : ℕ) = (256 - k.val) % 256 := Fin.val_neg' k
    have hm := m.isLt
    have hkl := k.isLt
    have h1' : (-k ≤ m) ↔ ¬ (m.val + k.val < 256) := by rw [Fin.le_def, e]; omega
    simp only [h1']
    by_cases h2 : m.val + k.val < 256 <;> simp [h2]
theorem admissible_iff (c : Challenge) : admissible c ↔ c ∈ ball 49 ∧ Adm 2048 c := by
  simp only [admissible, Bool.and_eq_true, decide_eq_true_iff, mem_ball, Adm, times_conj, Lemmas.SampleInBall.weight]
  refine and_congr (and_congr (forall_congr' fun k => ?_) Iff.rfl) Iff.rfl
  rw [abs_le]; omega
theorem sides : (∀ ρ ∈ rows, 0 < ρ.nom ∧ ρ.nom ≤ 2 ^ 60 ∧ 0 < ρ.tilt ∧ ρ.tilt ≤ 64 ∧ 0 < ρ.off + 4 * ρ.tilt * 2 ^ 30) ∧
    ∀ ℓ ∈ lines, ∀ P ∈ ℓ.places, 0 < P.nom ∧ P.nom ≤ 2 ^ 60 ∧ 0 < ℓ.tilt ∧ ℓ.tilt ≤ 64 ∧ 0 < ℓ.off + 4 * ℓ.tilt * 2 ^ 30 := by
  decide +kernel
theorem s65_fits : s65.CAP ≤ 8 ∧ 0 < s65.FILT ∧ 2 * s65.FILT ≤ s65.E0 ∧ s65.E0 = ((s65.WC : ℤ) - 1) ^ 2 * s65.WC ∧ s65.WC ≤ 64 ∧
    s65.E0 ≤ 2 ^ 18 := by decide +kernel
theorem checks : Checks := by
  intro s nb hs N hN
  have hside : 0 < s.nom ∧ s.nom ≤ 2 ^ 60 ∧ 0 < s.lam ∧ s.lam ≤ 64 ∧ 0 < s.off + 4 * s.lam * 2 ^ 30 := by
    rcases hs with ⟨ρ, hρ, rfl, -⟩ | ⟨ℓ, hℓ, P, hP, rfl, -⟩
    · exact sides.1 ρ hρ
    · exact sides.2 ℓ hℓ P hP
  obtain ⟨n0, n1, l0, l1, hrow⟩ := hside
  have n0' : (0 : ℝ) < s.nom := by exact_mod_cast n0
  refine ⟨fun c hc => ⟨energy_nonneg c, ?_⟩, ?_⟩
  · obtain ⟨hb, ha⟩ := (admissible_iff c).1 hc.2
    have := lemE1 (kp nb s.nom s.lam s.off) (by simpa [kp] using n0) (by simp only [kp]; exact_mod_cast n1)
      (by simpa [kp] using l0) (by simpa [kp, s65, ONE] using hrow) s65_fits.1 s65_fits.2.1
      s65_fits.2.2.1 s65_fits.2.2.2.1 s65_fits.2.2.2.2.1 s65_fits.2.2.2.2.2 (by simp [kp]) (by simp [kp])
      CUTf_nonneg _ _ (library_check hN) c hb ha
    rw [← energy_Qint] at this
    have hs : √(2 * ((2048 : ℤ) : ℝ) / ((112896 : ℤ) : ℝ)) = 64 / 336 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; norm_num
    simp only [kp, s65, hs, Int.cast_natCast] at this
    rw [← div_le_iff₀ n0']
    simpa [Shape.XE] using this
  · have := keycheck2_line (by exact_mod_cast n0) (by exact_mod_cast n1) (by positivity) (by exact_mod_cast l1)
      (library_check₂ l0 hrow hN)
    have hc : (0 : ℝ) < #(ball 49) := by exact_mod_cast (ball_nonempty (w := 49) (by norm_num)).card_pos
    rw [avgB, div_le_iff₀ hc] at this
    simp only [energy_Qw]
    rw [mul_comm, show 1 / 2 ^ 13 - (s.off : ℝ) / 2 ^ 30 = -(s.off / 2 ^ 30) + 1 / 2 ^ 13 by ring]
    simpa only [Int.cast_natCast] using this
end Rime.Constants
