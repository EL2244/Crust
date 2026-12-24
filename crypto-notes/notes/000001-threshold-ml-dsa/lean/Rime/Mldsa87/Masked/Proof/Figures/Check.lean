import Rime.Mldsa87.Masked.Proof.Figures.Defs
import Rime.Mldsa87.Masked.Proof.LLine
import Rime.Mldsa87.Proof.Figures.Accept
open Common
set_option maxRecDepth 8000
namespace Rime.Mldsa87.MaskedForm.Constants
open Finset Shared.Games Rime.Lemmas.Hybrids.C Rime.Lemmas.Energy
open Rime.Lemmas.SampleInBall (ball mem_ball)
open Rime.Constants (Agree getD_fin times_square times_eq conj_eq foldl_rel sum_scale_sq)

def cutAt (i : ℕ) : ℤ := cut (i + 2)
theorem cut_eq (k : ℕ) : cut k = cutAt (k - 2) := by unfold cutAt cut; rw [Nat.add_sub_cancel]
theorem cutAt_nonneg (i : ℕ) : 0 ≤ cutAt i := by
  unfold cutAt cut; rw [Nat.add_sub_cancel]
  by_cases h : i < 59
  · interval_cases i <;> decide
  · rw [List.getD_eq_default _ _ (by simp; omega)]
theorem psi_eq (u : ℤ) : psi u = psiZ u := rfl
theorem step_eq (s : Vector ℤ 128 × ℤ × Bool) (a : Array ℤ) (k : ℕ) (h : Agree s.1 a) :
    Agree (mgfStep s k).1 (stepZ cutAt k a).1 ∧ (mgfStep s k).2.1 = s.2.1 + (stepZ cutAt k a).2.1 ∧
      (mgfStep s k).2.2 = (s.2.2 && (stepZ cutAt k a).2.2) := by
  set e : Array ℤ := Array.ofFn (n := 128) fun j => if j.1 = 0 then 0 else clampL (a.getD j 0) with he
  set v : Vector ℤ 128 := .ofFn fun m => if m = 0 then 0 else max (-2 ^ 27) (min s.1[m] (2 ^ 27)) with hv
  have hve : ∀ m : Fin 128, v[m] = e.getD m 0 := by
    intro m
    rw [he, getD_fin, hv]
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    by_cases hm : m = 0
    · simp [hm]
    · have hm' : m.1 ≠ 0 := fun e => hm (Fin.ext e)
      rw [if_neg hm, if_neg hm', clampL, LIMIT, ← h m hm]; rfl
  have hfe : ∀ m : Fin 256, (((mirror v)[m] : ℤ) : ℝ) = toR 1 e m := by
    intro m
    simp only [mirror, Fin.getElem_fin, Vector.getElem_ofFn, toR, div_one]
    by_cases h1 : m.val < 128
    · rw [dif_pos h1]
      have := hve ⟨m.val, h1⟩
      simp only [Fin.getElem_fin] at this
      rw [this]
      by_cases h0 : m.val = 0
      · rw [if_neg (by omega), if_neg (by omega), he, h0]; simp
      · rw [if_pos (by omega)]
    · rw [dif_neg h1, if_neg (by omega)]
      by_cases h2 : 128 < m.val
      · rw [dif_pos h2, if_pos (by omega)]
        have := hve ⟨256 - m.val, by omega⟩
        simp only [Fin.getElem_fin] at this
        rw [this]; push_cast; rfl
      · rw [dif_neg h2, if_neg (by omega)]; simp
  have hsq : ∀ m : Fin 128, (squared (mirror v))[m] = Lemmas.Hybrids.C.square e m := fun m => by
    simp only [squared, Fin.getElem_fin, Vector.getElem_ofFn]
    exact times_square e _ hfe _
  have hsq0 : (squared (mirror v))[0] = Lemmas.Hybrids.C.square e 0 := hsq 0
  have hin : ((List.finRange 128).all fun m => decide (m = 0 ∨ |s.1[m]| ≤ 2 ^ 27)) =
      (List.range 127).all fun i => decide (|a.getD (i + 1) 0| ≤ LIMIT) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_finRange, List.mem_range, decide_eq_true_iff, true_implies, LIMIT]
    constructor
    · intro H i hi
      have hne : (⟨i + 1, by omega⟩ : Fin 128) ≠ 0 := fun e => by simpa using congrArg Fin.val e
      have := (H ⟨i + 1, by omega⟩).resolve_left hne
      rw [h _ hne] at this; exact decide_eq_true this
    · intro H m
      by_cases hm : m = 0
      · exact .inl hm
      · have hm' : m.1 ≠ 0 := fun e => hm (Fin.ext e)
        have := H (m.1 - 1) (by omega)
        rw [show m.1 - 1 + 1 = m.1 by omega, ← h m hm] at this
        exact .inr (of_decide_eq_true this)
  have hk : (257 - k : ℤ) = 256 - k + 1 := by ring
  unfold mgfStep stepZ Agree
  dsimp only
  rw [← hv, ← he, hin]
  simp only [hve, hsq, hsq0, psi_eq, cut_eq, hk, shr, ONE, posZ, Nat.cast_ofNat, Bool.and_assoc]
  refine ⟨fun m hm => ?_, trivial, by congr⟩
  have hm' : m.1 ≠ 0 := fun e => hm (Fin.ext e)
  rw [getD_fin, if_neg hm']
  simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, if_neg hm]
theorem logMgf_eq (v : Vector ℤ 128) (a : Array ℤ) (h : Agree v a) : logMgf v = logMgfW 60 cutAt a := by
  have := foldl_rel (fun (s : Vector ℤ 128 × ℤ × Bool) (t : Array ℤ × ℤ × Bool) => Agree s.1 t.1 ∧ s.2 = t.2)
    (fun s i => mgfStep s (60 - i)) (fun (s : Array ℤ × ℤ × Bool) i =>
      let o := stepZ cutAt (60 - i) s.1; (o.1, s.2.1 + o.2.1, s.2.2 && o.2.2)) (fun s t i r => by
      obtain ⟨a1, a2, a3⟩ := step_eq s t.1 (60 - i) r.1
      refine ⟨a1, Prod.ext ?_ ?_⟩
      · rw [a2, r.2]
      · rw [a3, r.2]) (List.range 59) (v, 0, true) (a, 0, true) ⟨h, rfl⟩
  unfold logMgf logMgfW
  rw [List.foldl_map, this.2]

def kp (nb nom lam : ℕ) (off : ℤ) : KP := ⟨7, 8, 1, 2, nb, nom, lam, off, s87, cutAt⟩
variable {nb nom lam : ℕ} {off : ℤ} {N : Pair}
theorem energy_Qint (c : Challenge) : energy c N = Qint (kp nb nom lam off) (part N.1) (part N.2) c := by
  simp only [energy, Qint, kp, sum_scale_sq, one_mul]; rfl
theorem energy_nonneg (c : Challenge) : 0 ≤ energy c N := by unfold energy; positivity
theorem gW_getD (j : Fin 128) :
    (gW (kp nb nom lam off) (part N.1) (part N.2)).getD j 0 = gram N (j.castLE (by decide)) := by
  rw [gW, getD_fin]
  simp only [kp, gram, times_eq, conj_eq, one_mul]; rfl
theorem library_check (h : keyCheck nb nom lam off N) :
    Lemmas.Energy.keyCheck (kp nb nom lam off) (part N.1) (part N.2) := by
  simp only [keyCheck, spread, Bool.and_eq_true, decide_eq_true_iff] at h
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
theorem kp_row (row : 0 < off + 5 * lam * 2 ^ 30) :
    0 < (kp nb nom lam off).off + (kp nb nom lam off).S.CAP * (kp nb nom lam off).lam * ONE := by
  rw [show (kp nb nom lam off).off = off from rfl, show (kp nb nom lam off).S.CAP = 5 from rfl,
    show (kp nb nom lam off).lam = lam from rfl, show ONE = 2 ^ 30 from rfl]
  exact row
theorem kp_e0 : (kp nb nom lam off).S.E0 = (((kp nb nom lam off).S.WC : ℤ) - 1) ^ 2 * (kp nb nom lam off).S.WC := by
  rw [show (kp nb nom lam off).S.E0 = 208860 from rfl, show (kp nb nom lam off).S.WC = 60 from rfl]; norm_num
theorem admissible_iff (c : Challenge) : admissible c ↔ c ∈ ball 60 ∧ Adm 3042 c := Mldsa87.Constants.admissible_iff (filt := 3042) c
variable (n0 : 0 < nom) (n1 : nom ≤ 2 ^ 60) (l0 : 0 < lam) (row : 0 < off + 5 * lam * 2 ^ 30) (h : keyCheck nb nom lam off N)
include n0 n1 l0 row h
theorem energy_le {c : Challenge} (hc : admissible c) : let m : ℝ := -off / (lam * 2 ^ 30)
    (energy c N : ℝ) ≤ (m + 78 / 457 * (5 - m) + 1 / 2 ^ 20) * nom := by
  intro m
  obtain ⟨hb, ha⟩ := (admissible_iff c).1 hc
  have := lemE1 (kp nb nom lam off) (by simpa [kp] using n0) (by simp only [kp]; exact_mod_cast n1)
    (by simpa [kp] using l0) (kp_row row) (by simp [kp, s87]) (by simp [kp, s87])
    (by simp [kp, s87]) kp_e0 (by simp [kp, s87]) (by simp [kp, s87]) (by simp [kp]) (by simp [kp])
    cutAt_nonneg _ _ (library_check h) c hb ha
  rw [← energy_Qint] at this
  have hs : √(2 * ((3042 : ℤ) : ℝ) / ((208860 : ℤ) : ℝ)) ≤ 78 / 457 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have l0' : (0 : ℝ) < lam := by exact_mod_cast l0
  have m5 : 0 ≤ 5 - m := by
    have : (0 : ℝ) < off + 5 * lam * 2 ^ 30 := by exact_mod_cast row
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
  simp only [kp, s87, Int.cast_natCast] at this
  rw [← div_le_iff₀ (by exact_mod_cast n0)]
  refine this.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  simp only [Int.cast_ofNat] at hs ⊢
  exact mul_le_mul_of_nonneg_right hs m5
theorem line_le (l1 : lam ≤ 64) : ∑ c ∈ ball 60, Real.exp (lam * (energy c N / nom)) ≤
    #(ball 60) * Real.exp (1 / 2 ^ 13 - off / 2 ^ 30) := by
  have := Line.line (kp nb nom lam off) (by simpa [kp] using n0) (by simp only [kp]; exact_mod_cast n1)
    (by simpa [kp] using l0) (by simp only [kp]; exact_mod_cast l1) (kp_row row) (by simp [kp, s87])
    kp_e0 (by simp [kp, s87]) (by simp [kp, s87]) (by simp [kp, s87]) (by simp [kp]) (by simp [kp])
    cutAt_nonneg (library_check h)
  have hc : (0 : ℝ) < #(ball 60) := by exact_mod_cast (Lemmas.SampleInBall.ball_nonempty (w := 60) (by norm_num)).card_pos
  simp only [← energy_Qint] at this
  simp only [kp, s87, Int.cast_natCast] at this
  rwa [avgB, div_le_iff₀ hc, mul_comm] at this
end Rime.Mldsa87.MaskedForm.Constants
