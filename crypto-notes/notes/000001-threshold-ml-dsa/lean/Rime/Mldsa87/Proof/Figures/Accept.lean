import Rime.Mldsa87.Model.StampedRows
import Rime.Mldsa87.Proof.Figures.Split
import Rime.Proof.Figures.Accept
import Rime.Proof.Figures.Check
open Common Rime.Lemmas.Sampler
set_option maxRecDepth 8000
noncomputable section
namespace Rime.Mldsa87.Constants
open Classical Finset Function Shared.Games Real
open scoped ENNReal
open Rime.Constants (powers_eq word word_val map_eq_count sum_scale_sq times_eq conj_eq getD_fin times_conj)

section accept
open Rime.Lemmas.Sampler
theorem accept_eq (Z D L : ℕ) (c : Challenge) (N x : Pair) (u : Fin 64 → B 8) : accept Z D L c N x u =
    Lemmas.Sampler.Rime.accept (Rime.trials Z) (2 * D * cross c N x + energy c N + L)
      fun j => if h : j < 64 then (word (u ⟨j, h⟩) : ℕ) else 0 := by
  unfold accept Lemmas.Sampler.Rime.accept
  rw [powers_eq]
  dsimp only
  generalize 2 * D * cross c N x + energy c N + L = E
  generalize Rime.trials Z = T
  refine congrArg (decide (E ≤ 0) || ·) ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', word_val]
  refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · rw [dif_pos hj]
    by_cases hb : E.toNat.testBit j
    · exact .inr (h ⟨j, hj⟩ hb)
    · exact .inl (eq_false_of_ne_true hb)
  · have := h j j.2
    rw [dif_pos j.2, hj] at this
    simpa using this

theorem accept_chance (Z D L : ℕ) (c : Challenge) (N x : Pair) : (unif (Fin 64 → B 8)).map (accept Z D L c N x) true =
    .ofReal (Rime.accProb (Rime.trials Z) (2 * D * cross c N x + energy c N + L)) := by
  let e : (Fin 64 → B 8) ≃ (Fin 64 → Fin (2 ^ 64)) := Equiv.piCongrRight fun _ => word
  have : accept Z D L c N x = (fun u : Fin 64 → Fin (2 ^ 64) => Lemmas.Sampler.Rime.accept (Rime.trials Z)
      (2 * D * cross c N x + energy c N + L) fun j => if h : j < 64 then (u ⟨j, h⟩ : ℕ) else 0) ∘ e :=
    funext fun u => (accept_eq Z D L c N x u).trans (by simp only [comp_apply, e, Equiv.piCongrRight_apply, Pi.map_apply])
  have hc : ∀ a b : ℕ, (Fintype.card (Fin a → Fin (2 ^ b)) : ℝ) = 2 ^ (b * a) := fun a b => by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [this, ← PMF.map_comp, unif_map_equiv, map_eq_count _ _ _ fun _ => Iff.rfl, hc]
  rfl

theorem flag_under {Z D L : ℕ} (hZ : 2 ^ 30 ≤ Z) (hZ' : Z ≤ 2 ^ 50) (c : Challenge) (N : Pair) :
    Under Z D L (2 ^ (-58 : ℤ)) c N (flagLaw Z D L c N · true) ∧
    ∀ x, 2 * D * cross c N x + energy c N + L ≤ 0 → flagLaw Z D L c N x true = 1 := by
  have cut : ∀ x, 2 * D * cross c N x + energy c N + L < 2 ^ 58 → flagLaw Z D L c N x true =
      .ofReal (Rime.accProb (Rime.trials Z) (2 * D * cross c N x + energy c N + L)) := fun x h => by
    rw [← accept_chance, flagLaw]
    exact congrArg (PMF.map · _ true) (funext fun u => by simp only [acceptCut, h, decide_true, Bool.and_true])
  refine ⟨fun x => ?_, fun x h => ?_⟩
  · by_cases h : 2 * D * cross c N x + energy c N + L < 2 ^ 58
    · have := Rime.accept_claim Z hZ _ h
      simp only [cut x h]
      exact ⟨ENNReal.ofReal_le_ofReal this.2, ENNReal.ofReal_le_ofReal this.1⟩
    · have z : flagLaw Z D L c N x true = 0 := by
        rw [flagLaw, show acceptCut Z D L c N x = fun _ => false from funext fun u => by simp only [acceptCut, h, decide_false,
          Bool.and_false]]
        simp [PMF.map_apply]
      simp only [z]
      refine ⟨le_of_eq (ENNReal.ofReal_of_nonpos (sub_nonpos.2 ((min_le_right _ _).trans ?_))), zero_le⟩
      push Not at h
      generalize 2 * D * cross c N x + energy c N + L = E at h
      have hE : (2 : ℝ) ^ 58 ≤ E := by exact_mod_cast h
      have h1 : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
      have h2 : (Z : ℝ) ≤ 2 ^ 50 := by exact_mod_cast hZ'
      have h3 : -(E : ℝ) / Z ≤ (58 : ℕ) * -1 := by rw [div_le_iff₀ h1]; push_cast; nlinarith
      refine (exp_le_exp.2 h3).trans ?_
      rw [exp_nat_mul, show (2 : ℝ) ^ (-58 : ℤ) = (1 / 2) ^ 58 by norm_num]
      exact pow_le_pow_left₀ (exp_pos _).le (by rw [exp_neg, one_div]; exact inv_anti₀ two_pos (by linarith [add_one_le_exp 1])) _
  · rw [flagLaw, show acceptCut Z D L c N x = fun _ => true from funext fun u => by
      simp only [acceptCut, accept, h, decide_true, Bool.true_or, Bool.true_and, decide_eq_true_eq]; linarith]
    exact (congrArg (· true) (PMF.map_const _ true)).trans (PMF.pure_apply_self _)

theorem size_sum {filt : ℕ} {c : Challenge} (h : admissible filt c) : ∑ k, |c k| ≤ 60 := by
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← sum_filter_ne_zero]
  refine (sum_le_card_nsmul _ _ 1 fun k _ => h.1.1 k).trans (le_of_eq ?_)
  simp only [ne_eq, abs_eq_zero] at h ⊢
  rw [h.1.2]; rfl
theorem scale_bound {n : ℕ} {c : Challenge} (hc : ∑ k, |c k| ≤ 60) (v : Vec n ℤ) (b : ℤ) (h : ∀ i, |v i| ≤ b) (i) :
    |scale c v i| ≤ 60 * b := by
  have b0 : 0 ≤ b := (abs_nonneg _).trans (h i)
  unfold scale ringMul
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun e => |c (i.modNat - e)| * b) fun e _ => ?_).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (by split_ifs <;> simp) (h _) (abs_nonneg _) (abs_nonneg _)
  · rw [← sum_mul, Fintype.sum_equiv (Equiv.subLeft i.modNat) (fun e => |c (i.modNat - e)|) (fun k => |c k|) fun _ => rfl]
    exact mul_le_mul_of_nonneg_right hc b0
theorem cut_eq {Z D L nb : ℕ} {c : Challenge} {N x : Pair} {b₁ b₂ : ℤ} (hc : ∑ k, |c k| ≤ 60)
    (hr : (∀ i, -2 ^ nb ≤ N.1 i ∧ N.1 i < 2 ^ nb) ∧ ∀ i, -2 ^ nb ≤ N.2 i ∧ N.2 i < 2 ^ nb)
    (b1 : ∀ i, |x.1 i| ≤ b₁) (b2 : ∀ i, |x.2 i| ≤ b₂) (r : let w : ℤ := 60 * 2 ^ nb
      2 * D * (1792 * (b₁ * w) + 8 * (2048 * (b₂ * w))) + (1792 * (w * w) + 2 * (2048 * (w * w))) + L < 2 ^ 58) (u) :
    acceptCut Z D L c N x u = accept Z D L c N x u := by
  have w1 := scale_bound hc N.1 (2 ^ nb) fun i => abs_le.2 ⟨(hr.1 i).1, (hr.1 i).2.le⟩
  have w2 := scale_bound hc N.2 (2 ^ nb) fun i => abs_le.2 ⟨(hr.2 i).1, (hr.2 i).2.le⟩
  have i1 := (le_abs_self _).trans (Rime.Rows.abs_inner_le _ _ _ _ b1 w1)
  have i2 := (le_abs_self _).trans (Rime.Rows.abs_inner_le _ _ _ _ b2 w2)
  have i3 := (le_abs_self _).trans (Rime.Rows.abs_inner_le _ _ _ _ w1 w1)
  have i4 := (le_abs_self _).trans (Rime.Rows.abs_inner_le _ _ _ _ w2 w2)
  have : 2 * D * cross c N x + energy c N + L < 2 ^ 58 := by
    refine lt_of_le_of_lt ?_ r
    simp only [cross, energy, dot, sq]
    push_cast at i1 i2 i3 i4
    gcongr
  simp only [acceptCut, this, decide_true, Bool.and_true]
end accept

section check
open Rime.Lemmas.Hybrids.C Rime.Lemmas.Energy
open Rime.Lemmas.SampleInBall (ball mem_ball)
def kp (nb nom filt : ℕ) : KP := ⟨7, 8, 1, 2, nb, nom, 0, 0, ⟨60, 0, 0, filt⟩, fun _ => 0⟩
variable {nb nom XE filt : ℕ} {N : Pair}
theorem energy_Qint (c : Challenge) : energy c N = Qint (kp nb nom filt) (part N.1) (part N.2) c := by
  simp only [energy, Qint, kp, sum_scale_sq, one_mul]; rfl
theorem gW_getD (j : Fin 128) : (gW (kp nb nom filt) (part N.1) (part N.2)).getD j 0 = gram N (j.castLE (by decide)) := by
  rw [gW, getD_fin]
  simp only [kp, gram, times_eq, conj_eq, one_mul]; rfl
theorem library_check (h : keyCheckOne nb nom XE filt N) :
    Lemmas.Energy.keyCheckOne (kp nb nom filt) XE (part N.1) (part N.2) := by
  simp only [keyCheckOne, Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨⟨hr, h2⟩, h3⟩ := h
  set g := gW (kp nb nom filt) (part N.1) (part N.2) with hg
  set un : Vector ℤ 128 := .ofFn fun m => gram N (m.castLE (by decide)) * (2 ^ 88 / nom) / 2 ^ 48 with hun
  have hU : ∀ m : Fin 128, un[m] = UZ (2 ^ 88 / nom) g m := fun m => by
    simp only [hun, Fin.getElem_fin, Vector.getElem_ofFn, UZ, shr, hg, gW_getD]
  have hU0 : un[0] = UZ (2 ^ 88 / nom) g 0 := hU 0
  simp only [hU, hU0] at h2 h3
  exact ⟨⟨fun l k => hr.1 _, fun l k => hr.2 _⟩, h2, h3⟩
theorem admissible_iff (c : Challenge) : admissible filt c ↔ c ∈ ball 60 ∧ Adm filt c := by
  simp only [admissible, Bool.and_eq_true, decide_eq_true_iff, mem_ball, Adm, times_conj, Lemmas.SampleInBall.weight]
  refine and_congr (and_congr (forall_congr' fun k => ?_) Iff.rfl) Iff.rfl
  rw [abs_le]; omega
theorem energy_le (n0 : 0 < nom) (n1 : nom ≤ 2 ^ 60) (f0 : 0 < filt) (f1 : filt ≤ 2 ^ 17) (x1 : XE ≤ 2 ^ 23)
    (h : keyCheckOne nb nom XE filt N) {c : Challenge} (hc : admissible filt c) : (energy c N : ℝ) ≤ (XE + 1) / 2 ^ 20 * nom := by
  obtain ⟨hb, ha⟩ := (admissible_iff c).1 hc
  have := lemOne (kp nb nom filt) XE (by simpa [kp] using n0) (by simp only [kp]; exact_mod_cast n1) (by simpa [kp] using f0)
    (by simp only [kp]; exact_mod_cast f1) (by simp [kp]) (by positivity) (by exact_mod_cast x1) (by simp [kp]) (by simp [kp])
    _ _ (library_check h) c hb ha
  rw [← energy_Qint] at this
  simp only [kp, Int.cast_natCast] at this
  rw [← div_le_iff₀ (by exact_mod_cast n0), add_div]
  exact this
end check
end Rime.Mldsa87.Constants
