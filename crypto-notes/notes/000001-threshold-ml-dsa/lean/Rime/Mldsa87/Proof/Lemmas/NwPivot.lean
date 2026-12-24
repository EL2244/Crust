import Rime.Mldsa87.Model.StampedRows
import Rime.Mldsa87.Proof.Lemmas.NwForm
noncomputable section
namespace Rime.Lemmas.OneRound.Lat.Nw
open Finset Function Rime.Mldsa87
open scoped ComplexConjugate
variable {n k : ℕ}

def cx (z : ℤ × ℤ) : ℂ := ⟨z.1, z.2⟩
def herm (T : Fin n → Fin n → ℤ × ℤ) (i l : Fin n) : ℂ :=
  if i < l then cx (T i l) else if l < i then conj (cx (T l i)) else ((T i i).1 : ℝ)
theorem herm_lt {T : Fin n → Fin n → ℤ × ℤ} {i l : Fin n} (h : i < l) : herm T i l = cx (T i l) := if_pos h
theorem herm_self (T : Fin n → Fin n → ℤ × ℤ) (i : Fin n) : herm T i i = ((T i i).1 : ℝ) := by simp [herm]
theorem herm_swap (T : Fin n → Fin n → ℤ × ℤ) (i l : Fin n) : herm T i l = conj (herm T l i) := by
  rcases lt_trichotomy i l with h | rfl | h
  · simp [herm, h, h.not_gt]
  · rw [herm_self, Complex.conj_ofReal]
  · simp [herm, h, h.not_gt]

theorem floor_gap (a : ℤ) {d : ℤ} (hd : 0 < d) : |(a : ℝ) / d - (a / d : ℤ)| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((a / d : ℤ) : ℝ) * d ≤ a := by exact_mod_cast Int.ediv_mul_le a hd.ne'
  have h2 : (a : ℝ) < ((a / d : ℤ) + 1) * d := by exact_mod_cast Int.lt_ediv_add_one_mul_self a hd
  have h3 := (le_div_iff₀ hd').2 h1
  have h4 := (div_lt_iff₀ hd').2 h2
  rw [abs_le]; constructor <;> linarith

theorem update_gap (s t : ℤ × ℤ) {d : ℤ} (hd : 0 < d) (h1 : |t.1| ≤ 2 ^ 30) (h2 : |t.2| ≤ 2 ^ 30) :
    ‖conj (cx s) * cx t / (d : ℝ) -
      cx ((2 ^ 30 * s.1 / d * t.1 - -2 ^ 30 * s.2 / d * t.2) / 2 ^ 30,
        (2 ^ 30 * s.1 / d * t.2 + -2 ^ 30 * s.2 / d * t.1) / 2 ^ 30)‖ ≤ 3.5 := by
  have ga := floor_gap (2 ^ 30 * s.1) hd
  have gb := floor_gap (-2 ^ 30 * s.2) hd
  set a := 2 ^ 30 * s.1 / d
  set b := -2 ^ 30 * s.2 / d
  have g1 := floor_gap (a * t.1 - b * t.2) (d := 2 ^ 30) (by norm_num)
  have g2 := floor_gap (a * t.2 + b * t.1) (d := 2 ^ 30) (by norm_num)
  set r1 := (a * t.1 - b * t.2) / 2 ^ 30
  set r2 := (a * t.2 + b * t.1) / 2 ^ 30
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let δ : ℂ := ⟨((2 ^ 30 * s.1 : ℤ) : ℝ) / d - a, ((-2 ^ 30 * s.2 : ℤ) : ℝ) / d - b⟩
  let f : ℂ := ⟨((a * t.1 - b * t.2 : ℤ) : ℝ) / ((2 ^ 30 : ℤ) : ℝ) - r1, ((a * t.2 + b * t.1 : ℤ) : ℝ) / ((2 ^ 30 : ℤ) : ℝ) - r2⟩
  have e : conj (cx s) * cx t / (d : ℝ) - cx (r1, r2) = δ * cx t / ((2 ^ 30 : ℝ) : ℂ) + f := by
    apply Complex.ext <;>
      simp only [δ, f, cx, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.div_ofReal_re,
        Complex.div_ofReal_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;>
      push_cast <;> field_simp <;> ring
  have n1 : ‖δ‖ ≤ 1.4143 * 1 := norm_le_of_parts ga gb
  have n2 : ‖f‖ ≤ 1.4143 * 1 := norm_le_of_parts g1 g2
  have n3 : ‖cx t‖ ≤ 1.4143 * 2 ^ 30 :=
    norm_le_of_parts (z := cx t) (by show |(t.1 : ℝ)| ≤ _; exact_mod_cast h1) (by show |(t.2 : ℝ)| ≤ _; exact_mod_cast h2)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have : ‖δ‖ * ‖cx t‖ / 2 ^ 30 ≤ 1.4143 * 1 * (1.4143 * 2 ^ 30) / 2 ^ 30 := by gcongr
  norm_num at this n2 ⊢
  linarith

theorem pivot_gap {lam : ℕ} (hl : lam < 2 ^ 19) {T T' : Fin n → Fin n → ℤ × ℤ} {p : Fin n} (h : pivot lam T p = some T') :
    0 < (T p p).1 ∧ ∀ i l, p < i → p < l →
      ‖herm T' i l - (herm T i l - conj (herm T p i) * herm T p l / (((T p p).1 : ℝ) : ℂ))‖ ≤ 3.5 := by
  unfold pivot at h
  simp only at h
  split_ifs at h with c
  push Not at c
  obtain ⟨hd, c⟩ := c
  have hT := (Option.some.inj h).symm
  have hb : ∀ l, p < l → |(T p l).1| ≤ 2 ^ 30 ∧ |(T p l).2| ≤ 2 ^ 30 := fun l hl' => by
    have : (lam : ℤ) < 2 ^ 19 := by exact_mod_cast hl
    have := (c l hl').2
    constructor <;> omega
  have up : ∀ i l, p < i → i < l →
      ‖herm T' i l - (herm T i l - conj (herm T p i) * herm T p l / (((T p p).1 : ℝ) : ℂ))‖ ≤ 3.5 := fun i l hi hil => by
    have hpl := hi.trans hil
    have g := update_gap (T p i) (T p l) hd (hb l hpl).1 (hb l hpl).2
    rw [herm_lt hil, herm_lt hil, herm_lt hi, herm_lt hpl, hT]
    simp only [hi, hil.le, hil, and_self, if_true]
    convert g using 2
    apply Complex.ext <;> simp only [cx, Complex.sub_re, Complex.sub_im] <;> push_cast <;> ring
  refine ⟨hd, fun i l hi hl' => ?_⟩
  rcases lt_trichotomy i l with h | rfl | h
  · exact up i l hi h
  · have g := (Complex.abs_re_le_norm _).trans (update_gap (T p i) (T p i) hd (hb i hi).1 (hb i hi).2)
    rw [herm_self, herm_self, herm_lt hi, hT, ← Complex.normSq_eq_conj_mul_self]
    rw [← Complex.normSq_eq_conj_mul_self] at g
    simp only [hi, le_refl, and_self, if_true]
    rw [← Complex.ofReal_div, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [← Complex.ofReal_div, Complex.sub_re, Complex.ofReal_re] at g
    refine le_of_eq_of_le (congrArg _ ?_) g
    rw [Int.cast_sub]
    dsimp only [cx]
    ring
  · have g := up l i hl' h
    rw [← Complex.norm_conj] at g
    convert g using 2
    rw [herm_swap T' i l, herm_swap T i l]
    simp only [map_sub, map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring

theorem form_tail {lam : ℕ} (hl : lam < 2 ^ 19) (j : ℕ) : ∀ (p : ℕ) (T : Fin n → Fin n → ℤ × ℤ), p + j = n →
    (((List.finRange n).drop p).foldlM (pivot lam) T).isSome → ∀ x : Fin n → ℂ, (∀ i, i.val < p → x i = 0) →
    -(3.5 * j * (∑ i, ‖x i‖) ^ 2) ≤ form (herm T) x := by
  induction j with
  | zero =>
    intro p T hp _ x hx
    have : x = 0 := funext fun i => hx i (by omega)
    simp [this, form]
  | succ j ih =>
    intro p T hp h x hx
    have hpn : p < n := by omega
    rw [List.drop_eq_getElem_cons (by simpa using hpn), List.foldlM_cons] at h
    have hq : (List.finRange n)[p]'(by simpa using hpn) = ⟨p, hpn⟩ := by simp
    rw [hq] at h
    obtain ⟨T', hT⟩ : ∃ T', pivot lam T ⟨p, hpn⟩ = some T' := by
      cases e : pivot lam T ⟨p, hpn⟩ with
      | none => simp [e] at h
      | some T' => exact ⟨T', rfl⟩
    rw [hT] at h
    obtain ⟨hd, hg⟩ := pivot_gap hl hT
    set y := update x ⟨p, hpn⟩ 0 with hy
    have hy0 : ∀ i : Fin n, i.val < p + 1 → y i = 0 := fun i hi => by
      by_cases e : i = ⟨p, hpn⟩
      · simp [y, e]
      · rw [hy, update_of_ne e]; exact hx i (by have := Fin.val_ne_of_ne e; simp at this; omega)
    have hlt : ∀ i, y i ≠ 0 → (⟨p, hpn⟩ : Fin n) < i := fun i hi => by
      by_contra c; exact hi (hy0 i (by rw [Fin.lt_def] at c; simp at c; omega))
    have a := ih (p + 1) T' (by omega) h y hy0
    have b := form_step (M := herm T) (M' := herm T') (p := ⟨p, hpn⟩) (ε := 3.5) (by exact_mod_cast hd)
      (herm_self T _) (fun i => herm_swap T i _) x fun i l hi hl' => hg i l (hlt i hi) (hlt l hl')
    have c : (∑ i, ‖y i‖) ^ 2 ≤ (∑ i, ‖x i‖) ^ 2 := by
      refine pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) (sum_le_sum fun i _ => ?_) 2
      by_cases e : i = ⟨p, hpn⟩
      · simp [y, e]
      · rw [hy, update_of_ne e]
    rw [← hy] at b
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left c (show (0 : ℝ) ≤ 3.5 * j + 3.5 by positivity)]

theorem form_gram (W : Fin n → Fin k → ℂ) (c : ℝ) (x : Fin n → ℂ) :
    form (fun i l => (if i = l then (c : ℂ) else 0) - ∑ j, W i j * conj (W l j)) (fun i => conj (x i)) =
      c * len x ^ 2 - len (fun j => ∑ i, x i * W i j) ^ 2 := by
  have e : ∑ i, ∑ l, conj (conj (x i)) * ((if i = l then (c : ℂ) else 0) - ∑ j, W i j * conj (W l j)) * conj (x l) =
      ((c * len x ^ 2 - len (fun j => ∑ i, x i * W i j) ^ 2 : ℝ) : ℂ) := by
    rw [len_sq, len_sq]
    push_cast
    simp only [Complex.conj_conj, mul_sub, sub_mul, sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq,
      mem_univ, if_true, ← Complex.mul_conj', map_sum, map_mul]
    congr 1
    · rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    · symm
      simp only [sum_mul_sum]
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
  rw [form, e, Complex.ofReal_re]

theorem start_gap (lam : ℕ) (w : Fin n → Fin k → ℤ × ℤ) (i l : Fin n) :
    ‖herm (fun i l => (((if i = l then 2 ^ 28 * (lam : ℤ) else 0) -
        ∑ j, ((w i j).1 * (w l j).1 + (w i j).2 * (w l j).2)) / 2 ^ 17,
        (∑ j, ((w i j).1 * (w l j).2 - (w i j).2 * (w l j).1)) / 2 ^ 17)) i l -
      ((2 ^ 17 : ℝ)⁻¹ : ℝ) * ((if i = l then ((2 ^ 28 * lam : ℝ) : ℂ) else 0) - ∑ j, cx (w i j) * conj (cx (w l j)))‖ ≤ 1.5 := by
  set T : Fin n → Fin n → ℤ × ℤ := fun i l => (((if i = l then 2 ^ 28 * (lam : ℤ) else 0) -
        ∑ j, ((w i j).1 * (w l j).1 + (w i j).2 * (w l j).2)) / 2 ^ 17,
        (∑ j, ((w i j).1 * (w l j).2 - (w i j).2 * (w l j).1)) / 2 ^ 17) with hT
  have up : ∀ i l, ‖cx (T i l) - ((2 ^ 17 : ℝ)⁻¹ : ℝ) *
      ((if i = l then ((2 ^ 28 * lam : ℝ) : ℂ) else 0) - ∑ j, cx (w i j) * conj (cx (w l j)))‖ ≤ 1.5 := fun i l => by
    have g1 := floor_gap ((if i = l then 2 ^ 28 * (lam : ℤ) else 0) -
      ∑ j, ((w i j).1 * (w l j).1 + (w i j).2 * (w l j).2)) (d := 2 ^ 17) (by norm_num)
    have g2 := floor_gap (∑ j, ((w i j).1 * (w l j).2 - (w i j).2 * (w l j).1)) (d := 2 ^ 17) (by norm_num)
    refine (norm_le_of_parts (A := 1) ?_ ?_).trans (by norm_num)
    · rw [abs_sub_comm] at g1
      refine le_of_eq_of_le (congrArg _ ?_) g1
      rw [Complex.sub_re, Complex.re_ofReal_mul]
      simp only [Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        apply_ite Complex.re, Complex.ofReal_re, Complex.zero_re, cx, hT]
      push_cast
      simp only [mul_neg, sub_neg_eq_add]
      ring_nf
    · rw [abs_sub_comm] at g2
      refine le_of_eq_of_le (congrArg _ ?_) g2
      rw [Complex.sub_im, Complex.im_ofReal_mul]
      simp only [Complex.sub_im, Complex.im_sum, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        apply_ite Complex.im, Complex.ofReal_im, Complex.zero_im, ite_self, cx, hT]
      push_cast
      rw [zero_sub, ← sum_neg_distrib, inv_mul_eq_div]
      rw [show (2 : ℝ) ^ 17 = 131072 by norm_num]
      congr 2
      exact sum_congr rfl fun j _ => by ring
  rcases lt_trichotomy i l with h | rfl | h
  · rw [herm_lt h]; exact up i l
  · have : herm T i i = cx (T i i) := by
      rw [herm_self]
      apply Complex.ext
      · rfl
      · simp [cx, hT, mul_comm]
    rw [this]; exact up i i
  · have g := up l i
    rw [← Complex.norm_conj] at g
    rw [herm_swap, herm_lt h]
    refine le_of_eq_of_le (congrArg _ ?_) g
    simp only [map_sub, map_mul, map_sum, Complex.conj_conj, Complex.conj_ofReal, if_neg h.ne, if_neg h.ne', map_zero,
      mul_comm]

theorem stretch_of_narrowAt {lam : ℕ} (hl : lam < 2 ^ 19) {w : Fin n → Fin k → ℤ × ℤ} (h : narrowAt lam w = true) :
    Stretch (fun i j => cx (w i j)) (2 ^ 14 * √(lam + n * (3.5 * n + 3) / 2 ^ 11)) := fun x => by
  have a := form_tail hl n 0 _ (zero_add n) h (fun i => conj (x i)) fun i hi => absurd hi (Nat.not_lt_zero _)
  have b := form_small (x := fun i => conj (x i)) fun i l _ _ => start_gap lam w i l
  have c := form_gram (fun i j => cx (w i j)) (2 ^ 28 * lam) x
  set T : Fin n → Fin n → ℤ × ℤ := fun i l => (((if i = l then 2 ^ 28 * (lam : ℤ) else 0) -
        ∑ j, ((w i j).1 * (w l j).1 + (w i j).2 * (w l j).2)) / 2 ^ 17,
        (∑ j, ((w i j).1 * (w l j).2 - (w i j).2 * (w l j).1)) / 2 ^ 17)
  set G : Fin n → Fin n → ℂ := fun i l =>
    (if i = l then ((2 ^ 28 * lam : ℝ) : ℂ) else 0) - ∑ j, cx (w i j) * conj (cx (w l j)) with hG
  have e : form (herm T) (fun i => conj (x i)) = (2 ^ 17 : ℝ)⁻¹ * form G (fun i => conj (x i)) +
      form (fun i l => herm T i l - ((2 ^ 17 : ℝ)⁻¹ : ℝ) * G i l) (fun i => conj (x i)) := by
    simp only [form, ← Complex.re_ofReal_mul, ← Complex.add_re, mul_sum, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring)
  simp only [Complex.norm_conj] at a b
  have s : (∑ i, ‖x i‖) ^ 2 ≤ n * len x ^ 2 := by
    rw [len_sq]; simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ‖x i‖)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (by positivity) (len_nonneg _))).2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have b' : form (fun i l => herm T i l - ((2 ^ 17 : ℝ)⁻¹ : ℝ) * G i l) (fun i => conj (x i)) ≤
    1.5 * (∑ i, ‖x i‖) ^ 2 := (abs_le.1 b).2
  show len (fun j => ∑ i, x i * cx (w i j)) ^ 2 ≤ _
  rw [e, c] at a
  have t := mul_le_mul_of_nonneg_left s (show (0 : ℝ) ≤ 3.5 * n + 1.5 by positivity)
  have u : 0 ≤ n * len x ^ 2 := by positivity
  nlinarith
end Rime.Lemmas.OneRound.Lat.Nw
