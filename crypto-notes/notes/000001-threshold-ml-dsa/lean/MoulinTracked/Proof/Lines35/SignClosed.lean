import MoulinTracked.Proof.Lines35.SignZ

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Sign

open MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names List

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}
variable {G : PLines ι Pt XS} {D : ℕ} {W : ι × Fin XS → ℝ}

lemma Kn_nn {ws} (h : Pos ws) (b e r) : 0 ≤ Kn G ws b e r := Cl_nn h b e r fun _ => zero_le_one

lemma Kn_cons (w ws b e r) : Kn G (w :: ws) b e r = ∑ a, St G b e a * (w a * Kn G ws (!b) a r) := rfl

lemma Kn_cut (ws w ws' b e r) : Kn G (ws ++ w :: ws') b e r =
    ∑ a, Kn G ws b e a * (w a * Kn G ws' (fl b (ws.length + 1)) a r) := by
  rw [Kn, Cl_cut]
  exact Finset.sum_congr rfl fun a _ => by rw [Cl_const]; simp only [Kn]; ring

lemma St_symm (b e r) : St G b e r = St G b r e := by
  have : Step G b e r ↔ Step G b r e := by cases b <;> simp only [Step] <;> constructor <;> rintro h <;>
    first | exact ⟨h.1.symm, h.2.symm⟩ | exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  simp only [St, this]

lemma fl_not (b : Bool) : ∀ n, fl (!b) n = !fl b n
  | 0 => rfl
  | n + 1 => fl_not (!b) n

lemma fl_fl (b : Bool) : ∀ n, fl (fl b n) n = b
  | 0 => rfl
  | n + 1 => by show fl (!fl (!b) n) n = b; rw [fl_not b n, Bool.not_not, fl_fl b n]

lemma Kn_rev : ∀ (ws b e r), Kn G ws b e r = Kn G ws.reverse (fl b ws.length) r e
  | [], b, e, r => by show St G b e r * 1 = St G b r e * 1; rw [St_symm]
  | w :: ws, b, e, r => by
    rw [reverse_cons, Kn_cut, Kn_cons, length_reverse, length_cons, fl_fl]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Kn_rev ws, St_symm, show Kn G [] b a e = St G b a e * 1 from rfl, show fl b (ws.length + 1) = fl (!b) ws.length from rfl]
    ring

lemma Tot_cons (w ws b e) : Tot G (w :: ws) b e = ∑ a, St G b e a * (w a * Tot G ws (!b) a) := rfl

lemma Tot_snoc (w : ι × Fin XS → ℝ) : ∀ (ws b e), Tot G (ws ++ [w]) b e = ∑ a, Kn G ws b e a * w a
  | [], b, e => Finset.sum_congr rfl fun a _ => by show _ * (w a * 1) = St G b e a * 1 * w a; ring
  | v :: ws, b, e => by
    simp only [cons_append, Tot_cons, Tot_snoc w ws, Kn_cons, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring

lemma Kn_sq (hG : Geo8 G D) : ∀ (n : ℕ), n ≤ 3 → ∀ b e r,
    Kn G (replicate n W) b e r ^ 2 ≤ Kn G (replicate n fun e => W e ^ 2) b e r
  | 0, _, b, e, r => by show (St G b e r * 1) ^ 2 ≤ St G b e r * 1; unfold St; split_ifs <;> norm_num
  | n + 1, hn, b, e, r => by
    have p := pos_rep (w := fun e => W e ^ 2) (fun e => sq_nonneg _) n
    have nn := fun a => mul_nonneg (St_nn (G := G) b e a) (mul_nonneg (sq_nonneg (W a)) (Kn_nn (G := G) p (!b) a r))
    rw [replicate_succ, replicate_succ, Kn_cons, Kn_cons]
    by_cases h : ∀ a, St G b e a * (W a * Kn G (replicate n W) (!b) a r) = 0
    · rw [Finset.sum_eq_zero fun a _ => h a, zero_pow two_ne_zero]; exact Finset.sum_nonneg fun a _ => nn a
    obtain ⟨a, ha⟩ := not_forall.1 h
    have s : ∀ {e' x}, St G b e e' * x ≠ 0 → Step G b e e' := fun h => by_contra fun h0 => h (by rw [St, if_neg h0, zero_mul])
    have t : ∀ {a}, St G b e a * (W a * Kn G (replicate n W) (!b) a r) ≠ 0 → Reach G n (!b) a r := fun h => by
      simpa using reach_of_ne (right_ne_zero_of_mul (right_ne_zero_of_mul h))
    rw [Finset.sum_eq_single a (fun a' _ h' => by_contra fun h0 => h' (uniq hG (by omega) (s h0) (t h0) (s ha) (t ha)))
      (by simp)]
    refine le_trans ?_ (Finset.single_le_sum (fun a _ => nn a) (mem_univ a))
    rw [St, if_pos (s ha), one_mul, one_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (Kn_sq hG n (by omega) _ a r) (sq_nonneg _)

noncomputable def sq4 (W : ι × Fin XS → ℝ) : List (ι × Fin XS → ℝ) := replicate 3 (fun e => W e ^ 2) ++ [W]

lemma means {κ : Type} [Fintype κ] (X Y X2 Y2 k : κ → κ → ℝ) (w : κ → ℝ) (hw : ∀ a, 0 ≤ w a) (hk : ∀ a b, 0 ≤ k a b)
    (hX : ∀ a b, X a b ^ 2 ≤ X2 a b) (hY : ∀ a b, Y a b ^ 2 ≤ Y2 a b) :
    2 * ∑ e, ∑ a, X e a * (w a * ∑ r, Y a r * k r e) ≤
      ∑ e, (∑ r, k r e) * (∑ a, X2 e a * w a) + ∑ r, (∑ e, k r e) * ∑ a, Y2 a r * w a := by
  have e1 : ∑ e, (∑ r, k r e) * (∑ a, X2 e a * w a) = ∑ e, ∑ a, ∑ r, w a * k r e * X2 e a :=
    Finset.sum_congr rfl fun e _ => by
      rw [Finset.sum_mul_sum, Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by ring
  have e2 : ∑ r, (∑ e, k r e) * (∑ a, Y2 a r * w a) = ∑ e, ∑ a, ∑ r, w a * k r e * Y2 a r := by
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by ring
  rw [e1, e2]
  simp only [Finset.mul_sum, ← sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun r _ => ?_
  have := mul_le_mul_of_nonneg_left ((two_mul_le_add_sq (X e a) (Y a r)).trans (add_le_add (hX e a) (hY a r)))
    (mul_nonneg (hw a) (hk r e))
  linarith

theorem closed_le (hG : Geo8 G D) (hW : ∀ e, 0 ≤ W e) {l : ℕ} (hl : 4 ≤ l) :
    2 * ∑ e, W e * Kn G (replicate (2 * l - 1) W) true e e ≤
      ∑ e, W e * Tot G (replicate (2 * l - 8) W) false e * Tot G (sq4 W) true e +
      ∑ e, W e * Tot G (replicate (2 * l - 8) W) true e * Tot G (sq4 W) false e := by
  have hX := fun a b => Kn_sq (W := W) hG 3 le_rfl true a b
  have r3 : ∀ r, ∑ a, Kn G (replicate 3 fun e => W e ^ 2) true a r * W a = Tot G (sq4 W) false r := fun r => by
    rw [sq4, Tot_snoc]
    exact Finset.sum_congr rfl fun a _ => by rw [Kn_rev]; rfl
  have r4 : ∀ e, ∑ a, Kn G (replicate 3 fun e => W e ^ 2) true e a * W a = Tot G (sq4 W) true e :=
    fun e => (Tot_snoc W _ true e).symm
  have fe : ∀ j, fl true (2 * j + 1) = false := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  rcases hl.eq_or_lt with rfl | hl
  · have h := means _ _ _ _ (fun r e => if r = e then W e else 0) W hW (fun r e => by split_ifs; exacts [hW e, le_rfl]) hX hX
    simp only [sum_ite_eq, sum_ite_eq', mem_univ, if_true, mul_ite, mul_zero, r3, r4] at h
    refine le_trans (le_of_eq (congrArg _ (Finset.sum_congr rfl fun e _ => ?_))) (h.trans (le_of_eq ?_))
    · rw [show replicate (2 * 4 - 1) W = replicate 3 W ++ W :: replicate 3 W from rfl, Kn_cut, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by show _ * (_ * (_ * Kn G _ true a e)) = _; ring
    · simp only [show ∀ b e, Tot G (replicate (2 * 4 - 8) W) b e = 1 from fun _ _ => rfl, mul_one]
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 5 := ⟨l - 5, by omega⟩
  have p := pos_rep hW (2 * j + 1)
  have h := means _ _ _ _ (fun r e => W r * Kn G (replicate (2 * j + 1) W) true r e * W e) W hW
    (fun r e => mul_nonneg (mul_nonneg (hW r) (Kn_nn p _ _ _)) (hW e)) hX hX
  rw [show 2 * (j + 5) - 8 = 2 * j + 1 + 1 by omega, replicate_succ' (n := 2 * j + 1)]
  refine le_trans (le_of_eq (congrArg _ (Finset.sum_congr rfl fun e _ => ?_))) (h.trans (le_of_eq ?_))
  · rw [show 2 * (j + 5) - 1 = 3 + (1 + (3 + (1 + (2 * j + 1)))) by omega, replicate_add, replicate_add 1, replicate_add 3,
      replicate_add 1, replicate_one, singleton_append, singleton_append, Kn_cut, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Kn_cut]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by show _ * (_ * (_ * (Kn G _ true a r * (_ * Kn G _ true r e)))) = _; ring
  · congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_
    · rw [r4, Tot_snoc W (replicate (2 * j + 1) W), Finset.mul_sum]
      refine congrArg (· * _) (Finset.sum_congr rfl fun r _ => ?_)
      rw [Kn_rev _ true r e, reverse_replicate, length_replicate, fe]; ring
    · rw [r3, Tot_snoc W (replicate (2 * j + 1) W), Finset.mul_sum]
      exact congrArg (· * _) (Finset.sum_congr rfl fun r _ => by ring)

end MoulinTracked.Proof.Lines35.Sign
