import Glaze.Game.Proof.Line.ShapeTools
/-! # Code for the series of the mean, and for the rise -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Cheater
open Common hiding Vec
open MeasureTheory Real Classical JointTest Heavy Cost Cost.Val
open Cost.Leak (fits abs_lt_of abs_div_le held_lt below expNeg ev_pair scaled_le ex_map)
open Cost.Nilas (lib ex_bind')
open Data (code)
variable {α β Q : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v w : Val} {c c' : Cost.Code} {a b k m m' n : ℕ} {x : ℤ} {r : Rep α} {r' : Rep β}


/-! ## The series -/
theorem coef_le (k : ℕ) : |(∫ y, (4 * y) ^ k ∂Qty.bare) / k.factorial| ≤ 2 ^ 137 := by
  have a : ‖∫ y, (4 * y) ^ k ∂Qty.bare‖ ≤ 94.4 ^ k * Qty.bare.real Set.univ := norm_integral_le_of_norm_le_const (Qty.bare_bound.mono fun y hy => by
    rw [norm_pow, Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at a
  rw [abs_div, Nat.abs_cast]
  calc _ ≤ 94.4 ^ k / (k.factorial : ℝ) := by gcongr
    _ ≤ exp 94.4 := Real.pow_div_factorial_le_exp _ (by norm_num) k
    _ ≤ exp ((137 : ℕ) * log 2) := exp_le_exp.2 (by push_cast; linarith [log_two_gt_d9])
    _ = 2 ^ 137 := by rw [exp_nat_mul, exp_log two_pos]
def coefInt (k : ℕ) : ℤ := fix 640 ((∫ y, (4 * y) ^ k ∂Qty.bare) / k.factorial)
theorem coef_lt (k : ℕ) : (coefInt k).natAbs < 2 ^ 778 := fix_lt (k := 640) (a := 137) (coef_le k)
theorem coefs_made : Cost.Made 405000 fun c => ∀ E i, i < 512 → Ev E (num i) (coefAt i) (sized 782) c 440000 :=
  have T := consts_made (n := 512) (k := 778) (f := coefInt) fun i _ => coef_lt i
  ⟨_, fun E i h => (ev_toNat (T.spec E i h)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- The last terms of the series. -/
def part (l i : ℕ) : ℕ := (List.range' (512 - i) i).foldr (fun k s => coefAt k + s * (l / 4) / 2 ^ 640) 0
theorem part_succ {l i : ℕ} (h : i < 512) : part l (i + 1) = coefAt (511 - i) + part l i * (l / 4) / 2 ^ 640 := by
  rw [part, List.range'_succ, List.foldr_cons, show 512 - (i + 1) + 1 = 512 - i by omega, show 512 - (i + 1) = 511 - i by omega, part]
theorem part_le {l : ℕ} (h : l ≤ 2 ^ 642) : ∀ i ≤ 512, part l i ≤ i * 2 ^ 778
  | 0, _ => by simp [part]
  | i + 1, hi => by
    have a := part_le h i (by omega)
    have b := scaled_le (x := part l i) (y := l / 4) (Nat.div_le_of_le_mul (h.trans_eq (by norm_num)))
    have d : coefAt (511 - i) ≤ 2 ^ 778 := by have := coef_lt (511 - i); change (coefInt _).toNat ≤ _; generalize 2 ^ 778 = N at *; omega
    rw [part_succ hi, Nat.succ_mul]
    exact (Nat.add_le_add d (b.trans a)).trans_eq (Nat.add_comm ..)
theorem horner_made : Cost.Made 405200 fun g => ∀ E (l i s : ℕ) u w, sized 644 l u → i < 512 → sized 790 s w →
    Ev E (.pair (.pair u (num i)) w) (coefAt (511 - i) + s * (l / 4) / 2 ^ 640) (sized 1500) g 960000 :=
  ⟨_, fun E l i s u w p hi p' => by
    have : Has _ l u := ⟨p⟩; have : Has _ s w := ⟨p'⟩; have : Has (sized 10) i (num i) := ⟨held_lt (k := 9) hi⟩
    have A := ev_at (inferInstance : Ev E (.pair (.pair u (num i)) w) (511 - i) (sized _) _ _) (coefs_made.spec E (511 - i) (by omega))
    exact (inferInstance : Ev E (.pair (.pair u (num i)) w) (coefAt (511 - i) + s * (l / 4) / 2 ^ 640) (sized _) _ _).mono
      (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem _root_.Glaze.Game.Line.massCode : MassCode := by
  refine ⟨upTo 512 (.num 0) horner_made.code, fun E l w p h => ?_, Sized.out.trans (by decide +kernel)⟩
  have fit (i) (hi : i ≤ 512) : sized 790 (part l i) (num (part l i)) :=
    held_lt (k := 789) ((part_le h i hi).trans_lt ((Nat.mul_le_mul_right _ hi).trans_lt (by norm_num)))
  refine (Ev.upTo (n := 512) (x := (0 : ℕ)) (m := 960000) (fun i s => s = num (part l i)) (ev_num 0 1) (fun _ u => u.1) (fun i hi s e => ?_)
    fun s e => ?_).le (by decide +kernel)
  · exact (horner_made.spec E l i _ w s p hi (e ▸ fit i hi.le)).as fun _ u => by rw [u.1, part_succ hi]; rfl
  · rw [e, show massBy l = part l 512 by rw [massBy, part, List.range_eq_range']]
    exact sized_le (by decide) (fit 512 le_rfl)

/-! ## The rise -/
theorem shell_lt (j j' : ZMod 32) : shell j j' < 63 := by
  have := ZMod.val_lt j'; unfold shell; split_ifs <;> omega
theorem shell_made : Cost.Made 200 fun g => ∀ E (s t : ZMod 32 × ZMod 32) u w, shifts s u → shifts t w →
    Ev E (.pair u w) (shell (s.1 + t.1) (s.2 + t.2)) (sized 9) g 500 :=
  ⟨_, fun E s t u w p p' => have : Has _ s u := ⟨p⟩; have : Has _ t w := ⟨p'⟩
    Ev.mono (r := sized _) (by unfold shell; infer_instance) (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ends_made : Cost.Made 3700 fun g => ∀ E s, s < 63 → Ev E (num s) (highEnd s, lowEnd s) (both (int 19) (int 19)) g 11200 :=
  have H := consts_made (n := 63) (k := 15) (f := highEnd) fun i h => by have := (Argument.ends_mem h).2; omega
  have L := consts_made (n := 63) (k := 15) (f := lowEnd) fun i h => by have := (Argument.ends_mem h).1; omega
  ⟨_, fun E s h => (ev_pair (H.spec E s h) (L.spec E s h)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem gain_made : Cost.Made 700 fun g => ∀ E (z : (ℕ × ℤ) × ℤ × ℤ) w, both (both (sized 644) (int 645)) (both (int 19) (int 19)) z w →
    Ev E w (z.1.1 * (z.2.1 * z.1.2.toNat - z.2.2 * (-z.1.2).toNat) / 2 ^ 650 : ℤ) (int 700) g 500000 :=
  ⟨_, fun E z w p => have : Has _ z w := ⟨p⟩
    Ev.mono (r := sized _) inferInstance (fun _ => sized_le (by decide +kernel)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem rise_le {x : Entry} {l : ℕ} {y : (ZMod 32 × ZMod 32) × ℤ} (h : l ≤ 2 ^ 642) (h' : y.2.natAbs ≤ 2 ^ P) : |rise x l y| ≤ 2 ^ 647 := by
  have u := short_le h'
  obtain ⟨⟨a, b⟩, d, e⟩ := Argument.ends_mem (shell_lt (x.j + y.1.1) (x.j' + y.1.2))
  have l' : |(l : ℤ)| ≤ 2 ^ 642 := by rw [Nat.abs_cast]; exact_mod_cast h
  refine abs_div_le (by positivity) ?_
  generalize short y.2 = z at *
  generalize highEnd _ = H at *
  generalize lowEnd _ = L at *
  rw [abs_mul, show (2 : ℤ) ^ 647 * 2 ^ 650 = 2 ^ 642 * (2 ^ 15 * 2 ^ 640) by rw [← pow_add, ← pow_add, ← pow_add]]
  refine mul_le_mul l' ?_ (abs_nonneg _) (by positivity)
  generalize (2 : ℤ) ^ 640 = S at *
  rw [abs_le] at u ⊢
  rcases le_total 0 z with s | s
  · rw [max_eq_left s, max_eq_right (by omega)]; constructor <;> nlinarith
  · rw [max_eq_right s, max_eq_left (by omega)]; constructor <;> nlinarith
theorem _root_.Glaze.Game.Line.riseCode : RiseCode :=
  ⟨_, fun E x l y w h h' p => by
    have S := ev_at ((rd (y := (x.j, x.j')) (.comp .snd (.comp .fst .fst)) 5 p.1.1.2).via (rd (.comp .fst .snd) 3 p.2.1)
      (shell_made.spec E (x.j, x.j') y.1)) (ends_made.spec E _ (shell_lt ..))
    have U := (rd (E := E) (v := w) (.comp .snd .snd) 3 p.2.2).comp fun u q => short_made.spec E _ u q h'
    have G := (ev_pair (ev_pair (rd (.comp .snd .fst) 3 p.1.2) U) S).comp (gain_made.spec E _)
    simp only [Int.toNat_eq_max] at G
    exact (Ev.tight (e := rise x l y) G ((fits (rise_le h h')).trans (by decide))).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩

end Glaze.Game.Line.Cheater
