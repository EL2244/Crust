import Glaze.Vole.Proof.Relation
/-! # Counts, degrees and the slack -/
noncomputable section
namespace Glaze.Vole.Relation
open Finset MvPolynomial
open Glaze.Samples (P)

def Deg (n : ℕ) (p : MvPolynomial Place (ZMod P)) : Prop := p.totalDegree ≤ n
variable {n m : ℕ} {p q : MvPolynomial Place (ZMod P)}
theorem Deg.mono (h : Deg n p) (e : n ≤ m) : Deg m p := h.trans e
theorem Deg.add (h : Deg n p) (h' : Deg n q) : Deg n (p + q) := (totalDegree_add p q).trans (max_le h h')
theorem Deg.neg (h : Deg n p) : Deg n (-p) := (totalDegree_neg p).trans_le h
theorem Deg.sub (h : Deg n p) (h' : Deg n q) : Deg n (p - q) := sub_eq_add_neg p q ▸ h.add h'.neg
theorem Deg.mul (h : Deg n p) (h' : Deg m q) : Deg (n + m) (p * q) := (totalDegree_mul p q).trans (add_le_add h h')
theorem Deg.pow (h : Deg n p) (k : ℕ) : Deg (k * n) (p ^ k) := (totalDegree_pow p k).trans (Nat.mul_le_mul_left k h)
theorem Deg.sum {ι : Type} {s : Finset ι} {f : ι → MvPolynomial Place (ZMod P)} (h : ∀ i, Deg n (f i)) : Deg n (∑ i ∈ s, f i) := totalDegree_finsetSum_le fun i _ => h i
theorem Deg.prod {ι : Type} {s : Finset ι} {f : ι → MvPolynomial Place (ZMod P)} (h : ∀ i, Deg 1 (f i)) : Deg #s (∏ i ∈ s, f i) :=
  (totalDegree_finsetProd s f).trans ((sum_le_card_nsmul s _ 1 fun i _ => h i).trans_eq (by simp))
theorem Deg.int (z : ℤ) : Deg 0 z := (map_intCast (C : ZMod P →+* MvPolynomial Place (ZMod P)) z ▸ totalDegree_C _).le
theorem Deg.X (i : Place) : Deg 1 (X i) := (totalDegree_X i).le
theorem Deg.num (k : ℕ) [k.AtLeastTwo] (i : ℕ) : Deg 0 ((OfNat.ofNat k : MvPolynomial Place (ZMod P)) ^ i) := by
  simpa using (Deg.int (OfNat.ofNat k)).pow i
theorem Deg.scale (h : Deg 0 p) (h' : Deg n q) : Deg n (p * q) := (h.mul h').mono (by omega)
theorem deg_late {k} (p : Fin k → Late) : Deg 1 (late X p) := .sum fun _ => (Deg.num 19 _).scale (.X _)
theorem deg_a (t) : Deg 1 (a X t) := .sum fun _ => (Deg.num 19 _).scale (.X _)
theorem deg_kappa (k) : Deg 1 (kappa X k) := by
  simp only [kappa]; split_ifs
  exacts [.sum fun _ => (Deg.num 19 _).scale (.X _), .sum fun _ => (Deg.num 11 _).scale (.X _), by simp [Deg], .neg (.sum fun _ => (Deg.num 11 _).scale (.X _))]
theorem deg_key (x : Public) (i) : Deg 1 (key x X i) := by
  refine Fin.lastCases ?_ (fun m => ?_) i <;> simp only [key, Fin.snoc_last, Fin.snoc_castSucc]
  · exact deg_late _
  · exact .sum fun t => (Deg.int _).scale (by split_ifs; exacts [deg_kappa _, (deg_kappa _).neg])
theorem deg_read (T) : Deg 10 (read X T) := by
  have is (s : Fin 2) (j : Fin 32) : Deg 5 (∏ i : Fin 5, if j.val.testBit i then X (.inl (.index s i)) else 1 - X (.inl (.index s i))) :=
    Deg.prod fun i => by split_ifs; exacts [.X _, .sub (by simp [Deg]) (.X _)]
  exact .sum fun _ => .sum fun _ => (Deg.int _).scale ((is _ _).mul (is _ _))
theorem deg_radius (x : Public) : Deg 10 (radius x X) := (deg_read _).add ((deg_late _).mono (by norm_num))
theorem deg_score (x : Public) : Deg 11 (form x .score) := by
  have s : Deg 1 (slack X) := .sum fun i => Deg.scale (by split_ifs; exacts [by simpa using Deg.num 847257545 1, .num 19 _]) (.X _)
  exact ((((Deg.int _).mono (by norm_num)).sub ((Deg.X _).mono (by norm_num))).add ((Deg.int _).mono (by norm_num)) |>.add
    (((Deg.int _).scale (deg_radius x)).mul (deg_late _))).sub (s.mono (by norm_num))
theorem degrees (x : Public) (l : Law) : Deg 19 (form x l) := by
  have up {n p} (h : Deg n p) (e : n ≤ 19 := by norm_num) : Deg 19 p := h.mono e
  cases l with
  | range p =>
    have small : ∀ p r, radix p = some r → r.2 ≤ 19 := by decide +kernel
    simp only [form, law]
    rcases e : radix p with _ | r
    · simp [Deg]
    · exact up (Deg.prod fun _ => (Deg.X _).sub ((Deg.int _).mono zero_le_one)) ((card_range _).trans_le (small p r e))
  | norm => exact ((up (.sum fun _ => (deg_a _).pow 2)).add (up (deg_late _))).sub (up (.num 4101 2))
  | high => exact ((up (deg_read _)).sub (up (deg_radius x))).sub (up (deg_late _))
  | rest => exact ((up ((Deg.int _).pow 2)).sub (up (.sum fun _ => (deg_key x _).pow 2))).sub (up (deg_late _))
  | room => exact ((up (Deg.scale (by simpa using Deg.num 2 1) (deg_late _))).sub (up (deg_late _))).sub (up (deg_late _))
  | cut => exact ((up (.sum fun _ => (deg_key x _).mul (.sum fun _ => (Deg.int _).scale (deg_a _)))).sub (up ((Deg.num 19 5).scale (deg_late _)))).sub (up (deg_late _))
  | score => exact up (deg_score x)
  | link j => exact ((up (.X _)).add (up ((Deg.int _).scale (.X _)))).sub (up (.int _))

theorem range_iff (x : Public) (z : Place → ℤ) {p r} (e : radix p = some r) : law x z (.range p) = 0 ↔ r.1 ≤ z p ∧ z p < r.1 + r.2 := by
  simp only [law, e, Option.elim_some, prod_eq_zero_iff, mem_range, sub_eq_zero, Int.cast_id]
  exact ⟨fun ⟨i, hi, h⟩ => by omega, fun h => ⟨(z p - r.1).toNat, by omega, by omega⟩⟩
/-- The digits of a slack. -/
def slackDigit (s : ℤ) (i : Fin 8) : ℤ := let top := max (-2) (min 2 ((s + 423628772) / 847257545))
  if i = 7 then top else (s - 847257545 * top + 446935869) / 19 ^ i.val % 19 - 9
theorem table : Table := by
  have lo := Real.log_two_gt_d9; have hi := Real.log_two_lt_d9
  refine ⟨by decide +kernel, degrees, deg_score, Int.ceil_eq_iff.2 ⟨?_, ?_⟩, fun s => ⟨fun h => ?_, ?_⟩, ?_, by norm_num⟩
  · rw [lt_div_iff₀ (by positivity)]; push_cast; linarith
  · rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  · refine ⟨fun p => match p with | .inr (.inr (.slack i)) => slackDigit s i | _ => 0, fun i => (range_iff _ _ rfl).2 ?_, ?_⟩
    · by_cases e : i = 7 <;> simp only [slackDigit, e, if_true, if_false] <;> omega
    · rw [abs_le] at h
      have r : 0 ≤ s - 847257545 * max (-2) (min 2 ((s + 423628772) / 847257545)) + 446935869 ∧
        s - 847257545 * max (-2) (min 2 ((s + 423628772) / 847257545)) + 446935869 < 893871739 := by omega
      simp [slack, slackDigit, Fin.sum_univ_eight]
      generalize max (-2) (min 2 ((s + 423628772) / 847257545)) = top at r ⊢
      obtain ⟨y, hy⟩ : ∃ y, y = s - 847257545 * top + 446935869 := ⟨_, rfl⟩
      rw [← hy] at r ⊢
      have e (n : ℤ) (hn : 0 ≤ n) : y / (n * 19) = y / n / 19 := (Int.ediv_ediv_of_nonneg hn).symm
      rw [show y / 47045881 = _ from e 2476099 (by norm_num), show y / 2476099 = _ from e 130321 (by norm_num), show y / 130321 = _ from e 6859 (by norm_num),
        show y / 6859 = _ from e 361 (by norm_num), show y / 361 = _ from e 19 (by norm_num)]
      omega
  · rintro ⟨z, h, rfl⟩
    have h (i) := (range_iff _ _ rfl).1 (h i)
    have := h 0; have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6; have := h 7
    simp [slack, Fin.sum_univ_eight, abs_le] at *; omega
  · unfold unit; rw [← mul_div_assoc, div_le_iff₀ (by norm_num)]; linarith

end Glaze.Vole.Relation
