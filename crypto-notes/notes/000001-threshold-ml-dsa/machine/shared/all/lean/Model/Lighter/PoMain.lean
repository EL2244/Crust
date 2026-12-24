import Model.Lighter.PoCoef
import Model.Lighter.PoShift
import Model.Lighter.PoMain1
/-! From the checks to the polynomial side of a part. -/
set_option exponentiation.threshold 700
namespace Lighter.Po
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Rej.Num Rej.Num.NumSAux Rej.PiecesAux
variable {p : Part} {L : Rat} {x : Cert}
noncomputable def FJ (p : Part) (L : Rat) (x : Cert) (M j N : Nat) (y : Nat → ℝ) : ℝ :=
  if j < 80 * x.rows.length then lowF p.n p.U (p.ct L M) x j y
  else p.LL L N y - 1 - sumTo x.rows.length fun k => lowK p.n p.U (p.ct L M) x k y
theorem row_facts {n k : Nat} (h : x.rowsOk n k = true) : x.R (k + 1) ≤ 80 ∧
    (∀ r l, r < x.R (k + 1) → k < x.rows.length → okP n (k + 1) r ((cpN (x.e.take 80) (k + 1)).getD r 0) (x.ent l (k * 80 + r)) = true) ∧
    sqOk n (k + 1) (sumTo (x.R (k + 1)) fun r => dfact r * (n / (k + 1)) ^ (x.R (k + 1) - r) * (cpN (x.e.take 80) (k + 1)).getD r 0)
      ((n / (k + 1)) ^ x.R (k + 1) * 2 ^ (200 * (k + 1))) (x.low.getD k 0) = true := by
  simp only [Cert.rowsOk, rowOk, Bool.and_eq_true, List.all_eq_true, force_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1 := Nat.le_of_ble_eq_true h1
  refine ⟨h1, fun r l hr hk => ?_, h3⟩
  have hr : r < (x.rows.getD k []).length := hr
  have a := h2 ((x.rows.getD k []).getD r (dflt, dflt), r) (by
    rw [List.mk_mem_zipIdx_iff_getElem?, List.getD_eq_getElem?_getD (l := x.rows.getD k []), List.getElem?_eq_getElem hr]; rfl)
  rw [Cert.ent, if_pos (by omega), show (k * 80 + r) % 80 = r by omega, show (k * 80 + r) / 80 = k by omega]
  cases l
  · exact a.1
  · exact a.2
theorem R_le (h3 : ∀ k, k < x.rows.length → x.rowsOk p.n k = true) (k : Nat) : x.R (k + 1) ≤ 80 := by
  by_cases h : k < x.rows.length
  · exact (row_facts (h3 k h)).1
  · rw [R_far x (by omega)]; omega
theorem rest_facts {n : Nat} (h : x.restOk n = true) : 1 ≤ x.rows.length ∧ x.rows.length ≤ n ∧ 1 ≤ x.t0 ∧ 1 ≤ x.t1 ∧ ∀ k, x.R (k + 1) ≤ x.e.length := by
  simp only [Cert.restOk, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, _⟩, _⟩ := h
  refine ⟨h2, by omega, h5, h6, fun k => ?_⟩
  by_cases c : k < x.rows.length
  · refine h7 _ ?_
    rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c]; exact List.getElem_mem c
  · rw [R_far x (by omega)]; omega
theorem ent_dflt (l : Bool) {j : Nat} (h : j < 80 * x.rows.length) (d : ¬ j % 80 < x.R (j / 80 + 1)) : x.ent l j = dflt := by
  have d : (x.rows.getD (j / 80) []).length ≤ j % 80 := Nat.le_of_not_lt d
  rw [Cert.ent, if_pos h, List.getD_eq_getElem?_getD (l := x.rows.getD (j / 80) []), List.getElem?_eq_none d]
  cases l <;> rfl
theorem ent_pos (h3 : ∀ k, k < x.rows.length → x.rowsOk p.n k = true) (h4 : x.restOk p.n = true) (l : Bool) (j : Nat) :
    0 < (x.ent l j).1 ∧ 0 < (x.ent l j).2.2.2 := by
  by_cases a : j < 80 * x.rows.length
  · by_cases d : j % 80 < x.R (j / 80 + 1)
    · have o := (row_facts (h3 (j / 80) (by omega))).2.1 _ l d (by omega)
      rw [show j / 80 * 80 + j % 80 = j by omega] at o
      simp only [okP, Bool.and_eq_true, Nat.ble_eq] at o
      exact ⟨o.1.1.1, o.1.2⟩
    · rw [ent_dflt l a d]; decide
  · have := rest_facts h4
    rw [Cert.ent, if_neg a]
    cases l
    · exact ⟨Nat.one_pos, this.2.2.1⟩
    · exact ⟨Nat.one_pos, this.2.2.2.1⟩
theorem tail_one (h : p.Ok L) {M : Nat} (hc : Coef (p.ct L M) x.e x.tail.tl) (h3 : ∀ k, k < x.rows.length → x.rowsOk p.n k = true)
    (h4 : x.restOk p.n = true) (rem : NormEv (p.gr L) p.n 1 (fun N y => p.LL L N y - 1 - sumTo x.rows.length fun k => lowK p.n p.U (p.ct L M) x k y)
      ((x.hb : ℝ) / 2 ^ 300)) (l : Bool) (j : Nat) :
    Ev fun N => (p.gr L).E p.n N (fun y => FJ p L x M j N y ^ (2 * (x.ent l j).1))
      ≤ (TN (x.ent l j) : ℝ) / 2 ^ 420 * (((x.ent l j).2.2.2 : ℝ) / 2 ^ 100) ^ (2 * (x.ent l j).1) := by
  have pos := ent_pos h3 h4 l j
  have sp := TN_spec (x.ent l j) pos.2
  by_cases a : j < 80 * x.rows.length
  · by_cases d : j % 80 < x.R (j / 80 + 1)
    · have o := (row_facts (h3 (j / 80) (by omega))).2.1 _ l d (by omega)
      rw [show j / 80 * 80 + j % 80 = j by omega] at o
      have b := (rest_facts h4).2.2.2.2 (j / 80)
      simp only [FJ, lowF, if_pos a, if_pos d]
      exact term_ev (Part.hada h) hc _ (by omega) (by omega) o
    · refine ev_of_forall (fun N => Std.le_trans (Std.le_of_eq ?_) (Std.le_trans (even_pow_nonneg _ _) sp))
      simp only [FJ, lowF, if_pos a, if_neg d]
      rw [((p.gr L).mean_E p.n N).const, show 2 * (x.ent l j).1 = (2 * (x.ent l j).1 - 1) + 1 by omega, Semiring.pow_succ, Semiring.mul_zero]
  · have e : x.ent l j = (1, x.hb + 1, 300, if l then x.t1 else x.t0) := if_neg a
    rw [e] at sp ⊢
    refine (rem (((x.hb + 1 : Nat) : ℝ) / 2 ^ 300) ?_).mono (fun N u => ?_)
    · have i := Noise.inv_pos' (two_pos' 300)
      rw [Noise.cast_add _ 1, Noise.cast_one, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      generalize ((2 : ℝ) ^ 300)⁻¹ = w at *
      grind
    · simp only [FJ, if_neg a]
      exact Std.le_trans u sp
theorem FJ_tail (h3 : ∀ k, k < x.rows.length → x.rowsOk p.n k = true) (M a K N : Nat) (hK : a + K = x.rows.length) (y : Nat → ℝ) :
    sumTo (80 * K + 1) (fun j => FJ p L x M (80 * a + j) N y) = sumTo K (fun k => lowK p.n p.U (p.ct L M) x (a + k) y)
      + (p.LL L N y - 1 - sumTo x.rows.length fun k => lowK p.n p.U (p.ct L M) x k y) := by
  rw [sumTo_succ, ← low_sum x a K (R_le h3), FJ, if_neg (by omega)]
  congr 1
  exact sumTo_congr fun j hj => if_pos (by omega)

theorem poly_of (h : p.Ok L) (c : Cert) {H : Nat} {m : List Nat} {κ τ : Bool → Rat} {f r z Bt : Rat} {s : Nat → Rat}
    (hm : mom p H = m) (h1 : coefOk p L m c.e = true) (h2 : tailOk p L p.zb c.e.length c.tail = true)
    (h3 : ∀ k, k < c.rows.length → c.rowsOk p.n k = true) (h4 : c.restOk p.n = true) (h5 : c.sumsOk κ τ f r = true)
    (h6 : c.shiftsOk p.n Bt z s = true)
    (h7 : (∀ l, 0 ≤ κ l ∧ 0 ≤ τ l) ∧ 0 ≤ f ∧ 0 ≤ r ∧ 0 ≤ z ∧ 0 ≤ Bt ∧ ∀ k, k < 33 → 0 ≤ s k) : Nonempty (p.Poly L κ τ f r z Bt s) := by
  obtain ⟨M0, h0⟩ := Part.trunc h (ε := ((1 : Nat) : ℝ) / 2 ^ 300) (by
    rw [Noise.cast_one, Field.div_eq_mul_inv, Semiring.one_mul]; exact Noise.inv_pos' (two_pos' 300))
  have hc := coef_of h hm h1 h2 (M0 + 160)
  have ha := Part.hada h
  have cu := Part.cut_ct p L (M0 + 160)
  have rem := rem_norm ha hc cu (by omega) (p.gr L) h4 (R_le h3) (h0 (M0 + 160) (by omega))
  have rf := rest_facts h4
  have low : ∀ k, k < c.rows.length → NormEv (p.gr L) p.n 1 (fun _ => lowK p.n p.U (p.ct L (M0 + 160)) c k) ((c.low.getD k 0 : ℝ) / 2 ^ 300) :=
    fun k hk => low_norm ha hc _ (by omega) (by omega) (rf.2.2.2.2 k) (R_le h3 k) (row_facts (h3 k hk)).2.2
  simp only [Cert.sumsOk, Bool.and_eq_true, List.all_cons, List.all_nil] at h5
  obtain ⟨⟨⟨⟨a0, b0⟩, ⟨a1, b1⟩, _⟩, cf⟩, cr⟩ := h5
  simp only [Cert.shiftsOk, List.all_eq_true, List.mem_range] at h6
  refine ⟨{
    J := c.J, J0 := 80, F := FJ p L c (M0 + 160), F0 := main p.n p.U (p.ct L (M0 + 160)) (c.R 1), q := fun l j => (c.ent l j).1,
    t := fun l j => ((c.ent l j).2.2.2 : ℝ) / 2 ^ 100, T := fun l j => (TN (c.ent l j) : ℝ) / 2 ^ 420,
    hJ := by have := rf.1; rw [Cert.J]; omega
    pos := fun l j _ => ⟨(ent_pos h3 h4 l j).1, by
      rw [Field.div_eq_mul_inv]; exact mul_pos' (Noise.cast_pos (ent_pos h3 h4 l j).2) (Noise.inv_pos' (two_pos' 100)), dv_nn _ _⟩
    sum_t := fun l => by rw [sum_div]; cases l; exact le_rat (h7.1 _).1 a0; exact le_rat (h7.1 _).1 a1
    sum_T := fun l => by rw [sum_div]; cases l; exact le_rat (h7.1 _).2 b0; exact le_rat (h7.1 _).2 b1
    split := fun N y => by
      have a := FJ_tail (L := L) h3 (M0 + 160) 0 c.rows.length N (Nat.zero_add _) y
      simp only [Nat.mul_zero, Nat.zero_add] at a
      rw [Cert.J, a]; grind
    main := fun N y => by
      have a := low_block (n := p.n) (U := p.U) (c := p.ct L (M0 + 160)) c (R_le h3 0) y
      simp only [Nat.zero_mul, Nat.zero_add] at a
      refine Eq.trans (sumTo_congr fun j hj => if_pos (by have := rf.1; omega)) a
    loc := fun j N y y' e => by
      have q : ∀ k m, piece p.n p.U (p.ct L (M0 + 160)) k m y = piece p.n p.U (p.ct L (M0 + 160)) k m y' := fun k m => piece_loc ha k m e
      have w : p.LL L N y = p.LL L N y' := by
        unfold Part.LL; congr 1; funext u; exact prodTo_congr fun i hi => by rw [e i hi]
      simp only [FJ, lowF, lowK, q, w]
    tail := ((ev_forall_lt c.J fun j _ => tail_one h hc h3 h4 rem false j).and
      (ev_forall_lt c.J fun j _ => tail_one h hc h3 h4 rem true j)).mono fun N u l j hj => by cases l; exact u.1 j hj; exact u.2 j hj
    l2 := ⟨(low 0 rf.1).mono (le_rat h7.2.1 cf), main_mean ha cu.1 _ _⟩
    rest := ?_
    shift := fun k hk δ hδ => shift_of ha hc (rf.2.2.2.2 0) _ Bt.den_pos (h7.2.2.2.2.2 k (by omega)) h7.2.2.2.1 (h6 k (by omega)) δ ?_ }⟩
  · have a := normEv_sumTo (g := p.gr L) (n := p.n) (q := 1) (by decide) (c.rows.length - 1)
      (F := fun k _ => lowK p.n p.U (p.ct L (M0 + 160)) c (k + 1)) (a := fun k => (c.low.getD (k + 1) 0 : ℝ) / 2 ^ 300)
      (fun k _ => dv_nn _ _) (fun k hk => low (k + 1) (by omega))
    rw [sum_div] at a
    have b := rem.add (by decide) (dv_nn _ _) (dv_nn _ _) a
    rw [add_div] at b
    refine (b.mono (le_rat h7.2.2.1 cr)).congr fun N y => ?_
    have u := FJ_tail (L := L) h3 (M0 + 160) 1 (c.rows.length - 1) N (by have := rf.1; omega) y
    rw [show c.J - 80 = 80 * (c.rows.length - 1) + 1 by have := rf.1; rw [Cert.J]; omega]
    simp only [Nat.mul_one, Nat.add_comm 1] at u
    rw [u]; grind
  · have e : ofRat Bt * (Bt.den : ℝ) = ((Bt.num.toNat : Nat) : ℝ) := rat_den h7.2.2.2.2.1
    have := mul_le_right (Noise.cast_nonneg (K := ℝ) Bt.den) hδ
    rw [Noise.cast_mul, ← e]; grind
theorem poly_at (h : p.Ok L) (c : Cert) {H n : Nat} {m : List Nat} {κ τ : Bool → Rat} {f r z Bt : Rat} {s : Nat → Rat} (hn : p.n = n)
    (hm : mom p H = m) (h1 : coefOk p L m c.e = true) (h2 : tailOk p L p.zb c.e.length c.tail = true)
    (h3 : ∀ k, k < c.rows.length → c.rowsOk n k = true) (h4 : c.restOk n = true) (h5 : c.sumsOk κ τ f r = true)
    (h6 : c.shiftsOk n Bt z s = true)
    (h7 : (∀ l, 0 ≤ κ l ∧ 0 ≤ τ l) ∧ 0 ≤ f ∧ 0 ≤ r ∧ 0 ≤ z ∧ 0 ≤ Bt ∧ ∀ k, k < 33 → 0 ≤ s k) : Nonempty (p.Poly L κ τ f r z Bt s) := by
  subst hn; exact poly_of h c hm h1 h2 h3 h4 h5 h6 h7
end Lighter.Po
