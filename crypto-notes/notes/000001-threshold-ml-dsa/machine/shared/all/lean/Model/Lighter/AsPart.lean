import Model.Lighter.AsCast
import Model.Lighter.AsPart1
/-! One part on the grid. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500
theorem e0_pos' : 0 < e0 := by unfold e0; grind

theorem ev_sq {g : GSeq} {n : Nat} {F : Nat → (Nat → ℝ) → ℝ} {a e : ℝ} (h : NormEv g n 1 F a) (he : 0 < e) :
    Ev fun N => g.E n N (fun y => F N y * F N y) ≤ (a + e) * (a + e) :=
  (h (a + e) (by grind)).mono fun N hN => by simpa only [pow21] using hN

theorem ev_ab {x : Nat → ℝ} {m z e : ℝ} (h : IsLim x m) (hm : ab m ≤ z) (he : 0 < e) : Ev fun N => ab (x N) ≤ z + e := by
  have := le_ab m
  exact ((lim_ev_le h (c := z + e) (by grind)).and (lim_ev_ge h (c := -(z + e)) (by grind))).mono fun N hN => ab_le hN.1 (by grind)

/-- A slack η with l (r + η)² ≤ l r² + e². -/
theorem slack {l r e : ℝ} (hl : 1 ≤ l) (hr : 0 ≤ r) (he : 0 < e) : ∃ η, 0 < η ∧ l * ((r + η) * (r + η)) ≤ l * (r * r) + e * e := by
  have d0 : 0 < l * (2 * r + 1) + e * e := by
    have := mul_pos' (show 0 < l by grind) (show 0 < 2 * r + 1 by grind); have := sq_nn e; grind
  have ee := mul_pos' he he
  have i := Noise.inv_pos' d0
  have m := Field.mul_inv_cancel (a := l * (2 * r + 1) + e * e) (by grind)
  generalize (l * (2 * r + 1) + e * e)⁻¹ = j at *
  have lp := mul_nonneg' (show 0 ≤ l by grind) (show 0 ≤ 2 * r + 1 by grind)
  have h0 := mul_pos' ee i
  have h1 : e * e * j ≤ 1 := by have := mul_nonneg' lp (Std.le_of_lt i); grind
  have h2 : l * (2 * r + 1) * j ≤ 1 := by grind
  refine ⟨e * e * j, h0, ?_⟩
  have h3 := mul_le_left (Std.le_of_lt ee) h2
  have h4 := mul_le_left (mul_nonneg' (show 0 ≤ l by grind) (Std.le_of_lt h0)) h1
  have h5 : e * e * (l * (2 * r + 1) * j) = l * (2 * r + 1) * (e * e * j) := by grind
  rw [h5] at h3
  generalize e * e * j = η at *
  grind

theorem ev_part {p : Part} {L : Rat} (h : p.Ok L) {κ τ : Bool → Rat} {f r z Bt : Rat} {s : Nat → Rat} (P : p.Poly L κ τ f r z Bt s)
    {ν : Bool → Nat → Int} (hs : ∀ j, Supp p.n (ν j)) (hn : ∀ a j, a < 32 → p.ipb a (p.dh L (ν j)) (p.dh L (ν j)) ≤ ofRat Bt)
    (hB : 0 ≤ ofRat Bt)
    {l m : Bool → Rat} {l' m' ro : Rat} (hr : 0 ≤ ofRat r) (hc : ∀ lv, CutAt (32 * Bt) (l lv) (m lv)) (hc' : CutAt (32 * Bt) l' m') (hro : 0 ≤ ofRat ro)
    (hl : ofRat l' * (ofRat r * ofRat r) + ofRat (κ false) * ofRat (κ false) * ofRat m' ≤ ofRat ro * ofRat ro) (b : Pat) :
    Ev fun N => PartAt ν b N P (fun lv => ofRat (l lv)) (fun lv => ofRat (m lv)) (ofRat ro) := by
  have e := e0_pos'
  have hd : 0 < p.d := by have := h.size.2.2.1; unfold Part.d; omega
  have q1 := sel_sq hd hn b
  have q2 : sumTo p.n (fun i => p.dh L (selI p.d ν b) i * p.dh L (selI p.d ν b) i) ≤ ofRat (32 * Bt) := by
    have c : ((cnt b : Nat) : ℝ) ≤ ((32 : Nat) : ℝ) := Noise.cast_le (cnt_le b)
    rw [Real.ofRat_mul]
    exact Std.le_trans q1 (mul_le_right hB c)
  have l1 : (1 : ℝ) ≤ ofRat l' := Real.ofRat_le.2 hc'.1
  have l2 : ∀ lv, (0 : ℝ) ≤ ofRat (l lv) := fun lv => Std.le_trans (by grind) (show (1 : ℝ) ≤ _ from Real.ofRat_le.2 (hc lv).1)
  obtain ⟨η, η0, hη⟩ := slack l1 hr e
  have sh := P.shift (cnt b) (cnt_le b) (fun i => -p.dh L (selI p.d ν b) i)
    (Std.le_trans (Std.le_of_eq (sumTo_congr fun i _ => by grind)) q1)
  have es : ∀ y : Nat → ℝ, (fun i => y i + -p.dh L (selI p.d ν b) i) = sub p L ν b y := fun y => by
    funext i; unfold sub; grind
  simp only [es] at sh
  obtain ⟨sh1, mm, sh2, sh3⟩ := sh
  refine ((P.tail.and ((ev_cut (p.gr L) p.n _ (hc false) q2).and ((ev_cut (p.gr L) p.n _ (hc true) q2).and (ev_cut (p.gr L) p.n _ hc' q2)))).and
    ((ev_sq P.rest η0).and ((ev_sq P.l2.1 e).and ((ev_ab (z := 0) P.l2.2 (by rw [ab_of_nonneg (Std.le_refl _)]; exact Std.le_refl _) e).and
      ((ev_sq sh1 e).and (ev_ab sh2 sh3 (mul_pos' e e))))))).mono fun N ⟨⟨t, c0, c1, c'⟩, r0, f0, f1, s0, s1⟩ => ?_
  have pc : ∀ lv, Pcs (E1p p L N) (vis p.d b) P.J (fun j => P.F j N) (P.q lv) (P.t lv) (P.T lv) (ofRat (κ lv)) (ofRat (τ lv)) := fun lv =>
    ⟨(p.gr L).mean_E _ N, (p.gr L).E_merge _ N _, fun j hj => (P.pos lv j hj).1, fun j hj => (P.pos lv j hj).2.1,
      fun j hj => (P.pos lv j hj).2.2, P.sum_t lv, P.sum_T lv, t lv⟩
  have M0 : ∀ y, 0 ≤ Mv p.n (p.dh L (selI p.d ν b)) y := fun y => Std.le_of_lt (exp_pos _)
  have cc : ∀ lv, E1p p L N (fun y => iv (ofRat (l lv) < Mv p.n (p.dh L (selI p.d ν b)) y) *
      (Mv p.n (p.dh L (selI p.d ν b)) y * Mv p.n (p.dh L (selI p.d ν b)) y)) ≤ ofRat (m lv) ∧
      E1p p L N (fun y => iv (ofRat (l lv) < Mv p.n (p.dh L (selI p.d ν b)) y) * Mv p.n (p.dh L (selI p.d ν b)) y) ≤ ofRat (m lv) :=
    fun lv => by cases lv; exact c0; exact c1
  have m0 : 0 ≤ ofRat m' := Std.le_trans ((Pos.of_mean (pc false).mean).nonneg fun y => mul_nonneg' (iv_01 _).1 (M0 y)) c'.2
  have km := mul_nonneg' (sq_nn (ofRat (κ false))) m0
  have re := mul_nonneg' hro (Std.le_of_lt e)
  have r1 : ofRat l' * E1p p L N (fun y => Fr N P y * Fr N P y) ≤ ofRat l' * (ofRat r * ofRat r) + e0 * e0 :=
    Std.le_trans (mul_le_left (by grind) r0) hη
  have r2 : 0 ≤ E1p p L N (fun y => Fr N P y * Fr N P y) := (Pos.of_mean (pc false).mean).nonneg fun y => sq_nn _
  refine ⟨pc, fun lv => ?_, fun lv => ?_, ?_, ?_, ⟨f0, by rw [AddCommMonoid.zero_add] at f1; exact f1⟩, s0, s1⟩
  · exact Std.le_trans (translate h hs b N (Φ := fun y => 1 - iv (gd b N P lv y)) fun y => by have := (iv_01 (gd b N P lv y)).2; grind)
      (EM_bad (pc lv) M0 (l2 lv) (cc lv).2)
  · exact Std.le_trans (translate h hs b N (Φ := Xl b N P lv) (pc lv).Xs_nonneg) (EM_Xs (pc lv) M0 (l2 lv) (cc lv).1)
  · have a := Std.le_trans (translate h hs b N (Φ := fun y => iv (gd b N P false y) *
        (Ga (E1p p L N) (vis p.d b) (Fr N P) y * Ga (E1p p L N) (vis p.d b) (Fr N P) y)) fun y => mul_nonneg' (iv_01 _).1 (sq_nn _))
      (EM_sq (pc false) M0 (by grind) c'.2 (Fr N P)
        fun y => (pc false).Ga_part (a := P.J0) (m := P.J - P.J0) (by have := P.hJ; omega) y)
    simp only [← Semiring.mul_assoc (inI _ _ _ _ _ _)] at a
    refine Std.le_trans a ?_
    generalize E1p p L N _ = u at *
    grind
  · have := mul_le_right r2 l1
    generalize E1p p L N _ = u at *
    grind
end Lighter.As
