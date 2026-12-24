import Model.Lighter.AsNear2
/-! Means and norms of the kernels. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500
variable {R : Row} {C : Num} {ν : Sh} {p : Nat → ℝ} {A A' : Acc} {ok : Nat → XI → Prop} {N : Nat} {v : Vs} {b : Pat}

theorem lim_om (b : Pat) (s : Nat → ℝ) (T : Nat) (α : Nat → Nat → ℝ) (B : Nat → XR) {a : Nat} (ha : a < 32) :
    IsLim (fun N => EE R N (om R b s T α B a)) (if (b a).isSome then s a else sumTo T fun t => α a t * 1) := by
  unfold om
  split
  · exact lim_congr (IsLim.const _) (ev_of_forall fun N => ((mean_EE R N).const _).symm)
  · refine lim_congr (lim_sumTo T (x := fun N t => α a t * EE R N (Kc R a (B t))) fun t _ => IsLim.smul _ (lim_Kc R ha _))
      (ev_of_forall fun N => ?_)
    rw [lin_sumTo (mean_EE R N).toLinExp]
    exact sumTo_congr fun t _ => ((mean_EE R N).smul _ _).symm
theorem chb_nonneg (a : Nat) (u w : XR) : 0 ≤ R.chb a u w := by
  have c : ∀ x, 0 ≤ cosh x := fun x => by
    have := exp_pos x; have := exp_pos (-x); unfold cosh; grind
  exact mul_nonneg' (prodTo_nonneg fun _ _ => c _) (prodTo_nonneg fun _ _ => c _)
theorem sq_Kc {a : Nat} (ha : a < 32) (u : XR) {c : ℝ} (hc : 0 ≤ c) (h : R.chb a u u ≤ c * c) : Sq (EE R) (Kc R a u) c :=
  ⟨hc, leEv_of_lim (lim_Kc_sq R ha u) h⟩
theorem sq_Kc_sub {a : Nat} (ha : a < 32) (u : XR) {x : ℝ} (hx : 0 ≤ x) (h : R.chb a u u ≤ 1 + x) :
    Sq (EE R) (fun y => Kc R a u y - 1) (sqrt x) :=
  ⟨(sqrt_spec hx).1, (leEv_sub_one (mean_EE R) (leEv_of_lim (lim_Kc_sq R ha u) h) (lim_Kc R ha u)).mono
    (by rw [(sqrt_spec hx).2]; grind)⟩

section
variable (h1 : R.p1.Ok R.L) (h2 : R.p2.Ok R.L) (b : Pat) (s : Nat → ℝ) (T : Nat) (α : Nat → Nat → ℝ) (B : Nat → XR)
include h1 h2
theorem lim_Om : IsLim (fun N => EE R N fun y => prodTo 32 fun a => om R b s T α B a y)
    (prodTo 32 fun a => if (b a).isSome then s a else sumTo T fun t => α a t * 1) :=
  lim_congr (lim_prodTo 32 (x := fun N a => EE R N (om R b s T α B a)) fun _ ha => lim_om b s T α B ha)
    (ev_of_forall fun N => (EE_prod h1 h2 N _ fun a _ => loc_om R b s T α B a).symm)
theorem le_Om {c : Nat → ℝ} (hc : ∀ a, a < 32 → 0 ≤ c a)
    (h : ∀ a, a < 32 → LeEv (fun N => EE R N fun y => om R b s T α B a y * om R b s T α B a y) (c a)) :
    LeEv (fun N => EE R N fun y => (prodTo 32 fun a => om R b s T α B a y) * prodTo 32 fun a => om R b s T α B a y) (prodTo 32 c) :=
  (leEv_prod 32 (u := fun N a => EE R N fun y => om R b s T α B a y * om R b s T α B a y) h
    (fun N _ _ => (Pos.of_mean (mean_EE R N)).nonneg fun _ => sq_nn _) hc).congr fun N => by
      simp only [← prodTo_mul]
      exact EE_prod h1 h2 N (fun a y => om R b s T α B a y * om R b s T α B a y) fun a _ y y' e e' => by
        show om R b s T α B a y * om R b s T α B a y = om R b s T α B a y' * om R b s T α B a y'
        rw [loc_om R b s T α B a y y' e e']
end

section
variable (hC : RF C) (T : R.Test C ν p A A' ok) (hv : InV v) {a : Nat} (ha : a < 32)
include hC hv ha
theorem sum_al0 : (sumTo (T.T + 3) fun t => al0 p v a t * 1) = 1 := by
  obtain ⟨_, _, _, i4, _⟩ := iw_facts hC T (hv a ha)
  have := sum_fam (R := R) (ν := ν) T.T (iw p (v a)) (-(p (v a).1 * iw p (v a))) (-(p (v a).2 * iw p (v a))) (fun _ => 0) T.ex fun _ => 1
  unfold al0; rw [this]
  simp only [Semiring.zero_mul (1 : ℝ), sumTo_zero_fun]; grind
theorem sum_alD : 0 ≤ (sumTo (T.T + 3) fun t => alD T v a t * 1) ∧ (sumTo (T.T + 3) fun t => alD T v a t * 1) ≤ ofRat C.mu0 := by
  obtain ⟨i1, i2, i3, _, i5, _⟩ := iw_facts hC T (hv a ha)
  have := sum_fam (R := R) (ν := ν) T.T 0 (ofRat C.eps * (p (v a).1 * iw p (v a))) (ofRat C.eps * (p (v a).2 * iw p (v a))) (gq T a) T.ex fun _ => 1
  unfold alD; rw [this]
  have d := T.d0 a ha
  have e : (sumTo T.T fun t => gq T a t * 1) = sumTo T.T fun t => T.c t * exp (R.qf ν a (T.ex t)) :=
    sumTo_congr fun t _ => Semiring.mul_one _
  have n : 0 ≤ sumTo T.T fun t => T.c t * exp (R.qf ν a (T.ex t)) :=
    sumTo_nonneg fun t _ => mul_nonneg' (T.c_nonneg t) (Std.le_of_lt (exp_pos _))
  have k := mul_le_left hC.eps.1 i5
  have k1 := mul_nonneg' hC.eps.1 (Std.le_of_lt (mul_pos' i1 i3))
  have k2 := mul_nonneg' hC.eps.1 (Std.le_of_lt (mul_pos' i2 i3))
  rw [e, hC.mu.1]
  constructor <;> grind
theorem sq_alD : Sq (EE R) (fun y => sumTo (T.T + 3) fun t => alD T v a t * Kc R a (BB R ν T.ex t) y) (ofRat C.mu1) := by
  obtain ⟨i1, i2, i3, _, i5, _⟩ := iw_facts hC T (hv a ha)
  have M := mean_EE R
  have x0 := hC.mu.2.2
  have k1 := mul_nonneg' hC.eps.1 (Std.le_of_lt (mul_pos' i1 i3))
  have k2 := mul_nonneg' hC.eps.1 (Std.le_of_lt (mul_pos' i2 i3))
  have c : ∀ j, Sq (EE R) (Kc R a (R.dh (ν j))) (1 + ofRat C.xt) := fun j => sq_Kc ha _ (by grind) (by
    have := (T.norm a j ha).2.2
    have := sq_nn (ofRat C.xt)
    grind)
  have s := sq_sum M T.T (G := fun t y => gq T a t * Kc R a (R.bv ν (T.ex t)) y)
    (a := fun t => gq T a t * sqrt (R.chb a (R.bv ν (T.ex t)) (R.bv ν (T.ex t)))) fun t _ =>
      (sq_Kc ha _ (sqrt_spec (chb_nonneg a _ _)).1 (Std.le_of_eq (sqrt_spec (chb_nonneg a _ _)).2.symm)).smul M
        (mul_nonneg' (T.c_nonneg t) (Std.le_of_lt (exp_pos _)))
  have w := (((c false).smul M k1).add M ((c true).smul M k2)).add M s
  refine (w.congr fun y => ?_).mono ?_
  · unfold alD; rw [sum_fam (X := fun u => Kc R a u y)]; grind
  · have d := T.d1 a ha
    have k := mul_le_right (c := 1 + ofRat C.xt) (by grind) (mul_le_left hC.eps.1 i5)
    unfold gq; rw [hC.mu.2.1]; grind
theorem le_al0 : LeEv (fun N => EE R N fun y => (sumTo (T.T + 3) fun t => al0 p v a t * Kc R a (BB R ν T.ex t) y)
    * sumTo (T.T + 3) fun t => al0 p v a t * Kc R a (BB R ν T.ex t) y) (1 + ofRat C.psi * ofRat C.psi * ofRat C.xt) := by
  obtain ⟨i1, i2, i3, i4, i5, _⟩ := iw_facts hC T (hv a ha)
  have M := mean_EE R
  have x0 := hC.mu.2.2
  have sx := sqrt_spec x0
  have c : ∀ j, Sq (EE R) (fun y => Kc R a (R.dh (ν j)) y - 1) (sqrt (ofRat C.xt)) := fun j => sq_Kc_sub ha _ x0 (T.norm a j ha).2.2
  have w := ((((c false).smul M (Std.le_of_lt (mul_pos' i1 i3))).add M ((c true).smul M (Std.le_of_lt (mul_pos' i2 i3)))).mono
    (a' := ofRat C.psi * sqrt (ofRat C.xt)) (by have := mul_le_right sx.1 i5; grind)).neg M
  have l := lim_om (R := R) (fun _ => none) (fun _ => 1) (T.T + 3) (al0 p v) (BB R ν T.ex) ha
  rw [if_neg (by simp), sum_al0 hC T hv ha] at l
  have e : ∀ y, (sumTo (T.T + 3) fun t => al0 p v a t * Kc R a (BB R ν T.ex t) y) - 1
      = -(p (v a).1 * iw p (v a) * (Kc R a (R.dh (ν false)) y - 1) + p (v a).2 * iw p (v a) * (Kc R a (R.dh (ν true)) y - 1)) := fun y => by
    unfold al0; rw [sum_fam (X := fun u => Kc R a u y), Kc_zero]
    simp only [Semiring.zero_mul (Kc _ _ _ _), sumTo_zero_fun]; grind
  have w2 := (w.congr e).2
  have z := w2.add (leEv_of_lim (IsLim.add (IsLim.smul 2 l) (IsLim.const (-1))) (Std.le_refl _))
  refine (z.congr fun N => ?_).mono (Std.le_of_eq ?_)
  · rw [E_sub_one M N fun y => sumTo (T.T + 3) fun t => al0 p v a t * Kc R a (BB R ν T.ex t) y]
    have : om R (fun _ => none) (fun _ => 1) (T.T + 3) (al0 p v) (BB R ν T.ex) a
      = fun y => sumTo (T.T + 3) fun t => al0 p v a t * Kc R a (BB R ν T.ex t) y := by funext y; unfold om; rw [if_neg (by simp)]
    rw [this]; grind
  · have : ofRat C.psi * sqrt (ofRat C.xt) * (ofRat C.psi * sqrt (ofRat C.xt))
      = ofRat C.psi * ofRat C.psi * (sqrt (ofRat C.xt) * sqrt (ofRat C.xt)) := by grind
    rw [this, sx.2]; grind
theorem sq_omT (b : Pat) (i : Nat) : Sq (EE R) (om R b (sT (ofRat C.eps) i) (T.T + 3) (alT T v i) (BB R ν T.ex) a)
    (if a = i then ofRat C.mu1 else ofRat C.w) := by
  have M := mean_EE R
  obtain ⟨e0', e1, e2, _⟩ := hC.eps
  obtain ⟨w1, w2, _⟩ := hC.w
  by_cases c : (b a).isSome = true
  · have k : Sq (EE R) (fun _ => sT (ofRat C.eps) i a) (sT (ofRat C.eps) i a) := sq_const M (by unfold sT; split <;> grind)
    exact (k.congr fun y => by unfold om; rw [if_pos c]).mono (by unfold sT; split <;> grind)
  · have s := sq_alD hC T hv ha
    by_cases c' : a = i
    · rw [if_pos c']
      exact s.congr fun y => by unfold om; rw [if_neg c, sum_alT, if_pos c']
    · rw [if_neg c']
      have s0 : Sq (EE R) (fun y => sumTo (T.T + 3) fun t => al0 p v a t * Kc R a (BB R ν T.ex t) y) (ofRat C.w - 2 * ofRat C.mu1) :=
        ⟨by grind, (le_al0 hC T hv ha).mono w2⟩
      exact ((s0.add M (s.smul M (c := 2) (by grind))).congr fun y => by unfold om; rw [if_neg c, sum_alT, if_neg c']).mono
        (Std.le_of_eq (by grind))
theorem mean_omT (b : Pat) (i : Nat) :
    0 ≤ (if (b a).isSome then sT (ofRat C.eps) i a else sumTo (T.T + 3) fun t => alT T v i a t * 1) ∧
    (if (b a).isSome then sT (ofRat C.eps) i a else sumTo (T.T + 3) fun t => alT T v i a t * 1)
      ≤ if a = i then (if (b i).isSome then ofRat C.eps else ofRat C.mu0) else 1 + 2 * ofRat C.mu0 := by
  obtain ⟨e0', e1, _⟩ := hC.eps
  obtain ⟨s0, s1⟩ := sum_alD hC T hv ha
  rw [sum_alT (X := fun _ => 1), sum_al0 hC T hv ha]
  unfold sT
  by_cases c' : a = i
  · subst c'; simp only [if_true]; split <;> constructor <;> grind
  · simp only [if_neg c']; split <;> constructor <;> grind
end

section
variable (h1 : R.p1.Ok R.L) (h2 : R.p2.Ok R.L) (hC : RF C) (T : R.Test C ν p A A' ok) (hv : InV v) (b : Pat)
include h1 h2 hC hv
theorem omT_facts {i : Nat} (hi : i < 32) :
    LeEv (fun N => EE R N fun y => prodTo 32 fun a => om R b (sT (ofRat C.eps) i) (T.T + 3) (alT T v i) (BB R ν T.ex) a y)
      ((if (b i).isSome then ofRat C.eps else ofRat C.mu0) * (1 + 2 * ofRat C.mu0) ^ 31) ∧
    Sq (EE R) (fun y => prodTo 32 fun a => om R b (sT (ofRat C.eps) i) (T.T + 3) (alT T v i) (BB R ν T.ex) a y) (ofRat C.mu1 * ofRat C.w ^ 31) := by
  obtain ⟨e0', e1, e2, _⟩ := hC.eps
  have w1 := hC.w.1
  refine ⟨leEv_of_lim (lim_Om h1 h2 b _ _ _ _) ?_, mul_nonneg' (by grind) (pow_nonneg' (by grind) _), ?_⟩
  · rw [← prod_one_out hi]
    exact prodTo_le (fun a ha => (mean_omT hC T hv ha b i).1) fun a ha => (mean_omT hC T hv ha b i).2
  · rw [← prod_one_out hi, ← prodTo_mul]
    exact le_Om h1 h2 b _ _ _ _ (fun a _ => sq_nn _) fun a ha => (sq_omT hC T hv ha b i).2
theorem om0_facts : IsLim (fun N => EE R N fun y => prodTo 32 fun a => om R b (fun _ => 1) (T.T + 3) (al0 p v) (BB R ν T.ex) a y) 1 ∧
    Sq (EE R) (fun y => (prodTo 32 fun a => om R b (fun _ => 1) (T.T + 3) (al0 p v) (BB R ν T.ex) a y) - 1) (ofRat (C.om (cnt b))) := by
  have M := mean_EE R
  have l := lim_Om h1 h2 b (fun _ => 1) (T.T + 3) (al0 p v) (BB R ν T.ex)
  rw [prodTo_congr (g := fun _ => 1) (fun a ha => by rw [sum_al0 hC T hv ha]; split <;> rfl), prodTo_one] at l
  obtain ⟨o1, _, _, o4⟩ := hC.om (cnt b) (cnt_le b)
  have q0 : 0 ≤ ofRat C.psi * ofRat C.psi * ofRat C.xt := mul_nonneg' (sq_nn _) hC.mu.2.2
  have k := le_Om h1 h2 b (fun _ => 1) (T.T + 3) (al0 p v) (BB R ν T.ex)
    (c := fun a => if (b a).isSome then 1 else 1 + ofRat C.psi * ofRat C.psi * ofRat C.xt) (fun a _ => by split <;> grind) fun a ha => by
      by_cases c : (b a).isSome = true
      · rw [if_pos c]
        exact ((sq_const M (c := 1) (by grind)).2.congr fun N => by unfold om; simp only [if_pos c]).mono (by grind)
      · rw [if_neg c]
        exact (le_al0 hC T hv ha).congr fun N => by unfold om; simp only [if_neg c]
  rw [prod_cnt] at k
  exact ⟨l, o1, (leEv_sub_one M k l).mono o4⟩
end
end Lighter.As
