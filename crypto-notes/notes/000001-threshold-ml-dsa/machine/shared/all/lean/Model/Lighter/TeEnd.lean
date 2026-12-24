import Model.Lighter.TeMain
/-! The side of the test from the certificate. -/
set_option exponentiation.threshold 600
namespace Lighter.Te
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
variable {R : Row} {T : Cert} {C : Num} {p0 u γ : Rat} {ν : Sh}
theorem mean_Ex (R : Row) : Mean R.Ex := Mean.bind (Part.mean_Ex R.p1) (Part.mean_Ex R.p2) (fun x y => (x, y))
theorem mgf_one (h : R.Ok) (h1 : R.p1.Mgf R.L γ) (h2 : R.p2.Mgf R.L γ) (ν : Sh) {a : Nat} (ha : a < 32) (e : Int × Int) :
    R.Ex (fun x => exp ((e.1 : ℝ) * R.tht (ν false) a x + (e.2 : ℝ) * R.tht (ν true) a x))
      ≤ exp (R.qf ν a e + ofRat γ * R.ip0 a (R.bv ν e) (R.bv ν e) / 2) := by
  have m := Row.mgf_block h h1 h2 ν fun b => if b = a then e else (0, 0)
  have z : ∀ b, R.qf ν b (0, 0) + ofRat γ * R.ip0 b (R.bv ν (0, 0)) (R.bv ν (0, 0)) / 2 = 0 := fun b => by
    rw [(qf_one R ν b 0).1.1, (qf_one R ν b 0).1.2, Ring.intCast_zero]; grind
  rw [sumTo_single 32 a _ ha fun b _ hb => by rw [if_neg hb]; exact z b, if_pos rfl] at m
  refine Std.le_trans (Std.le_of_eq (congrArg _ (funext fun x => ?_))) m
  rw [sumTo_single 32 a _ ha fun b _ hb => by rw [if_neg hb]; simp only [Ring.intCast_zero]; grind, if_pos rfl]
theorem one_le_pw {y : Int} (h : R.Ok) (hy : 0 ≤ y) : 1 ≤ R.pw (y : ℝ) := by
  have L0 : (2000000000 : ℝ) ≤ ofRat R.Lp := Real.ofRat_le.2 (Lp_range h).1
  have a : ((0 : Int) : ℝ) ≤ (y : ℝ) := Sm.W.intCast_le hy
  rw [Ring.intCast_zero] at a
  have := exp_le_exp (Sm.W.div_nonneg a (show 0 < ofRat R.Lp by grind))
  rwa [exp_zero] at this
/-- The four terms that cover the wrap. -/
noncomputable def wrap (R : Row) (T : Cert) (θ : ℝ) : ℝ :=
  ofRat kap * exp (ofRat (((T.n * (R.whi - 𝐩) : Int) : Rat) / R.Lp)) * exp (((-(T.n : Int) : Int) : ℝ) * θ)
  + ofRat kap * exp (ofRat (((T.n' * ((R.F.length * 𝐠 + 2 * 𝐒 : Nat) - 𝐩 - R.wlo) : Int) : Rat) / R.Lp)) * exp (((T.n' : Int) : ℝ) * θ)
theorem wrap_ge (h : R.Ok) {t : Int} {θ : ℝ} (hl : Link R t θ) (hn : T.n' ≤ 500) :
    0 ≤ wrap R T θ ∧ (¬ (R.whi - 𝐩 ≤ t ∧ t + (R.F.length * 𝐠 + 2 * 𝐒 : Nat) ≤ 𝐩 + R.wlo) → 1 ≤ wrap R T θ) := by
  have a := pw_one hl (-(T.n : Int)) (T.n * (R.whi - 𝐩)) (by omega)
  have b := pw_one hl T.n' (T.n' * ((R.F.length * 𝐠 + 2 * 𝐒 : Nat) - 𝐩 - R.wlo)) (by omega)
  have a0 : 0 ≤ R.pw ((T.n * (R.whi - 𝐩) + -(T.n : Int) * t : Int) : ℝ) := exp_nn _
  have b0 : 0 ≤ R.pw ((T.n' * ((R.F.length * 𝐠 + 2 * 𝐒 : Nat) - 𝐩 - R.wlo) + T.n' * t : Int) : ℝ) := exp_nn _
  unfold wrap
  refine ⟨by grind, fun k => ?_⟩
  by_cases c : R.whi - 𝐩 ≤ t
  · have := one_le_pw (y := T.n' * ((R.F.length * 𝐠 + 2 * 𝐒 : Nat) - 𝐩 - R.wlo) + T.n' * t) h
      (by rw [← Int.mul_add]; exact Int.mul_nonneg (by omega) (by omega))
    grind
  · have := one_le_pw (y := T.n * (R.whi - 𝐩) + -(T.n : Int) * t) h
      (by rw [Int.neg_mul, ← Int.sub_eq_add_neg, ← Int.mul_sub]; exact Int.mul_nonneg (by omega) (by omega))
    grind
theorem wrap_mean (h : R.Ok) (h1 : R.p1.Mgf R.L T.γ) (h2 : R.p2.Mgf R.L T.γ) (hγ : 0 ≤ T.γ) (hn : 1 ≤ T.n') {a : Nat} (ha : a < 32) (j : Bool)
    (hξ : 0 ≤ R.xi ν a j ∧ R.xi ν a j ≤ ofRat T.B2) (i1 : In (z1 R T)) (i2 : In (z2 R T)) :
    R.Ex (fun x => wrap R T (R.tht (ν j) a x)) ≤ ofRat kap * (ofRat (eP (z1 R T)) + ofRat (eP (z2 R T))) := by
  have g := ofRat_nonneg hγ
  have k := ofRat_nonneg kap_pos
  have m : ∀ e : Int, R.Ex (fun x => exp ((e : ℝ) * R.tht (ν j) a x)) ≤ exp (((e : ℝ) * e - e) * R.xi ν a j / 2 + ofRat T.γ * ((e : ℝ) * e * R.xi ν a j) / 2) := by
    intro e
    cases j
    · have := mgf_one h h1 h2 ν ha (e, 0)
      rw [(qf_one R ν a e).1.1, (qf_one R ν a e).1.2] at this
      refine Std.le_trans (Std.le_of_eq (congrArg _ (funext fun x => congrArg _ ?_))) this
      simp only [Ring.intCast_zero]; grind
    · have := mgf_one h h1 h2 ν ha (0, e)
      rw [(qf_one R ν a e).2.1, (qf_one R ν a e).2.2] at this
      refine Std.le_trans (Std.le_of_eq (congrArg _ (funext fun x => congrArg _ ?_))) this
      simp only [Ring.intCast_zero]; grind
  have a1 := one_le (ek := ofRat 0) (w := ofRat T.γ * (((-(T.n : Int) : Int) : ℝ) * ((-(T.n : Int) : Int) : ℝ) * R.xi ν a j) / 2) hξ (cM g T.n)
    (by rw [Real.ofRat_zero]; grind) (qM_cast T T.γ 0 T.n) i1 k
  have a2 := one_le (ek := ofRat 0) (w := ofRat T.γ * (((T.n' : Int) : ℝ) * ((T.n' : Int) : ℝ) * R.xi ν a j) / 2) hξ (cP g hn)
    (by rw [Real.ofRat_zero]; grind) (qP_cast T T.γ 0 T.n') i2 k
  have b1 := mul_le_left (mul_nonneg' k (exp_nn (ofRat (((T.n * (R.whi - 𝐩) : Int) : Rat) / R.Lp)))) (m (-(T.n : Int)))
  have b2 := mul_le_left (mul_nonneg' k (exp_nn (ofRat (((T.n' * ((R.F.length * 𝐠 + 2 * 𝐒 : Nat) - 𝐩 - R.wlo) : Int) : Rat) / R.Lp)))) (m T.n')
  unfold wrap
  rw [(mean_Ex R).add, (mean_Ex R).smul, (mean_Ex R).smul]
  unfold z1 z2
  grind
theorem avg2_le {F : Nat × Nat → ℝ} {G : Nat × Nat → ℝ} {c : ℝ} (h : ∀ v, In2 v → F v ≤ 2 * G v + c) : avg2 F ≤ 2 * avg2 G + c := by
  unfold avg2
  have p : 0 < 𝐩ₙ := by decide
  refine Std.le_trans (Noise.avg_le fun v hv => Noise.avg_le fun v' hv' => h (v, v') ⟨hv, hv'⟩) (Std.le_of_eq ?_)
  simp only [Noise.avg_add, Noise.avg_mul_left, Noise.avg_const p]
theorem sqrt_exp {c y : ℝ} (h : 0 ≤ c ∧ c ≤ exp y) : sqrt c ≤ exp (y / 2) :=
  sqrt_le h.1 (exp_nn _) (by rw [← exp_add, show y / 2 + y / 2 = y by grind]; exact h.2)
theorem chb_of (h : R.Ok) (hn : R.Norms ν T.B2 T.Bp2 T.D T.B12 T.c1 T.c2) {s : Sl} {x : Nat} (hs : s.Fit R T x) {a : Nat} (ha : a < 32) (e : Int × Int)
    (he : e.1.natAbs + e.2.natAbs ≤ x) :
    0 ≤ R.chb a (R.bv ν e) (R.bv ν e) ∧ R.chb a (R.bv ν e) (R.bv ν e) ≤ exp (ofRat s.sl * R.ip0 a (R.bv ν e) (R.bv ν e) + ofRat s.ex) :=
  Row.chb_le h hn hs.1 (cosh_of hs.2.2.2.2.2.2.1) (cosh_of hs.2.2.2.2.2.2.2) hs.2.2.2.2.1 hs.2.2.2.2.2.1 ha e he
theorem norm_of (h : R.Ok) (hn : R.Norms ν T.B2 T.Bp2 T.D T.B12 T.c1 T.c2) (hB : T.B2 ≤ 1 / 100) (hs : T.s1.Fit R T 1)
    (hc : (1 + R.p1.al) * T.B12 ≤ C.Bt false ∧ (1 + R.p2.al) * T.B2 ≤ C.Bt true ∧ eP (T.s1.sl * T.B2 + T.s1.ex) ≤ 1 + C.xt) (a : Nat) (j : Bool) (ha : a < 32) :
    R.p1.ipb a (R.dh (ν j)).1 (R.dh (ν j)).1 ≤ ofRat (C.Bt false) ∧
    R.p2.ipb a (R.dh (ν j)).2 (R.dh (ν j)).2 ≤ ofRat (C.Bt true) ∧ R.chb a (R.dh (ν j)) (R.dh (ν j)) ≤ 1 + ofRat C.xt := by
  have r : ∀ {p : Part}, p.Ok R.L → 0 < ofRat (1 + p.al) ∧ ofRat (1 + p.al) * p.r2 = 1 := fun {p} k => by
    have := k.num.1
    refine ⟨Real.ofRat_lt (r := 0).2 (by grind), ?_⟩
    have n : 1 + p.al ≠ 0 := by grind
    have e : (1 + p.al) * (1 / (1 + p.al)) = 1 := by grind
    unfold Part.r2; rw [← Real.ofRat_mul, e]; rfl
  have nn : ∀ (p : Part) (w : Nat → ℝ), 0 ≤ p.ipb a w w := fun p w => sumTo_nonneg fun _ _ => sq_nn _
  obtain ⟨p1, q1⟩ := r h.p1
  obtain ⟨p2, q2⟩ := r h.p2
  have c1 := Real.ofRat_le.2 hc.1
  have c2 := Real.ofRat_le.2 hc.2.1
  have c3 := Real.ofRat_le.2 hc.2.2
  rw [Real.ofRat_mul] at c1 c2
  rw [Real.ofRat_add 1, show ofRat 1 = 1 from rfl] at c3
  have x := hn.xi a j ha
  have m1 := mul_le_left (Std.le_of_lt p1) (hn.one a j ha)
  have n1 := mul_nonneg' (show 0 ≤ R.p1.r2 by have := (Part.r2_range h.p1).1; grind) (nn R.p1 (R.dh (ν j)).1)
  have m2 := mul_le_left (Std.le_of_lt p2) (show R.p2.r2 * R.p2.ipb a (R.dh (ν j)).2 (R.dh (ν j)).2 ≤ ofRat T.B2 by
    have := x.2; unfold Row.xi Row.ip0 at this; grind)
  rw [← Semiring.mul_assoc, q1, Semiring.one_mul] at m1
  rw [← Semiring.mul_assoc, q2, Semiring.one_mul] at m2
  refine ⟨Std.le_trans m1 c1, Std.le_trans m2 c2, ?_⟩
  have B0 : 0 ≤ T.B2 := Real.ofRat_le.1 (Std.le_trans x.1 x.2)
  have s := hs.1.2.2; have s1 := hs.2.1; have s2 := hs.2.2.1; have s3 := hs.2.2.2.1
  have i : In (T.s1.sl * T.B2 + T.s1.ex) := by
    have := rmul (a := T.s1.sl) (A := 2) (b := T.B2) (B := 1 / 100) (by grind) s2 (by grind) hB
    unfold In; grind
  have e := eP_spec i
  rw [Real.ofRat_add, Real.ofRat_mul] at e
  have k : R.chb a (R.dh (ν j)) (R.dh (ν j)) ≤ exp (ofRat T.s1.sl * R.xi ν a j + ofRat T.s1.ex) := by
    unfold Row.xi
    cases j
    · rw [← (Row.bv_one R ν).1]; exact (chb_of h hn hs ha (1, 0) (by decide)).2
    · rw [← (Row.bv_one R ν).2]; exact (chb_of h hn hs ha (0, 1) (by decide)).2
  have l := exp_le_exp (show ofRat T.s1.sl * R.xi ν a j + ofRat T.s1.ex ≤ ofRat T.s1.sl * ofRat T.B2 + ofRat T.s1.ex by
    have := mul_le_left (ofRat_nonneg s1) x.2; grind)
  grind
end Lighter.Te
