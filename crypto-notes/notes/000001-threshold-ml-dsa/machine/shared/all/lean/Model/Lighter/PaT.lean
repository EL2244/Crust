import Model.Lighter.PaB
import Model.Lighter.PaK
/-! Plain facts on one part (proofs of the statements of Model/Lighter/Part.lean). -/
set_option linter.unusedSectionVars false
namespace Lighter.Part.Pa
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Skel
open Rej.ModelAux (dpos cast_si tmul_mul norm_mul)
open Rej.TruncAux (PP san san_sign san_eq VV_san)
variable {p : Part} {L : Rat}

theorem cf_zero (p : Part) (L : Rat) : p.cf L 0 = 1 := (mean_En p).const 1
theorem series_ct (M : Nat) (f : Nat → ℝ) (h0 : f 0 = 1) :
    sumTo (M + 1) (fun d => p.cf L d * f d / (fact d : ℝ)) = 1 + sumTo (M + 1) (fun d => p.ct L M d * f d / (fact d : ℝ)) := by
  rw [sumTo_succ', sumTo_succ', cf_zero, h0, show fact 0 = 1 from rfl, Noise.cast_one, ct, if_neg (by omega),
    sumTo_congr (g := fun d => p.cf L (d + 1) * f (d + 1) / (fact (d + 1) : ℝ)) (f := fun d => p.ct L M (d + 1) * f (d + 1) / (fact (d + 1) : ℝ))
      (fun d hd => by rw [ct, if_pos (by omega)])]
  grind
theorem en_series (M : Nat) (f : Nat → ℝ) :
    p.En (fun e => sumTo (M + 1) (fun d => He p.r2 d (p.xi L e) * f d / (fact d : ℝ)))
      = sumTo (M + 1) (fun d => p.cf L d * f d / (fact d : ℝ)) := by
  rw [(mean_En p).sumTo]
  refine sumTo_congr (fun d _ => ?_)
  rw [show (fun e => He p.r2 d (p.xi L e) * f d / (fact d : ℝ)) = fun e => He p.r2 d (p.xi L e) * (f d / (fact d : ℝ)) by
    funext e; rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Semiring.mul_assoc], lin_mul_right (mean_En p).toLinExp,
    Field.div_eq_mul_inv, Field.div_eq_mul_inv, Semiring.mul_assoc, cf]
theorem mean_PP (n M : Nat) (V : Nat → ℝ) :
    vecE p.En 0 n (fun e => PP 1 (K.hk p.bb M (fun j => p.xi L (e j))) M n V) = prodTo n (fun j => 1 + qf (p.ct L M) M (V j)) := by
  have e : (fun e : Nat → Int => PP 1 (K.hk p.bb M (fun j => p.xi L (e j))) M n V)
      = fun e => prodTo n (fun j => sumTo (M + 1) (fun d => He p.r2 d (p.xi L (e j)) * He 1 d (V j) / (fact d : ℝ))) := by
    funext e
    exact prodTo_congr (fun j _ => sumTo_congr (fun d hd => by rw [K.hk, if_pos (by omega), one_bb]))
  rw [e, vecE_prod (mean_En p).toLinExp 0 n (fun j a => sumTo (M + 1) (fun d => He p.r2 d (p.xi L a) * He 1 d (V j) / (fact d : ℝ)))]
  exact prodTo_congr (fun j _ => by rw [en_series, series_ct M (fun d => He 1 d (V j)) rfl, qf])
noncomputable def XX (p : Part) (L : Rat) (h : ℝ) (k M : Nat) (e o : Nat → Int) (y : Nat → ℝ) : ℝ :=
  prodTo p.n (fun i => K.ker p.bb h k (y i) (p.xh L (p.mixed (san o) e) i))
    - PP 1 (K.hk p.bb M (fun j => p.xi L (e j))) M p.n (VV p.n p.U (san o) y)
noncomputable def EE (p : Part) (F : (Nat → Int) × (Nat → Int) → ℝ) : ℝ := vecE p.En 0 p.n (fun e => sgnE p.n (fun o => F (e, o)))
theorem mean_EE (p : Part) : Mean (EE p) := (mean_vecE (mean_En p) 0 p.n).bind (mean_sgnE p.n) Prod.mk
theorem diff_eq (N M : Nat) (y : Nat → ℝ) :
    p.LL L N y - LM p.n p.U (p.ct L M) M y = EE p (fun x => XX p L ((p.gr L).h N) ((p.gr L).K N) M x.1 x.2 y) := by
  have e1 : p.LL L N y = EE p (fun x => prodTo p.n (fun i => K.ker p.bb ((p.gr L).h N) ((p.gr L).K N) (y i) (p.xh L (p.mixed (san x.2) x.1) i))) := by
    rw [LL, Ex, EE]; congr 1; funext e
    exact sgnE_congr (fun o ho => prodTo_congr (fun i hi => by
      show _ = K.ker _ _ _ (y i) (p.xh L (p.mixed (san o) e) i)
      unfold xh mixed; rw [san_eq (ho i hi)]; rfl))
  have e2 : LM p.n p.U (p.ct L M) M y = EE p (fun x => PP 1 (K.hk p.bb M (fun j => p.xi L (x.1 j))) M p.n (VV p.n p.U (san x.2) y)) := by
    rw [EE, (comm_En p).vec 0 p.n _ (sgnE p.n) (mean_sgnE p.n).toLinExp
      (fun e o => PP 1 (K.hk p.bb M (fun j => p.xi L (e j))) M p.n (VV p.n p.U (san o) y)), LM]
    exact sgnE_congr (fun o ho => by rw [mean_PP, VV_san ho])
  rw [e1, e2, ← (mean_EE p).sub]; rfl
theorem xi_bdd (p : Part) (L : Rat) : ∃ X : ℝ, ∀ e : Int, e.natAbs ≤ p.zb → p.xi L e * p.xi L e ≤ X := by
  refine ⟨(p.zb : ℝ) * (p.zb : ℝ) * ((sqrt (p.n : ℝ) / p.sv L) * (sqrt (p.n : ℝ) / p.sv L)), fun e he => ?_⟩
  have a : e * e ≤ (p.zb : Int) * (p.zb : Int) := sq_le_of_abs_le (by omega)
  have b : (0 : ℝ) ≤ (((p.zb : Int) * (p.zb : Int) - e * e : Int) : ℝ) := OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  rw [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_mul, Ring.intCast_natCast] at b
  have c := mul_nonneg' b (sq_nn (sqrt (p.n : ℝ) / p.sv L))
  rw [xi, Field.div_eq_mul_inv] at *
  grind
theorem trunc (h : p.Ok L) {ε : ℝ} (hε : 0 < ε) : ∃ M0, ∀ M, M0 ≤ M →
    NormEv (p.gr L) p.n 1 (fun N y => p.LL L N y - LM p.n p.U (p.ct L M) M y) ε := by
  obtain ⟨X, hX⟩ := xi_bdd p L
  have b := bb_range h
  obtain ⟨M0, hM0⟩ := K.dist_small b.1 b.2 p.n (X := X) (mul_pos' hε hε)
  refine ⟨M0, fun M hM a' ha' => ?_⟩
  generalize hg : p.gr L = g
  have lim := (mean_EE p).lim
    (fun N x => g.E p.n N (fun y => XX p L (g.h N) (g.K N) M x.1 x.2 y * XX p L (g.h N) (g.K N) M x.1 x.2 y))
    (fun x => prodTo p.n (fun j => K.kk p.bb (p.xi L (x.1 j)) (p.xi L (x.1 j))) - prodTo p.n (fun j => mehS (1 - p.bb) (p.xi L (x.1 j)) M))
    (fun x => K.lim_dist g b.1 b.2 (orth_sign (hada h) (fun i _ => san_sign x.2 i)) M
      (fun j hj => VV_block h (fun i _ => san_sign x.2 i) x.1 hj) (norm_block h (fun i _ => san_sign x.2 i) x.1))
  have bound : EE p (fun x => prodTo p.n (fun j => K.kk p.bb (p.xi L (x.1 j)) (p.xi L (x.1 j)))
      - prodTo p.n (fun j => mehS (1 - p.bb) (p.xi L (x.1 j)) M)) ≤ ε * ε := by
    rw [← (mean_vecE (mean_En p) 0 p.n).const (ε * ε)]
    refine vecE_mono_supp (fun e : Int => e.natAbs ≤ p.zb) (fun F G h => En_mono p h) 0 p.n (fun e he _ => ?_)
    show sgnE p.n (fun _ => prodTo p.n (fun j => K.kk p.bb (p.xi L (e j)) (p.xi L (e j))) - prodTo p.n (fun j => mehS (1 - p.bb) (p.xi L (e j)) M)) ≤ _
    rw [(mean_sgnE p.n).const]
    exact hM0 M hM _ (fun j hj => hX _ (he j hj))
  have lt : ε * ε < a' ^ (2 * 1) := by
    have := mul_pos' (show 0 < a' - ε by grind) (show 0 < a' + ε by grind)
    rw [show 2 * 1 = 2 from rfl, Semiring.pow_two]; grind
  refine (lim_ev_le lim (Std.lt_of_le_of_lt bound lt)).mono (fun N hN => Std.le_trans ?_ hN)
  rw [← g.comm_E p.n N _ (EE p) (mean_EE p).toLinExp
    (fun y x => XX p L (g.h N) (g.K N) M x.1 x.2 y * XX p L (g.h N) (g.K N) M x.1 x.2 y)]
  refine (g.mean_E p.n N).mono _ _ (fun y => ?_)
  show (p.LL L N y - LM p.n p.U (p.ct L M) M y) ^ (2 * 1) ≤ _
  rw [show 2 * 1 = 2 from rfl, Semiring.pow_two, diff_eq, hg]
  exact jensen_sq (mean_EE p) _

theorem He_sq {s : ℝ} (d : Nat) (z : ℝ) : He (s * s) d (s * z) * He (s * s) d (s * z) / (fact d : ℝ) = (s * s) ^ d * MehAux.u z d := by
  have := He_scale s 1 d z
  rw [Semiring.mul_one] at this
  rw [this, MehAux.u, CommSemiring.mul_pow, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  grind
/-- The series of squares at the variance t, for z² ≤ X. -/
theorem u_sum {t X C z : ℝ} (h0 : 0 < t) (h2 : t < 1) (hz : z * z ≤ X) (hC : 0 ≤ C) (hb : exp (2 * (X * t / (1 + t))) ≤ C * C * (1 - t * t))
    (M : Nat) : sumTo (M + 1) (fun d => t ^ d * MehAux.u z d) ≤ C := by
  have s := (sqrt_spec (Std.le_of_lt h0)).2
  have a := K.mehS_le (b := 1 - t) (by grind) (by grind) (sqrt t * z) M
  have c := K.ck_sq (b := 1 - t) (by grind) (by grind)
  have c0 := K.ck_pos (b := 1 - t) (by grind) (by grind)
  rw [show 1 - (1 - t) = t by grind] at a c
  rw [show 2 - (1 - t) = 1 + t by grind] at a
  have e : mehS t (sqrt t * z) M = sumTo (M + 1) (fun d => t ^ d * MehAux.u z d) := by
    refine sumTo_congr fun d _ => ?_
    have := He_sq (s := sqrt t) d z
    rwa [s] at this
  rw [e] at a
  refine Std.le_trans a (Sig.RealForm.le_of_sq_le hC ?_)
  have k0 := Noise.inv_pos' (show 0 < 1 + t by grind)
  have x : exp ((1 + t)⁻¹ * (sqrt t * z * (sqrt t * z))) * exp ((1 + t)⁻¹ * (sqrt t * z * (sqrt t * z))) ≤ exp (2 * (X * t / (1 + t))) := by
    rw [← exp_add]; apply exp_le_exp
    have := mul_le_left (mul_nonneg' (Std.le_of_lt k0) (Std.le_of_lt h0)) hz
    have e2 : sqrt t * z * (sqrt t * z) = (sqrt t * sqrt t) * (z * z) := by grind
    rw [e2, s, Field.div_eq_mul_inv]
    generalize (1 + t)⁻¹ = k at *
    grind
  have y := mul_le_left (sq_nn (K.ck (1 - t))) (Std.le_trans x hb)
  generalize exp ((1 + t)⁻¹ * _) = E at *
  generalize K.ck (1 - t) = k at *
  have : k * k * (C * C * (1 - t * t)) = C * C * (k * k * (1 - t * t)) := by grind
  rw [this, c] at y
  grind
/-- X need only bound the values that entries take. -/
theorem tail_supp (h : p.Ok L) {t X C : ℝ} (h1 : p.r2 ≤ t) (h2 : t < 1) (hX : ∀ b, p.xi L (p.entry b) * p.xi L (p.entry b) ≤ p.r2 * X)
    (hC : 0 ≤ C) (hb : exp (2 * (X * t / (1 + t))) ≤ C * C * (1 - t * t)) (D T : Nat) :
    sumTo T (fun i => e2 (p.cf L) (D + i)) * t ^ D ≤ C * p.r2 ^ D := by
  have r0 : 0 < p.r2 := by have := (r2_range h).1; grind
  have t0 : 0 < t := by grind
  have s := (sqrt_spec (Std.le_of_lt r0)).2
  have s0 := sqrt_pos r0
  have si := Field.mul_inv_cancel (a := sqrt p.r2) (by grind)
  generalize sqrt p.r2 = w at *
  have m := mean_En p
  have a : ∀ d, e2 (p.cf L) d ≤ p.En fun e => p.r2 ^ d * MehAux.u (p.xi L e * w⁻¹) d := fun d => by
    have j := mul_le_right (Std.le_of_lt (Noise.inv_pos' (MehAux.fact_pos' d))) (jensen_sq m fun e => He p.r2 d (p.xi L e))
    rw [e2, cf, Field.div_eq_mul_inv]
    refine Std.le_trans j (Std.le_of_eq ?_)
    rw [← lin_mul_right m.toLinExp]; congr 1; funext e
    have := He_sq (s := w) d (p.xi L e * w⁻¹)
    rw [s, show w * (p.xi L e * w⁻¹) = p.xi L e * (w * w⁻¹) by grind, si, Semiring.mul_one, Field.div_eq_mul_inv] at this
    exact this
  have tD : 0 ≤ t ^ D := Std.le_of_lt (Noise.pow_pos' t0 D)
  have rD : 0 ≤ p.r2 ^ D := Std.le_of_lt (Noise.pow_pos' r0 D)
  refine Std.le_trans (mul_le_right tD (sumTo_le fun i _ => a (D + i))) ?_
  rw [← m.sumTo, ← lin_mul_right m.toLinExp, ← m.const (C * p.r2 ^ D)]
  refine (mean_vecE mean_bE false p.signs).mono _ _ fun b => ?_
  have he := hX b
  show sumTo T (fun i => p.r2 ^ (D + i) * MehAux.u (p.xi L (p.entry b) * w⁻¹) (D + i)) * t ^ D ≤ C * p.r2 ^ D
  generalize p.entry b = e at *
  have z : p.xi L e * w⁻¹ * (p.xi L e * w⁻¹) ≤ X := by
    have := mul_le_right (sq_nn w⁻¹) he
    rw [← s] at this
    have e2 : w * w * X * (w⁻¹ * w⁻¹) = X * ((w * w⁻¹) * (w * w⁻¹)) := by generalize w⁻¹ = v; grind
    rw [e2, si] at this
    generalize w⁻¹ = v at *; grind
  generalize p.xi L e * w⁻¹ = z' at *
  have u := u_sum t0 h2 z hC hb (D + T)
  rw [show D + T + 1 = D + (T + 1) by omega, sumTo_split, sumTo_succ] at u
  have n1 : 0 ≤ sumTo D fun d => t ^ d * MehAux.u z' d :=
    sumTo_nonneg fun d _ => mul_nonneg' (Std.le_of_lt (Noise.pow_pos' t0 d)) (MehAux.u_nonneg _ _)
  have n2 := mul_nonneg' (Std.le_of_lt (Noise.pow_pos' t0 (D + T))) (MehAux.u_nonneg z' (D + T))
  have v : sumTo T (fun i => p.r2 ^ (D + i) * MehAux.u z' (D + i)) * t ^ D ≤ p.r2 ^ D * sumTo T fun i => t ^ (D + i) * MehAux.u z' (D + i) := by
    rw [← sumTo_mul_right, ← sumTo_mul_left]
    refine sumTo_le fun i _ => ?_
    have := mul_le_left (mul_nonneg' (mul_nonneg' rD tD) (MehAux.u_nonneg z' (D + i))) (Sm.pow_le_pow_left' (Std.le_of_lt r0) h1 i)
    rw [Semiring.pow_add, Semiring.pow_add]
    grind
  have := mul_le_left rD (show (sumTo T fun i => t ^ (D + i) * MehAux.u z' (D + i)) ≤ C by grind)
  grind
theorem tail_le (h : p.Ok L) {t X C : ℝ} (h1 : p.r2 ≤ t) (h2 : t < 1) (hX : ∀ e : Int, e.natAbs ≤ p.zb → p.xi L e * p.xi L e ≤ p.r2 * X)
    (hC : 0 ≤ C) (hb : exp (2 * (X * t / (1 + t))) ≤ C * C * (1 - t * t)) (D T : Nat) :
    sumTo T (fun i => e2 (p.cf L) (D + i)) * t ^ D ≤ C * p.r2 ^ D :=
  tail_supp h h1 h2 (fun b => hX _ (entry_le p b)) hC hb D T
end Lighter.Part.Pa
