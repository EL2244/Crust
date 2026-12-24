import Model.Lighter.Ana
import Model.Lighter.Rows
import Model.Smooth.DeliverConvert
/-! The narrower masks hide the key, at order 1025. -/
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1000
namespace Lighter.Nw
open Lean.Grind Sig Sig.Exp Sm
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo tsum th G eps exp rho DG pm
open Skel (Dist Close RenyiLe)
open Sig.Real (ofRat)

def wsN : List Nat := Gauss.chainA 9 9437184
def tNq : Rat := 17424 / 100 * ((Gauss.sq wsN : Nat) : Rat)
noncomputable def tN : ℝ := ofRat tNq
def FN : Rat := 1 + 1 / 2 ^ 90
def xN : Rat := 1 / (2 * tNq)
def cN (n m : Nat) : Rat := (n : Rat) * (1 / 2 ^ 90 + xN * xN + (m : Rat) * (m : Rat) * xN)
/-- The law of the simulated answers. -/
def _root_.Lighter.simMask (n : Nat) : Dist (Nat → Int) := E2E.draws (ratGauss xN (2 ^ 41)) 0 n
theorem x_facts : 0 < xN ∧ 2 * xN ≤ 1 ∧ 2 * tNq * xN = 1 := by decide +kernel
theorem t_x : 2 * tN * ofRat xN = 1 := by
  have := congrArg ofRat x_facts.2.2
  rwa [Real.ofRat_mul, Real.ofRat_mul] at this
theorem t_eq : tN = Gauss.var wsN := by
  unfold tN tNq Gauss.var
  rw [Real.ofRat_mul, s2_eq, Real.ofRat_natCast]
theorem t_pos : 0 < tN := by rw [t_eq]; exact Gauss.var_pos _
theorem ws_ok : Gauss.okc wsN = true ∧ Gauss.supp wsN ≤ 2 ^ 32 ∧ Gauss.xc wsN < 2 ^ 300 ∧
    2 ^ 90 * 2 ^ 300 ≤ (2 ^ 90 + 1) * (2 ^ 300 - Gauss.xc wsN) := by decide +kernel
theorem pm_wideN (y : Int) : pm wideN y = Gauss.law wsN y := pm_chain 9 9437184 (by decide) y
theorem wideN_le (y : Int) : pm wideN y ≤ ofRat FN * DG tN 0 y := by
  have a := Gauss.chain_le isExp poisson_real wsN y
  have b := Gauss.fac_le isExp poisson_real wsN ws_ok.1
  have c : exp ((Gauss.xc wsN : ℝ) * Gauss.u) ≤ ofRat FN :=
    le_ofRat_of_mul (B := 2 ^ 90) (by decide) (by decide +kernel) (exp_le_ratio _ _ _ ws_ok.2.2.1 ws_ok.2.2.2)
  rw [← t_eq, D_eq_DG t_pos] at a
  rw [pm_wideN]
  exact Std.le_trans a (Noise.mul_le_right (Std.le_of_lt (DG_pos t_pos 0 y)) (Std.le_trans b c))
theorem wideN_supp {y : Int} (h : wideN.Supp y) : y.natAbs ≤ 2 ^ 32 := Nat.le_trans (supp_le_of_law pm_wideN h) ws_ok.2.1

theorem coord_bound (b m : Nat) (a : Int) (ha : a.natAbs ≤ m) :
    ofRat FN ^ (b + 1) * ofRat (1 + xN * xN) ^ b * exp (((b : ℝ) + 1) * b * ((a : ℝ) * a) / (2 * tN))
      ≤ exp (((b : ℝ) + 1) * ((b : ℝ) + 1) * ofRat (1 / 2 ^ 90 + xN * xN + (m : Rat) * (m : Rat) * xN)) := by
  have X0 : (0 : ℝ) < ofRat xN := Real.ofRat_lt.2 x_facts.1
  have d0 : (0 : ℝ) ≤ ofRat (1 / 2 ^ 90) := Real.ofRat_le.2 (by decide +kernel)
  have e1 : ofRat FN = 1 + ofRat (1 / 2 ^ 90) := by unfold FN; rw [Real.ofRat_add]; rfl
  have e2 : ofRat (1 + xN * xN) = 1 + ofRat xN * ofRat xN := by rw [Real.ofRat_add, Real.ofRat_mul]; rfl
  have e3 : ofRat (1 / 2 ^ 90 + xN * xN + (m : Rat) * (m : Rat) * xN)
      = ofRat (1 / 2 ^ 90) + ofRat xN * ofRat xN + (m : ℝ) * (m : ℝ) * ofRat xN := by
    rw [Real.ofRat_add, Real.ofRat_add, Real.ofRat_mul, Real.ofRat_mul, Real.ofRat_mul]; rfl
  have i : (2 * tN)⁻¹ = ofRat xN := (Field.eq_inv_of_mul_eq_one (by rw [CommSemiring.mul_comm]; exact t_x)).symm
  have am : (a : ℝ) * a ≤ (m : ℝ) * (m : ℝ) := by
    rw [← Ring.intCast_mul, ← Int.natAbs_mul_self, Ring.intCast_natCast, ← Noise.cast_mul]
    exact Noise.cast_le (Nat.mul_le_mul ha ha)
  have a0 : 0 ≤ (a : ℝ) * a := by have := OrderedRing.sq_nonneg (a := (a : ℝ)); grind
  have b0 : (0 : ℝ) ≤ (b : ℝ) := Noise.cast_nonneg b
  rw [e1, e2, e3, Field.div_eq_mul_inv _ (2 * tN), i]
  generalize ofRat (1 / 2 ^ 90) = δ at *
  generalize ofRat xN = X at *
  have XX := Noise.mul_pos' X0 X0
  have p1 := dl_pow_le_exp d0 (b + 1)
  have p2 := dl_pow_le_exp (Std.le_of_lt XX) b
  rw [Noise.cast_add, Noise.cast_one] at p1
  have p3 := Noise.mul_le_mul4 (pow_nonneg' (by grind) _) p1 (pow_nonneg' (by grind) _) p2
  have p4 := Noise.mul_le_right (c := exp (((b : ℝ) + 1) * b * ((a : ℝ) * a) * X)) (Std.le_of_lt (exp_pos _)) p3
  rw [← exp_add, ← exp_add] at p4
  refine Std.le_trans p4 (exp_le_exp ?_)
  generalize (a : ℝ) * a = A at *
  generalize (m : ℝ) * (m : ℝ) = M at *
  generalize (b : ℝ) = B at *
  have q1 := Noise.mul_nonneg' (Noise.mul_nonneg' (show 0 ≤ B + 1 by grind) b0) d0
  have q2 := Noise.mul_nonneg' (show 0 ≤ B * B + B + 1 by have := Noise.mul_nonneg' b0 b0; grind) (Std.le_of_lt XX)
  have q3 := Noise.mul_nonneg' (Noise.mul_nonneg' (Noise.mul_nonneg' (show 0 ≤ B + 1 by grind) b0)
    (show 0 ≤ M - A by grind)) (Std.le_of_lt X0)
  have q4 := Noise.mul_nonneg' (Noise.mul_nonneg' (show 0 ≤ B + 1 by grind) (show 0 ≤ M by grind)) (Std.le_of_lt X0)
  grind

theorem renyi_masks' (b n m : Nat) (P : Dist (Nat → Int)) (a : Nat → Int) (ha : ∀ i, i < n → (a i).natAbs ≤ m)
    (hm : m ≤ 2 ^ 21) (hs : ∀ y, P.Supp y → Supp n y ∧ ∀ i, i < n → (y i - a i).natAbs ≤ 2 ^ 32)
    (hp : ∀ y, pm P y ≤ prodTo n (fun i => ofRat FN * DG tN 0 (y i - a i))) {R : Rat}
    (hR : exp (((b : ℝ) + 1) * ((b : ℝ) + 1) * ofRat (cN n m)) ≤ ofRat R) :
    RenyiLe b P (E2E.draws (ratGauss xN (2 ^ 41)) 0 n) R := by
  have t0 := t_pos
  have c0 : (0 : ℝ) < ofRat (1 + xN * xN) := Real.ofRat_lt.2 (by have := Rat.mul_pos x_facts.1 x_facts.1; grind)
  have F0 : (0 : ℝ) ≤ ofRat FN := Real.ofRat_le.2 (by decide +kernel)
  refine renyi_of_pm (q := fun y => prodTo n (fun i => DG tN 0 (y i) / ofRat (1 + xN * xN))) hp (fun y hy => ?_) ?_
  · obtain ⟨s1, s2⟩ := hs y hy
    refine ⟨prodTo_pos (fun i _ => kn_div_pos (DG_pos t0 0 _) c0), ?_⟩
    unfold E2E.draws
    rw [pm_prodF _ _ _ s1]
    refine prodTo_le (fun i _ => Std.le_of_lt (kn_div_pos (DG_pos t0 0 _) c0)) (fun i hi => ?_)
    have h1 := DG_le_ratGauss x_facts.1 x_facts.2.1 t_x (2 ^ 41) (k := y i)
      (by have := s2 i hi; have := ha i hi; omega)
    have h2 := kn_div_le (a := DG tN 0 (y i)) (c := pm (ratGauss xN (2 ^ 41)) (y i)) (d := 1) c0 (by grind) (by grind)
    rwa [show pm (ratGauss xN (2 ^ 41)) (y i) / 1 = pm (ratGauss xN (2 ^ 41)) (y i) by grind] at h2
  · have C0 : (0 : ℝ) ≤ ofRat FN ^ (b + 1) * ofRat (1 + xN * xN) ^ b :=
      Noise.mul_nonneg' (pow_nonneg' F0 _) (pow_nonneg' (Std.le_of_lt c0) _)
    have H := hasSum_prodTo n (S := fun _ => All) (fun i (_ : i < n) => (DG_renyi t0 b (a i)).mul_left C0)
    have B : prodTo n (fun i => ofRat FN ^ (b + 1) * ofRat (1 + xN * xN) ^ b
        * exp (((b : ℝ) + 1) * b * ((a i : ℝ) * a i) / (2 * tN))) ≤ ofRat R := by
      refine Std.le_trans (prodTo_le (fun i _ => Noise.mul_nonneg' C0 (Std.le_of_lt (exp_pos _)))
        (fun i hi => coord_bound b m (a i) (ha i hi))) ?_
      rw [prodTo_const, ← exp_nat_mul]
      refine Std.le_trans (Std.le_of_eq ?_) hR
      unfold cN
      rw [Real.ofRat_mul, Real.ofRat_natCast]; congr 1; grind
    refine (H.ub.trans B).mono (fun y hy => ⟨(hs y hy).1, fun _ _ => trivial⟩) (fun y _ => Std.le_of_eq ?_)
    rw [dl_prodTo_pow, dl_prodTo_pow, dl_prodTo_div]
    refine prodTo_congr (fun i _ => ?_)
    have d0 := Noise.pow_pos' (DG_pos t0 0 (y i)) b
    have d1 := Noise.pow_pos' c0 b
    have e := Noise.pow_mul_inv_pow (a := ofRat (1 + xN * xN)) (by grind) b
    rw [Field.div_eq_mul_inv (DG tN 0 (y i)), CommSemiring.mul_pow, CommSemiring.mul_pow]
    apply kn_div_eq
    · have := Noise.mul_pos' d0 (Noise.pow_pos' (Noise.inv_pos' c0) b); grind
    · have f := Field.div_mul_cancel (x := DG tN 0 (y i - a i) ^ (b + 1)) (y := DG tN 0 (y i) ^ b) (by grind)
      generalize DG tN 0 (y i - a i) ^ (b + 1) / DG tN 0 (y i) ^ b = u at *
      generalize (ofRat (1 + xN * xN))⁻¹ ^ b = j at *
      generalize ofRat (1 + xN * xN) ^ b = c at *
      generalize ofRat FN ^ (b + 1) = F at *
      generalize DG tN 0 (y i) ^ b = v at *
      rw [← f]
      have : F * c * u * (v * j) = F * (u * v) * (c * j) := by grind
      rw [this, e, Semiring.mul_one]

theorem key_masks (b n m : Nat) {R : Rat} (hm : m ≤ 2 ^ 21) (hc : exp (((b : ℝ) + 1) * ((b : ℝ) + 1) * ofRat (cN n m)) ≤ ofRat R) (s : Nat → Int)
    (hs : ∀ i, i < n → (s i).natAbs ≤ m) : RenyiLe b (masked n (-1) s) (simMask n) R := by
  have hg : ∀ (i : Nat) (w : Int), s i - (s i + -1 * w) = w := fun i w => by omega
  refine renyi_masks' b n m _ s hs hm (fun z hz => ?_) (fun z => ?_) hc
  · have h := dl_supp_map_coord (g := fun i w => s i + -1 * w) (ginv := fun i w => s i - w) hg hz
    exact ⟨h.1, fun i hi => by have := wideN_supp (h.2 i hi); omega⟩
  · refine Std.le_trans (dl_pm_map_coord wideN n (fun i w => s i + -1 * w) (fun i w => s i - w) hg z)
      (prodTo_le (fun _ _ => pm_nonneg _ _) (fun i _ => ?_))
    rw [← kn_DG_neg tN (z i - s i), show -(z i - s i) = s i - z i by omega]
    exact wideN_le _

theorem blind_masks (b n m : Nat) {R : Rat} (hm : m ≤ 2 ^ 21) (hc : exp (((b : ℝ) + 1) * ((b : ℝ) + 1) * ofRat (cN n m)) ≤ ofRat R) (y : Nat → Int)
    (hy : ∀ i, i < n → (y i).natAbs ≤ m) : RenyiLe b (masked n 1 y) (simMask n) R := by
  have hg : ∀ (i : Nat) (w : Int), y i + 1 * w - y i = w := fun i w => by omega
  refine renyi_masks' b n m _ y hy hm (fun z hz => ?_) (fun z => ?_) hc
  · have h := dl_supp_map_coord (g := fun i w => y i + 1 * w) (ginv := fun i w => w - y i) hg hz
    exact ⟨h.1, fun i hi => wideN_supp (h.2 i hi)⟩
  · exact Std.le_trans (dl_pm_map_coord wideN n (fun i w => y i + 1 * w) (fun i w => w - y i) hg z)
      (prodTo_le (fun _ _ => pm_nonneg _ _) (fun i _ => wideN_le _))

/-- exp (n y) ≤ (1 / (1 − y))^n. -/
theorem exp_pow {x y R : Rat} {n : Nat} (h : x ≤ n * y) (y1 : y < 1) (hR : (1 / (1 - y)) ^ n ≤ R) : exp (ofRat x) ≤ ofRat R := by
  have u := isExp.up (ofRat y)
  have d : (0 : ℝ) < 1 - ofRat y := by have := Real.ofRat_lt.2 y1; rw [Real.ofRat_one] at this; grind
  have e : ofRat (1 / (1 - y)) * (1 - ofRat y) = 1 := by
    have : 1 / (1 - y) * (1 - y) = 1 := by grind
    have := congrArg ofRat this
    rwa [Real.ofRat_mul, Real.ofRat_sub, Real.ofRat_one] at this
  have a : exp (ofRat y) ≤ ofRat (1 / (1 - y)) := by
    apply Noise.le_of_mul_le (c := 1 - ofRat y) d
    grind
  have b := Real.ofRat_le.2 h
  rw [Real.ofRat_mul, Real.ofRat_natCast] at b
  refine Std.le_trans (exp_le_exp b) ?_
  rw [exp_nat_mul]
  refine Std.le_trans (pow_le_pow_left' (Std.le_of_lt (exp_pos _)) a n) ?_
  rw [← Real.ofRat_pow]; exact Real.ofRat_le.2 hR
theorem cast_sq (c : Rat) : (((1024 : Nat) : ℝ) + 1) * (((1024 : Nat) : ℝ) + 1) * ofRat c = ofRat ((1025 * 1025 : Nat) * c) := by
  rw [Real.ofRat_mul, Real.ofRat_natCast, Noise.cast_mul, show (1025 : Nat) = 1024 + 1 from rfl, Noise.cast_add, Noise.cast_one]
end Lighter.Nw
namespace Lighter
open Skel Nw
theorem convN : (∀ s, level65.Short s → RenyiLe 1024 (masked level65.d (-1) s) (simMask 2816) (1 + 1 / 2 ^ 19)) ∧
    ∀ y : Nat → Int, (∀ r, r < 49 → (y r).natAbs ≤ 8 * level65.eta * level65.d) → RenyiLe 1024 (masked 49 1 y) (simMask 49) (2 ^ 17) :=
  ⟨fun s hs => key_masks 1024 2816 4 (by decide) (by rw [cast_sq]; exact exp_pow (n := 1) (y := 3 / 2 ^ 21) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      s fun i hi => by have := hs i hi; have e : ((level65.eta : Nat) : Int) = 4 := rfl; omega,
   fun y hy => blind_masks 1024 49 90112 (by decide) (by rw [cast_sq]; exact exp_pow (n := 128) (y := 875 / 10000) (by decide +kernel) (by decide +kernel) (by decide +kernel))
      y hy⟩
end Lighter
