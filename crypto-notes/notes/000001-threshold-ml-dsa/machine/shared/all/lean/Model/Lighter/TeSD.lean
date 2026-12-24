import Model.Lighter.TeSB
import Model.Lighter.TeSC
/-! The shifts: exponent, norms and kernels. -/
namespace Lighter.TeS
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Lighter.Row Lighter.Level
variable {p : Part} {L : Rat} {R : Row}

theorem icast {a b : Int} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Real.ofRat_le.2 (Rat.intCast_le_intCast.2 h)
noncomputable def zz (R : Row) : ℝ := ofRat (R.L / R.Lp ^ 2)
theorem L_pos (h : p.Ok L) : 0 < ofRat L := Real.ofRat_lt (r := 0).2 (by have := h.num.2.2.2.2.2.2.1; grind)
theorem Lp_eq (R : Row) : ofRat R.Lp = ofRat R.L * (16291530648 / 16291530649) := by
  unfold Row.Lp
  rw [Real.ofRat_div, Real.ofRat_mul, Real.ofRat_natCast, Real.ofRat_natCast, show ((16291530649 : Nat) : ℝ) = 16291530649 from rfl,
    show ((16291530649 - 1 : Nat) : ℝ) = 16291530648 from rfl]
  grind
theorem zz_eq (h : R.Ok) : zz R * ofRat R.L = 16291530649 / 16291530648 * (16291530649 / 16291530648) := by
  have l := L_pos h.p1
  have i := Field.mul_inv_cancel (a := ofRat R.L) (by grind)
  unfold zz
  rw [Real.ofRat_div, Real.ofRat_pow, Lp_eq, Semiring.pow_two, Field.div_eq_mul_inv (ofRat R.L), Field.inv_mul, Field.inv_mul]
  generalize (ofRat R.L)⁻¹ = u at *
  grind
theorem zz_pos (h : R.Ok) : 0 < zz R := by
  have l := L_pos h.p1
  have e := zz_eq h
  apply Classical.byContradiction; intro hn
  have := mul_le_right (Std.le_of_lt l) (show zz R ≤ 0 by grind)
  grind
theorem r2_al (h : p.Ok L) : p.r2 * (1 + ofRat p.al) = 1 := by
  have a := h.num.1
  unfold Part.r2
  rw [← Real.ofRat_one, ← Real.ofRat_add, ← Real.ofRat_mul]
  congr 1
  have : 1 + p.al ≠ 0 := by grind
  grind

theorem scal (h : p.Ok L) {z : ℝ} (hz : z * ofRat L = 16291530649 / 16291530648 * (16291530649 / 16291530648)) (a b : ℝ) :
    p.r2 * ((p.G : ℝ) * a * (16291530649 / 16291530648) / (p.sv L * p.r2) * ((p.G : ℝ) * b * (16291530649 / 16291530648) / (p.sv L * p.r2)))
      = z * ((p.G : ℝ) * (a * b)) ∧
    a / p.sv L * ((p.G : ℝ) * b * (16291530649 / 16291530648) / (p.sv L * p.r2)) = a * b / (ofRat L * (16291530648 / 16291530649)) := by
  have q := Part.sv_sq h
  have s := (Part.sv_range h).1
  have r := (Part.r2_range h).1
  have l := L_pos h
  have i1 := Field.mul_inv_cancel (a := p.sv L) (by grind)
  have i2 := Field.mul_inv_cancel (a := p.r2) (by grind)
  have i3 := Field.mul_inv_cancel (a := ofRat L) (by grind)
  have k : (p.G : ℝ) * ((p.sv L)⁻¹ * (p.sv L)⁻¹ * p.r2⁻¹) = (ofRat L)⁻¹ := by
    have : (p.G : ℝ) * ofRat L * ((p.sv L)⁻¹ * (p.sv L)⁻¹ * p.r2⁻¹) = 1 := by rw [← q]; grind
    grind
  have z' : z = 16291530649 / 16291530648 * (16291530649 / 16291530648) * (ofRat L)⁻¹ := by rw [← hz]; grind
  rw [Field.div_eq_mul_inv _ (p.sv L * p.r2), Field.div_eq_mul_inv _ (p.sv L * p.r2), Field.div_eq_mul_inv a (p.sv L),
    Field.div_eq_mul_inv (a * b), Field.inv_mul, Field.inv_mul, z', ← k]
  generalize (p.sv L)⁻¹ = u at *
  generalize p.r2⁻¹ = v at *
  constructor <;> grind

/-- The shift for one polynomial in each attempt. -/
def shv (R : Row) (s : Nat → Int) (c : Nat → NP Int) : XI :=
  (fun i => if i < R.p1.n then R.p1.G * shift s (c (i / R.d1)) (i % R.d1) else 0,
   fun i => if i < R.p2.n then R.p2.G * shift s (c (i / R.d2)) (R.d1 + i % R.d2) else 0)
theorem nu_shv (R : Row) (s : Nat → Int) (c : Nat → NP Int × NP Int) (j : Bool) : R.nu s c j = shv R s fun a => ch (c a) j := rfl
theorem dims (h : R.Ok) : R.p1.d = R.d1 ∧ R.p2.d = R.d2 := by
  unfold Part.d Level.d1 Level.d2; rw [h.dims.1, h.dims.2.1]; exact ⟨rfl, rfl⟩
theorem at_idx {d a t : Nat} (ha : a < 32) (ht : t < d) : d * a + t < 32 * d ∧ (d * a + t) / d = a ∧ (d * a + t) % d = t := by
  refine ⟨?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_left d (show a + 1 ≤ 32 by omega); rw [Nat.mul_add] at this; omega
  · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
theorem shv_at (h : R.Ok) (s : Nat → Int) (c : Nat → NP Int) {a : Nat} (ha : a < 32) :
    (∀ t, t < R.d1 → (shv R s c).1 (R.d1 * a + t) = R.p1.G * shift s (c a) t) ∧
    ∀ t, t < R.d2 → (shv R s c).2 (R.d2 * a + t) = R.p2.G * shift s (c a) (R.d1 + t) := by
  have d := dims h
  constructor <;> intro t ht <;> have k := at_idx ha ht <;> unfold shv Part.n <;> simp only [d.1, d.2]
  · rw [if_pos k.1, k.2.1, k.2.2]
  · rw [if_pos k.1, k.2.1, k.2.2]

theorem ipb_shv (h : R.Ok) (s : Nat → Int) (c : Nat → NP Int) {a : Nat} (ha : a < 32) :
    R.p1.r2 * R.p1.ipb a (R.dh (shv R s c)).1 (R.dh (shv R s c)).1
      = zz R * ((R.p1.G * sumTo R.d1 (fun t => shift s (c a) t * shift s (c a) t) : Int) : ℝ) ∧
    R.p2.r2 * R.p2.ipb a (R.dh (shv R s c)).2 (R.dh (shv R s c)).2
      = zz R * ((R.p2.G * sumTo R.d2 (fun t => shift s (c a) (R.d1 + t) * shift s (c a) (R.d1 + t)) : Int) : ℝ) := by
  have d := dims h
  have k := shv_at h s c ha
  constructor
  · unfold Part.ipb Row.dh Part.dh
    rw [d.1, ← sumTo_mul_left, ← sumTo_mul_left, intCast_sumTo, ← sumTo_mul_left]
    refine sumTo_congr fun t ht => ?_
    simp only [k.1 t ht, Ring.intCast_mul, Ring.intCast_natCast]
    exact (scal h.p1 (zz_eq h) _ _).1
  · unfold Part.ipb Row.dh Part.dh
    rw [d.2, ← sumTo_mul_left, ← sumTo_mul_left, intCast_sumTo, ← sumTo_mul_left]
    refine sumTo_congr fun t ht => ?_
    simp only [k.2 t ht, Ring.intCast_mul, Ring.intCast_natCast]
    exact (scal h.p2 (zz_eq h) _ _).1

theorem ip0_shv (h : R.Ok) (s : Nat → Int) (c : Nat → NP Int) {a : Nat} (ha : a < 32) :
    R.ip0 a (R.dh (shv R s c)) (R.dh (shv R s c)) = 2 * zz R * ((NP.ip (auto (c a)) (R.Gam s) : Int) : ℝ) := by
  have k := ipb_shv h s c ha
  have e := congrArg (fun x : Int => (x : ℝ)) (sq_both h s (c a))
  simp only [Ring.intCast_add] at e
  rw [Ring.intCast_mul 2, show ((2 : Int) : ℝ) = 2 from rfl] at e
  unfold Row.ip0
  rw [k.1, k.2]; grind

theorem ipb_x (h : R.Ok) (s : Nat → Int) (c : Nat → NP Int) {a : Nat} (ha : a < 32) (x : XI) :
    R.ipb a (R.xh x) (R.dh (shv R s c)) = ((sumTo R.d1 (fun t => R.nonce x a t * shift s (c a) t)
      + sumTo R.d2 (fun t => R.nonce x a (R.d1 + t) * shift s (c a) (R.d1 + t)) : Int) : ℝ) / ofRat R.Lp := by
  have d := dims h
  have k := shv_at h s c ha
  unfold Row.ipb Part.ipb Row.dh Part.dh Row.xh Part.xh
  rw [d.1, d.2, Ring.intCast_add, intCast_sumTo, intCast_sumTo, Field.div_eq_mul_inv (_ + _), Semiring.right_distrib,
    ← sumTo_mul_right, ← sumTo_mul_right, Lp_eq]
  congr 1
  · refine sumTo_congr fun t ht => ?_
    unfold Row.nonce
    simp only [k.1 t ht, Ring.intCast_mul, Ring.intCast_natCast, if_pos ht]
    rw [(scal h.p1 (zz_eq h) _ _).2, Field.div_eq_mul_inv]
  · refine sumTo_congr fun t ht => ?_
    unfold Row.nonce
    rw [if_neg (by omega), if_pos (by unfold Level.d; omega), Nat.add_sub_cancel_left]
    simp only [k.2 t ht, Ring.intCast_mul, Ring.intCast_natCast]
    rw [(scal h.p2 (zz_eq h) _ _).2, Field.div_eq_mul_inv]

theorem tht_eq (h : R.Ok) (s : Nat → Int) (c : Nat → NP Int × NP Int) {a : Nat} (ha : a < 32) (j : Bool) (x : XI) :
    R.tht (R.nu s c j) a x = ((R.tj s c a j x : Int) : ℝ) / ofRat R.Lp - R.xi (R.nu s c) a j / (2 * 16291530649) := by
  have l := L_pos h.p1
  have i := Field.mul_inv_cancel (a := ofRat R.L) (by grind)
  have z' : zz R = 16291530649 / 16291530648 * (16291530649 / 16291530648) * (ofRat R.L)⁻¹ := by rw [← zz_eq h]; grind
  unfold Row.tht Row.xi Row.tj
  rw [nu_shv, ipb_x h _ _ ha, ip0_shv h _ _ ha, expo_eq, Ring.intCast_sub, Ring.intCast_neg, Lp_eq, z',
    Field.div_eq_mul_inv _ (ofRat R.L * _), Field.div_eq_mul_inv _ (ofRat R.L * _), Field.inv_mul]
  generalize (ofRat R.L)⁻¹ = u at *
  grind

theorem nu_supp (R : Row) (s : Nat → Int) (c : Nat → NP Int × NP Int) (j : Bool) : Supp R.p1.n (R.nu s c j).1 ∧ Supp R.p2.n (R.nu s c j).2 :=
  ⟨fun i hi => if_neg (by omega), fun i hi => if_neg (by omega)⟩

theorem bv_one (R : Row) (ν : Sh) : R.bv ν (1, 0) = R.dh (ν false) ∧ R.bv ν (0, 1) = R.dh (ν true) := by
  unfold Row.bv
  constructor <;> refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only [Ring.intCast_one, Ring.intCast_zero] <;> grind

theorem bv_sum (R : Row) (s : Nat → Int) (c : Nat → NP Int × NP Int) : R.bv (R.nu s c) (1, 1) = R.dh (shv R s fun a => (c a).1 + (c a).2) := by
  unfold Row.bv Row.dh Part.dh
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only [nu_shv, shv, ch, shift_add, Ring.intCast_one] <;> split <;>
    simp only [Ring.intCast_mul, Ring.intCast_add, Ring.intCast_zero, Bool.false_eq_true, if_false, if_true] <;> grind

theorem ipb_sq (p : Part) (a : Nat) (u : Nat → ℝ) : 0 ≤ p.ipb a u u := sumTo_nonneg fun _ _ => sq_nn _
theorem ipb_comm (p : Part) (a : Nat) (u w : Nat → ℝ) : p.ipb a u w = p.ipb a w u := sumTo_congr fun _ _ => by grind
theorem ipb_form (p : Part) (a : Nat) (u w : Nat → ℝ) (r s : ℝ) : p.ipb a (fun i => r * u i + s * w i) (fun i => r * u i + s * w i)
    = r * r * p.ipb a u u + s * s * p.ipb a w w + 2 * (r * s) * p.ipb a u w := by
  rw [ipb_lin, ipb_comm p a _ u, ipb_comm p a _ w, ipb_lin, ipb_lin, ipb_comm p a w u]; grind

theorem ip0_bv (R : Row) (ν : Sh) (a : Nat) (e : Int × Int) : R.ip0 a (R.bv ν e) (R.bv ν e) = (e.1 : ℝ) * e.1 * R.xi ν a false
    + (e.2 : ℝ) * e.2 * R.xi ν a true + (e.1 : ℝ) * e.2 * (R.ip0 a (R.bv ν (1, 1)) (R.bv ν (1, 1)) - R.xi ν a false - R.xi ν a true) := by
  unfold Row.xi Row.ip0 Row.bv
  simp only [ipb_form, Ring.intCast_one]
  grind

theorem coord_le (h : p.Ok L) {z : ℝ} (hz : z * ofRat L = 16291530649 / 16291530648 * (16291530649 / 16291530648)) (z0 : 0 ≤ z) {y : Int} {m : Nat}
    (hy : y * y ≤ (m : Int)) {ν : Nat → Int} {i : Nat} (hν : ν i = p.G * y) :
    p.dh L ν i * p.dh L ν i ≤ (1 + ofRat p.al) * (p.G : ℝ) * z * (m : ℝ) := by
  have k := (scal h hz (y : ℝ) (y : ℝ)).1
  have r := r2_al h
  have c := icast hy
  rw [Ring.intCast_mul, Ring.intCast_natCast] at c
  have a0 : 0 ≤ ofRat p.al := Real.ofRat_le (r := 0).2 (by have := h.num.1; grind)
  have l := mul_le_left (mul_nonneg' (mul_nonneg' (show 0 ≤ 1 + ofRat p.al by grind) (Noise.cast_nonneg (K := ℝ) p.G)) z0) c
  unfold Part.dh
  rw [hν, Ring.intCast_mul, Ring.intCast_natCast]
  generalize (p.G : ℝ) * (y : ℝ) * (16291530649 / 16291530648) / (p.sv L * p.r2) = w at *
  have : w * w = (1 + ofRat p.al) * (p.r2 * (w * w)) := by grind
  rw [this, k]; grind

variable {ν : Sh} {B2 Bp2 D B12 c1 c2 : Rat}
theorem norms (h : R.Ok) {s : Nat → Int} {c : Nat → NP Int × NP Int} (hi : R.Input s c) {b b' : Nat} (hf : R.NormsFit B2 Bp2 D B12 c1 c2 b b') :
    R.Norms (R.nu s c) B2 Bp2 D B12 c1 c2 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := hf
  have I : ∀ a, a < 32 → IntB R s (c a) b b' := fun a ha => intB hi.1 hi.2.1 (hi.2.2 a ha) f1 f2 f3 f4 f5
  have z := zz_pos h
  have z2 : 0 ≤ 2 * zz R := by grind
  have g6 := Real.ofRat_le.2 f6
  have g7 := Real.ofRat_le.2 f7
  have g8 := Real.ofRat_le.2 f8
  have g9 := Real.ofRat_le.2 f9
  have g10 := Real.ofRat_le.2 f10
  have g11 := Real.ofRat_le.2 f11
  simp only [Real.ofRat_mul, Real.ofRat_add, Real.ofRat_intCast, Real.ofRat_natCast, Real.ofRat_one, Real.ofRat_ofNat] at g6 g7 g8 g9 g10 g11
  rw [show ofRat (R.L / R.Lp ^ 2) = zz R from rfl] at g6 g7 g8 g9 g10 g11
  rw [show ofRat (8 : Rat) = 8 from rfl] at g8
  have r1 := (Part.r2_range h.p1).1
  have r2 := (Part.r2_range h.p2).1
  have d := dims h
  refine ⟨fun a j ha => ⟨?_, ?_⟩, fun a ha => ?_, fun a ha => ?_, fun a j ha => ?_, fun j i => ⟨?_, ?_⟩⟩
  · have := mul_nonneg' (show 0 ≤ R.p1.r2 by grind) (ipb_sq R.p1 a (R.dh (R.nu s c j)).1)
    have := mul_nonneg' (show 0 ≤ R.p2.r2 by grind) (ipb_sq R.p2 a (R.dh (R.nu s c j)).2)
    unfold Row.xi Row.ip0; grind
  · unfold Row.xi
    rw [nu_shv, ip0_shv h _ _ ha]
    exact Std.le_trans (mul_le_left z2 (icast ((I a ha).one j).1)) g6
  · rw [bv_sum, ip0_shv h _ _ ha]
    exact Std.le_trans (mul_le_left z2 (icast (I a ha).sum)) g7
  · unfold Row.xi
    rw [nu_shv, nu_shv, ip0_shv h _ _ ha, ip0_shv h _ _ ha]
    have l1 := mul_le_left z2 (icast (I a ha).diff.1)
    have l2 := mul_le_left z2 (icast (I a ha).diff.2)
    rw [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_natCast, show ((4 : Int) : ℝ) = 4 from rfl] at l1 l2
    simp only [ch, Bool.false_eq_true, if_false, if_true]
    constructor <;> grind
  · rw [nu_shv, (ipb_shv h _ _ ha).1, sq_one, Ring.intCast_mul, Ring.intCast_natCast]
    have l := mul_le_left (mul_nonneg' (Noise.cast_nonneg (K := ℝ) R.p1.G) (Std.le_of_lt z)) (icast ((I a ha).one j).2)
    grind
  · refine Std.le_trans ?_ g10
    by_cases hi' : i < R.p1.n
    · have dp := d_pos h.p1
      have a32 : i / R.d1 < 32 := by rw [← d.1]; exact Nat.div_lt_of_lt_mul (by unfold Part.n at hi'; omega)
      have m := Nat.mod_lt i (show 0 < R.d1 by omega)
      exact coord_le h.p1 (zz_eq h) (Std.le_of_lt z) ((I _ a32).coord j (i % R.d1) (by unfold Level.d; omega)) (if_pos hi')
    · exact coord_le h.p1 (zz_eq h) (Std.le_of_lt z) (y := 0) (by omega) ((if_neg hi').trans (by omega))
  · refine Std.le_trans ?_ g11
    by_cases hi' : i < R.p2.n
    · have dp := d_pos h.p2
      have a32 : i / R.d2 < 32 := by rw [← d.2]; exact Nat.div_lt_of_lt_mul (by unfold Part.n at hi'; omega)
      have m := Nat.mod_lt i (show 0 < R.d2 by omega)
      exact coord_le h.p2 (zz_eq h) (Std.le_of_lt z) ((I _ a32).coord j (R.d1 + i % R.d2) (by unfold Level.d; omega)) (if_pos hi')
    · exact coord_le h.p2 (zz_eq h) (Std.le_of_lt z) (y := 0) (by omega) ((if_neg hi').trans (by omega))

theorem chb_part (p : Part) (a : Nat) (u w : Nat → ℝ) {c m : ℝ} {x : Nat} (hu : ∀ i, u i * u i ≤ c) (hw : ∀ i, w i * w i ≤ c)
    (h : cosh ((x : ℝ) * x * c) ≤ exp (m * ((x : ℝ) * x * c))) (e : Int × Int) (he : e.1.natAbs + e.2.natAbs ≤ x) :
    0 ≤ p.chb a (fun i => (e.1 : ℝ) * u i + (e.2 : ℝ) * w i) (fun i => (e.1 : ℝ) * u i + (e.2 : ℝ) * w i) ∧
    p.chb a (fun i => (e.1 : ℝ) * u i + (e.2 : ℝ) * w i) (fun i => (e.1 : ℝ) * u i + (e.2 : ℝ) * w i)
      ≤ exp (m * p.ipb a (fun i => (e.1 : ℝ) * u i + (e.2 : ℝ) * w i) fun i => (e.1 : ℝ) * u i + (e.2 : ℝ) * w i) := by
  unfold Part.chb Part.ipb
  refine ⟨prodTo_nonneg fun _ _ => cosh_nonneg _, ?_⟩
  rw [← sumTo_mul_left, ← prodTo_exp]
  refine prodTo_le (fun _ _ => cosh_nonneg _) fun t _ => cosh_slope (sq_nn _) ?_ h
  generalize p.d * a + t = i
  have q1 := sq_nn (u i - w i)
  have q2 := sq_nn (u i + w i)
  have l := form_le (C := u i * w i) (hu i) (hw i) ⟨by grind, by grind⟩ (Std.le_trans (sq_nn _) (hu i)) e he
  grind

theorem chb_le (h : R.Ok) (hn : R.Norms ν B2 Bp2 D B12 c1 c2) {x : Nat} {m1 m2 sl ex : Rat} (hm : 0 ≤ m1 ∧ 0 ≤ m2 ∧ 0 ≤ ex)
    (h1 : cosh (ofRat (x * x * c1)) ≤ exp (ofRat (m1 * (x * x * c1)))) (h2 : cosh (ofRat (x * x * c2)) ≤ exp (ofRat (m2 * (x * x * c2))))
    (h3 : m2 * (1 + R.p2.al) ≤ sl) (h4 : (m1 * (1 + R.p1.al) - sl) * (x * x * B12) ≤ ex) {a : Nat} (ha : a < 32) (e : Int × Int)
    (he : e.1.natAbs + e.2.natAbs ≤ x) :
    0 ≤ R.chb a (R.bv ν e) (R.bv ν e) ∧ R.chb a (R.bv ν e) (R.bv ν e) ≤ exp (ofRat sl * R.ip0 a (R.bv ν e) (R.bv ν e) + ofRat ex) := by
  have g3 := Real.ofRat_le.2 h3
  have g4 := Real.ofRat_le.2 h4
  have g5 := ofRat_nonneg hm.2.2
  simp only [Real.ofRat_mul, Real.ofRat_add, Real.ofRat_sub, Real.ofRat_natCast, Real.ofRat_one] at h1 h2 g3 g4
  have a1 := chb_part R.p1 a _ _ (fun i => (hn.coord false i).1) (fun i => (hn.coord true i).1) h1 e he
  have a2 := chb_part R.p2 a _ _ (fun i => (hn.coord false i).2) (fun i => (hn.coord true i).2) h2 e he
  refine ⟨mul_nonneg' a1.1 a2.1, Std.le_trans (Noise.mul_le_mul4 a1.1 a1.2 a2.1 a2.2) ?_⟩
  rw [← exp_add]
  refine exp_le_exp ?_
  have r1 : 0 ≤ R.p1.r2 := by have := (Part.r2_range h.p1).1; grind
  have r2 : 0 ≤ R.p2.r2 := by have := (Part.r2_range h.p2).1; grind
  have q1 := mul_nonneg' r1 (ipb_sq R.p1 a fun i => (1 : ℝ) * (R.dh (ν false)).1 i + (-1 : ℝ) * (R.dh (ν true)).1 i)
  have q2 := mul_nonneg' r1 (ipb_sq R.p1 a fun i => (1 : ℝ) * (R.dh (ν false)).1 i + (1 : ℝ) * (R.dh (ν true)).1 i)
  rw [ipb_form] at q1 q2
  have l := form_le (C := R.p1.r2 * R.p1.ipb a (R.dh (ν false)).1 (R.dh (ν true)).1) (hn.one a false ha) (hn.one a true ha) ⟨by grind, by grind⟩
    (Std.le_trans (mul_nonneg' r1 (ipb_sq _ _ _)) (hn.one a false ha)) e he
  have e1 : R.p1.r2 * R.p1.ipb a (R.bv ν e).1 (R.bv ν e).1 ≤ (x : ℝ) * x * ofRat B12 := by
    unfold Row.bv; rw [ipb_form]; grind
  have p1 := mul_nonneg' r1 (ipb_sq R.p1 a (R.bv ν e).1)
  have p2 := mul_nonneg' r2 (ipb_sq R.p2 a (R.bv ν e).2)
  have k1 := r2_al h.p1
  have k2 := r2_al h.p2
  show ofRat m1 * R.p1.ipb a (R.bv ν e).1 (R.bv ν e).1 + ofRat m2 * R.p2.ipb a (R.bv ν e).2 (R.bv ν e).2 ≤ _
  unfold Row.ip0
  generalize R.p1.ipb a (R.bv ν e).1 (R.bv ν e).1 = A1 at *
  generalize R.p2.ipb a (R.bv ν e).2 (R.bv ν e).2 = A2 at *
  have s1 : ofRat m1 * A1 = ofRat m1 * (1 + ofRat R.p1.al) * (R.p1.r2 * A1) := by grind
  have s2 : ofRat m2 * A2 = ofRat m2 * (1 + ofRat R.p2.al) * (R.p2.r2 * A2) := by grind
  have t2 := mul_le_right p2 g3
  rw [s1, s2]
  by_cases c : ofRat m1 * (1 + ofRat R.p1.al) ≤ ofRat sl
  · have t1 := mul_le_right p1 c
    grind
  · have t1 := mul_le_left (c := ofRat m1 * (1 + ofRat R.p1.al) - ofRat sl) (by grind) e1
    grind
end Lighter.TeS
