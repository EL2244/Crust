import Model.Lighter.TeSA
import Model.Lighter.Part
/-! Exponential moments of a block. -/
namespace Lighter.TeS
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
variable {p : Part} {L γ : Rat}

theorem bessel {n : Nat} {U : Nat → Nat → ℝ} (h : Orth n n U) (w : Nat → ℝ) :
    sumTo n (fun j => tmul n U w j * tmul n U w j) ≤ sumTo n fun i => w i * w i := by
  generalize hτ : tmul n U w = τ
  have e1 : sumTo n (fun i => w i * sumTo n fun j => U i j * τ j) = sumTo n fun j => τ j * τ j := by
    rw [sumTo_congr (g := fun i => sumTo n fun j => U i j * w i * τ j) (fun i _ => by
      rw [← sumTo_mul_left]; exact sumTo_congr fun j _ => by grind), sumTo_comm]
    exact sumTo_congr fun j _ => by rw [sumTo_mul_right, ← hτ]; rfl
  have e2 : sumTo n (fun i => sumTo n (fun j => U i j * τ j) * sumTo n fun j => U i j * τ j) = sumTo n fun j => τ j * τ j := by
    rw [← WordsAux.orth_sum h fun j j' => τ j * τ j']
    refine sumTo_congr fun i _ => ?_
    rw [← sumTo_mul_right]
    refine sumTo_congr fun j' _ => ?_
    rw [sumTo_congr (n := n) (f := fun j => U i j * (τ j * τ j')) (g := fun j => U i j * τ j * τ j') (fun j _ => by grind), sumTo_mul_right]
    grind
  have e3 : 0 ≤ sumTo n (fun i => (w i - sumTo n fun j => U i j * τ j) * (w i - sumTo n fun j => U i j * τ j)) :=
    sumTo_nonneg fun i _ => sq_nn _
  rw [sumTo_congr (g := fun i => w i * w i + -2 * (w i * sumTo n fun j => U i j * τ j)
    + sumTo n (fun j => U i j * τ j) * sumTo n fun j => U i j * τ j) (fun i _ => by grind), sumTo_add, sumTo_add, sumTo_mul_left, e1, e2] at e3
  grind

theorem gam_nonneg (h : p.Ok L) (hm : p.Mgf L γ) : 0 ≤ (1 + ofRat γ) * p.r2 := by
  have a := hm 1
  have b := Part.En_neg h fun e => exp (1 * p.xi L e)
  have c := (Part.mean_En p).mono (fun _ => 2) (fun e => exp (1 * p.xi L (-e)) + exp (1 * p.xi L e)) fun e => by
    have e1 : p.xi L (-e) = -p.xi L e := by unfold Part.xi; rw [Ring.intCast_neg]; grind
    have := add_one_le_exp (1 * p.xi L (-e)); have := add_one_le_exp (1 * p.xi L e)
    grind
  rw [(Part.mean_En p).const, (Part.mean_En p).add, b] at c
  apply Classical.byContradiction; intro hn
  have d := add_one_le_exp (-((1 + ofRat γ) * p.r2 * (1 * 1) / 2))
  have e := exp_mul_exp_neg ((1 + ofRat γ) * p.r2 * (1 * 1) / 2)
  have f := mul_le_right (Std.le_of_lt (exp_pos (-((1 + ofRat γ) * p.r2 * (1 * 1) / 2))))
    (show 1 ≤ exp ((1 + ofRat γ) * p.r2 * (1 * 1) / 2) by grind)
  grind

theorem lin_eq (h : p.Ok L) (B : Nat → ℝ) (o z : Nat → Int) : sumTo p.n (fun i => B i * p.xh L (p.mixed o z) i)
    = sumTo p.n fun j => tmul p.n p.U (fun i => B i * (o i : ℝ)) j * p.xi L (z j) := by
  have n0 : (0 : ℝ) < sqrt (p.n : ℝ) := sqrt_pos (Noise.cast_pos (Part.hada h).1)
  have i0 := Field.mul_inv_cancel (a := sqrt (p.n : ℝ)) (by grind)
  rw [sumTo_congr (g := fun i => sumTo p.n fun j => p.U i j * (B i * (o i : ℝ)) * p.xi L (z j)) (fun i _ => by
    unfold Part.xh Part.mixed
    rw [Ring.intCast_mul, intCast_sumTo, Field.div_eq_mul_inv, ← sumTo_mul_left, ← sumTo_mul_right, ← sumTo_mul_left]
    refine sumTo_congr fun j _ => ?_
    unfold Part.U Part.xi
    rw [Ring.intCast_mul, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    generalize (sqrt (p.n : ℝ))⁻¹ = u at *
    generalize (p.sv L)⁻¹ = v at *
    grind), sumTo_comm]
  exact sumTo_congr fun j _ => by rw [sumTo_mul_right]; rfl

theorem lin_mgf (h : p.Ok L) (hm : p.Mgf L γ) (B : Nat → ℝ) : p.Ex (fun x => exp (sumTo p.n fun i => B i * p.xh L x i))
    ≤ exp ((1 + ofRat γ) * p.r2 * sumTo p.n (fun i => B i * B i) / 2) := by
  unfold Part.Ex
  rw [(Part.comm_En p).vec 0 p.n _ (sgnE p.n) (mean_sgnE p.n).toLinExp, ← (mean_sgnE p.n).const (exp _)]
  refine sgnE_mono fun o ho => ?_
  have e : (fun z => exp (sumTo p.n fun i => B i * p.xh L (p.mixed o z) i))
      = fun z => prodTo p.n fun j => (fun j (e : Int) => exp (tmul p.n p.U (fun i => B i * (o i : ℝ)) j * p.xi L e)) j (z j) := by
    funext z; rw [lin_eq h, prodTo_exp]
  rw [e, vecE_prod (Part.mean_En p).toLinExp 0 p.n fun j (e : Int) => exp (tmul p.n p.U (fun i => B i * (o i : ℝ)) j * p.xi L e)]
  refine Std.le_trans (prodTo_le (fun j _ => (Pos.of_mean (Part.mean_En p)).nonneg fun _ => Std.le_of_lt (exp_pos _)) fun j _ => hm _) ?_
  rw [prodTo_exp]
  refine exp_le_exp ?_
  have b := bessel (Part.hada h).2.1 fun i => B i * (o i : ℝ)
  rw [sumTo_congr (n := p.n) (f := fun i => B i * (o i : ℝ) * (B i * (o i : ℝ))) (g := fun i => B i * B i) (fun i hi => by
    rcases ho i hi with e | e <;> rw [e] <;> simp only [Ring.intCast_neg, Ring.intCast_one] <;> grind)] at b
  have l := mul_le_left (gam_nonneg h hm) b
  rw [sumTo_congr (g := fun j => (1 + ofRat γ) * p.r2 / 2 * (tmul p.n p.U (fun i => B i * (o i : ℝ)) j * tmul p.n p.U (fun i => B i * (o i : ℝ)) j))
    (fun j _ => by grind), sumTo_mul_left]
  grind

theorem sum_blocks (p : Part) (hd : 0 < p.d) (F : Nat → Nat → ℝ) :
    sumTo p.n (fun i => F (i / p.d) i) = sumTo 32 fun a => sumTo p.d fun t => F a (p.d * a + t) := by
  unfold Part.n
  rw [sumTo_mul_index]
  refine sumTo_congr fun a _ => sumTo_congr fun t ht => ?_
  rw [Nat.mul_comm a, Nat.mul_add_div hd, Nat.div_eq_of_lt ht, Nat.add_zero]

theorem d_pos (h : p.Ok L) : 0 < p.d := by have := h.size; unfold Part.d; omega

theorem part_mgf (h : p.Ok L) (hm : p.Mgf L γ) (b : Nat → Nat → ℝ) :
    p.Ex (fun x => exp (-sumTo 32 fun a => p.ipb a (p.xh L x) (b a))) ≤ exp ((1 + ofRat γ) * p.r2 * sumTo 32 (fun a => p.ipb a (b a) (b a)) / 2) := by
  have l := lin_mgf h hm fun i => -b (i / p.d) i
  rw [sum_blocks p (d_pos h) fun a i => -b a i * -b a i] at l
  refine Std.le_trans (Std.le_of_eq ?_) (Std.le_trans l (Std.le_of_eq ?_))
  · congr 1; funext x
    rw [sum_blocks p (d_pos h) fun a i => -b a i * p.xh L x i, ← sumTo_neg]
    congr 1
    refine sumTo_congr fun a _ => ?_
    unfold Part.ipb; rw [← sumTo_neg]
    exact sumTo_congr fun t _ => by grind
  · congr 4; funext a
    unfold Part.ipb
    exact sumTo_congr fun t _ => by grind

theorem ipb_lin (p : Part) (a : Nat) (y u w : Nat → ℝ) (r s : ℝ) :
    p.ipb a y (fun i => r * u i + s * w i) = r * p.ipb a y u + s * p.ipb a y w := by
  unfold Part.ipb
  rw [← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add]
  exact sumTo_congr fun t _ => by grind

variable {R : Row}
theorem mgf_block (h : R.Ok) (h1 : R.p1.Mgf R.L γ) (h2 : R.p2.Mgf R.L γ) (ν : Sh) (e : Nat → Int × Int) :
    R.Ex (fun x => exp (sumTo 32 fun a => ((e a).1 : ℝ) * R.tht (ν false) a x + ((e a).2 : ℝ) * R.tht (ν true) a x))
      ≤ exp (sumTo 32 fun a => R.qf ν a (e a) + ofRat γ * R.ip0 a (R.bv ν (e a)) (R.bv ν (e a)) / 2) := by
  have a1 := part_mgf h.p1 h1 fun a => (R.bv ν (e a)).1
  have a2 := part_mgf h.p2 h2 fun a => (R.bv ν (e a)).2
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = sumTo 32 fun a => -(((e a).1 : ℝ) * R.ip0 a (R.dh (ν false)) (R.dh (ν false)) + ((e a).2 : ℝ) * R.ip0 a (R.dh (ν true)) (R.dh (ν true))) / 2 := ⟨_, rfl⟩
  have e1 : R.Ex (fun x => exp (sumTo 32 fun a => ((e a).1 : ℝ) * R.tht (ν false) a x + ((e a).2 : ℝ) * R.tht (ν true) a x))
      = exp k * (R.p2.Ex (fun y => exp (-sumTo 32 fun a => R.p2.ipb a (R.p2.xh R.L y) (R.bv ν (e a)).2))
        * R.p1.Ex (fun x => exp (-sumTo 32 fun a => R.p1.ipb a (R.p1.xh R.L x) (R.bv ν (e a)).1))) := by
    unfold Row.Ex
    rw [← (Part.mean_Ex R.p1).smul, ← (Part.mean_Ex R.p1).smul]
    congr 1; funext x
    rw [← lin_mul_right (Part.mean_Ex R.p2).toLinExp, ← (Part.mean_Ex R.p2).smul]
    congr 1; funext y
    rw [← exp_add, ← exp_add, hk, ← sumTo_neg, ← sumTo_neg, ← sumTo_add, ← sumTo_add]
    refine congrArg exp (sumTo_congr fun a _ => ?_)
    unfold Row.tht Row.ipb Row.bv
    simp only [ipb_lin]
    unfold Row.xh
    grind
  have n1 := (Pos.of_mean (Part.mean_Ex R.p1)).nonneg
    (F := fun x => exp (-sumTo 32 fun a => R.p1.ipb a (R.p1.xh R.L x) (R.bv ν (e a)).1)) fun _ => Std.le_of_lt (exp_pos _)
  have n2 := (Pos.of_mean (Part.mean_Ex R.p2)).nonneg
    (F := fun y => exp (-sumTo 32 fun a => R.p2.ipb a (R.p2.xh R.L y) (R.bv ν (e a)).2)) fun _ => Std.le_of_lt (exp_pos _)
  rw [e1]
  refine Std.le_trans (mul_le_left (Std.le_of_lt (exp_pos k)) (Noise.mul_le_mul4 n2 a2 n1 a1)) (Std.le_of_eq ?_)
  rw [← exp_add, ← exp_add]
  refine congrArg exp ?_
  rw [sumTo_congr (n := 32) (f := fun a => R.qf ν a (e a) + ofRat γ * R.ip0 a (R.bv ν (e a)) (R.bv ν (e a)) / 2)
    (g := fun a => -(((e a).1 : ℝ) * R.ip0 a (R.dh (ν false)) (R.dh (ν false)) + ((e a).2 : ℝ) * R.ip0 a (R.dh (ν true)) (R.dh (ν true))) / 2
      + ((1 + ofRat γ) * R.p2.r2 / 2 * R.p2.ipb a (R.bv ν (e a)).2 (R.bv ν (e a)).2
        + (1 + ofRat γ) * R.p1.r2 / 2 * R.p1.ipb a (R.bv ν (e a)).1 (R.bv ν (e a)).1)) (fun a _ => by
      unfold Row.qf
      rw [show R.ip0 a (R.bv ν (e a)) (R.bv ν (e a)) = R.p1.r2 * R.p1.ipb a (R.bv ν (e a)).1 (R.bv ν (e a)).1
        + R.p2.r2 * R.p2.ipb a (R.bv ν (e a)).2 (R.bv ν (e a)).2 from rfl]
      grind), sumTo_add, ← hk, sumTo_add, sumTo_mul_left, sumTo_mul_left]
  grind

theorem ipb_zero (p : Part) (a : Nat) (u w : Nat → ℝ) : p.ipb a (fun i => ((0 : Int) : ℝ) * u i + ((0 : Int) : ℝ) * w i)
    (fun i => ((0 : Int) : ℝ) * u i + ((0 : Int) : ℝ) * w i) = 0 := by
  rw [ipb_lin, Ring.intCast_zero]; grind

theorem mass_le (h : R.Ok) (h1 : R.p1.Mgf R.L γ) (h2 : R.p2.Mgf R.L γ) (ν : Sh) (T : Nat) (c : Nat → ℝ) (hc : ∀ t, 0 ≤ c t) (ex : Nat → Int × Int)
    {u : ℝ} (hu : ∀ a, a < 32 → sumTo T (fun t => c t * exp (R.qf ν a (ex t) + ofRat γ * R.ip0 a (R.bv ν (ex t)) (R.bv ν (ex t)) / 2)) ≤ u) :
    R.Ex (fun x => prodTo 32 fun a => 1 + sumTo T fun t => c t * exp (((ex t).1 : ℝ) * R.tht (ν false) a x + ((ex t).2 : ℝ) * R.tht (ν true) a x))
      ≤ (1 + u) ^ 32 := by
  have mE : Mean R.Ex := (Part.mean_Ex R.p1).bind (Part.mean_Ex R.p2) fun x y => (x, y)
  have z0 : ∀ a, R.ip0 a (R.bv ν (0, 0)) (R.bv ν (0, 0)) = 0 := fun a => by
    unfold Row.ip0 Row.bv; simp only [ipb_zero]; grind
  have l := prod_mean mE 32 (fun a (e : Int × Int) x => (e.1 : ℝ) * R.tht (ν false) a x + (e.2 : ℝ) * R.tht (ν true) a x)
    (fun a e => R.qf ν a e + ofRat γ * R.ip0 a (R.bv ν e) (R.bv ν e) / 2) (0, 0) (mgf_block h h1 h2 ν)
    (fun a => by unfold Row.qf; simp only [z0, Ring.intCast_zero]; grind) (fun a x => by simp only [Ring.intCast_zero]; grind)
    T c hc ex hu 32 (Nat.le_refl _) (fun _ => (0, 0)) fun _ _ => rfl
  rw [sumTo_eq_zero (fun a _ => by unfold Row.qf; simp only [z0, Ring.intCast_zero]; grind), exp_zero, Semiring.mul_one] at l
  refine Std.le_trans (Std.le_of_eq ?_) l
  congr 1; funext x
  rw [sumTo_eq_zero (n := 32) (fun a _ => by simp only [Ring.intCast_zero]; grind), exp_zero, Semiring.mul_one]
end Lighter.TeS
