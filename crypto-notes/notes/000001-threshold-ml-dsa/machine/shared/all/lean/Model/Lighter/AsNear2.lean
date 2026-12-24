import Model.Lighter.AsNear1
import Model.Lighter.AsHid3
/-! The factors of the upper density, and the telescope. -/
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

def fam (a0 a1 a2 : ℝ) (g : Nat → ℝ) : Nat → ℝ
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | t + 3 => g t
noncomputable def BB (R : Row) (ν : Sh) (ex : Nat → Int × Int) : Nat → XR
  | 0 => (fun _ => 0, fun _ => 0)
  | 1 => R.dh (ν false)
  | 2 => R.dh (ν true)
  | t + 3 => R.bv ν (ex t)
theorem sum_fam (T : Nat) (a0 a1 a2 : ℝ) (g : Nat → ℝ) (ex : Nat → Int × Int) (X : XR → ℝ) :
    sumTo (T + 3) (fun t => fam a0 a1 a2 g t * X (BB R ν ex t))
      = a0 * X (fun _ => 0, fun _ => 0) + a1 * X (R.dh (ν false)) + a2 * X (R.dh (ν true)) + sumTo T fun t => g t * X (R.bv ν (ex t)) := by
  rw [sumTo_succ', sumTo_succ', sumTo_succ']
  show a0 * X (fun _ => 0, fun _ => 0) + (a1 * X (R.dh (ν false)) + (a2 * X (R.dh (ν true)) + sumTo T fun t => g t * X (R.bv ν (ex t)))) = _
  grind
theorem ipb_zero (q : Part) (a : Nat) (u : Nat → ℝ) : q.ipb a u (fun _ => 0) = 0 := sumTo_eq_zero fun _ _ => Semiring.mul_zero _
theorem Xb_zero (a : Nat) (x : XI) : Xb R a (fun _ => 0, fun _ => 0) x = 1 := by
  unfold Xb Row.ipb Row.ip0
  simp only [ipb_zero]
  rw [← exp_zero]; congr 1; grind
theorem Kc1_zero (q : Part) (a : Nat) (y : Nat → ℝ) : Kc1 q a (fun _ => 0) y = 1 := by
  unfold Kc1
  rw [← prodTo_one (R := ℝ) q.d]
  apply prodTo_congr; intro t _
  have e : (-(0 * 0 / 2) : ℝ) = 0 := by grind
  unfold cosh
  rw [Semiring.zero_mul, e, AddCommGroup.neg_zero, exp_zero]; grind
theorem Kc_zero (a : Nat) (y : XR) : Kc R a (fun _ => 0, fun _ => 0) y = 1 := by
  unfold Kc; rw [Kc1_zero, Kc1_zero, Semiring.mul_one]
theorem Xb_dh (a : Nat) (μ x : XI) : Xb R a (R.dh μ) x = exp (R.tht μ a x) := rfl
theorem ipb_lin (q : Part) (a : Nat) (u w w' : Nat → ℝ) (c c' : ℝ) :
    q.ipb a u (fun i => c * w i + c' * w' i) = c * q.ipb a u w + c' * q.ipb a u w' := by
  unfold Part.ipb
  rw [← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add]
  exact sumTo_congr fun _ _ => by grind
theorem Xb_bv (a : Nat) (e : Int × Int) (x : XI) : exp (R.qf ν a e) * Xb R a (R.bv ν e) x
    = exp ((e.1 : ℝ) * R.tht (ν false) a x + (e.2 : ℝ) * R.tht (ν true) a x) := by
  unfold Xb Row.qf Row.tht
  rw [← exp_add]; congr 1
  have e1 : R.ipb a (R.xh x) (R.bv ν e) = (e.1 : ℝ) * R.ipb a (R.xh x) (R.dh (ν false)) + (e.2 : ℝ) * R.ipb a (R.xh x) (R.dh (ν true)) := by
    unfold Row.ipb Row.bv
    simp only [ipb_lin]; grind
  rw [e1]; grind

theorem plus_spec (x : ℝ) : 0 ≤ plus x ∧ x ≤ plus x ∧ (plus x = 0 ∨ plus x = x) := by
  unfold plus
  rcases BasicAux.ab_cases x with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;> grind

theorem Kb_sub {q : Part} {L : Rat} (h : q.Ok L) (μ : Bool → Nat → Int) {a : Nat} {j : Bool} (hb : b a = some j) (y x : Nat → ℝ) :
    q.Kb L N a (sub q L μ b y) x = q.Kb L N a (fun i => y i - q.dh L (μ j) i) x := by
  have d0 : 0 < q.d := by have := h.size.2.2.1; unfold Part.d; omega
  unfold Part.Kb
  apply prodTo_congr; intro t ht
  have e : (q.d * a + t) / q.d = a := by rw [Nat.mul_add_div d0, Nat.div_eq_of_lt ht, Nat.add_zero]
  have e' : selI q.d μ b (q.d * a + t) = μ j (q.d * a + t) := by unfold selI; rw [e, hb]
  unfold sub Part.dh
  rw [e']
theorem tilt (h1 : R.p1.Ok R.L) (h2 : R.p2.Ok R.L) {a : Nat} {j : Bool} (hb : b a = some j) (y : XR) (x : XI) :
    R.Kb N a (sub2 R ν b y) (R.xh x) = exp (R.tht (ν j) a x) * R.Kb N a y (R.ctr (ν j) x) := by
  have t1 := Part.tilt_Kb h1 N a (ν j).1 x.1 y.1
  have t2 := Part.tilt_Kb h2 N a (ν j).2 x.2 y.2
  have e : exp (R.tht (ν j) a x) = exp (-R.p1.ipb a (R.p1.xh R.L x.1) (R.p1.dh R.L (ν j).1) - R.p1.r2 * R.p1.ipb a (R.p1.dh R.L (ν j).1) (R.p1.dh R.L (ν j).1) / 2)
      * exp (-R.p2.ipb a (R.p2.xh R.L x.2) (R.p2.dh R.L (ν j).2) - R.p2.r2 * R.p2.ipb a (R.p2.dh R.L (ν j).2) (R.p2.dh R.L (ν j).2) / 2) := by
    rw [← exp_add]; congr 1
    unfold Row.tht Row.ipb Row.ip0 Row.xh Row.dh
    grind
  show R.p1.Kb R.L N a (sub R.p1 R.L (n1 ν) b y.1) (R.p1.xh R.L x.1) * R.p2.Kb R.L N a (sub R.p2 R.L (n2 ν) b y.2) (R.p2.xh R.L x.2)
    = _ * (R.p1.Kb R.L N a y.1 (R.p1.ctr R.L (ν j).1 x.1) * R.p2.Kb R.L N a y.2 (R.p2.ctr R.L (ν j).2 x.2))
  rw [Kb_sub h1 _ hb, Kb_sub h2 _ hb, e]
  show R.p1.Kb R.L N a (fun i => y.1 i - R.p1.dh R.L (ν j).1 i) _ * R.p2.Kb R.L N a (fun i => y.2 i - R.p2.dh R.L (ν j).2 i) _ = _
  rw [← t1, ← t2]; grind

/-- The inverse of the weight of a rejection. -/
noncomputable def iw (p : Nat → ℝ) (u : Nat × Nat) : ℝ := (1 - p u.1 - p u.2)⁻¹
theorem iw_facts (hC : RF C) (T : R.Test C ν p A A' ok) {u : Nat × Nat} (hu : In2 u) : 0 < p u.1 ∧ 0 < p u.2 ∧ 0 < iw p u ∧
    iw p u - p u.1 * iw p u - p u.2 * iw p u = 1 ∧ p u.1 * iw p u + p u.2 * iw p u ≤ ofRat C.psi ∧ (1 - ofRat C.pmax) * iw p u ≤ 1 := by
  obtain ⟨a1, a2⟩ := T.p_range _ hu.1
  obtain ⟨b1, b2⟩ := T.p_range _ hu.2
  obtain ⟨_, c2, c3, c4, _⟩ := hC.pmax
  have w : 0 < 1 - p u.1 - p u.2 := by grind
  have m := Field.mul_inv_cancel (a := 1 - p u.1 - p u.2) (by grind)
  have i0 := Noise.inv_pos' w
  unfold iw
  generalize (1 - p u.1 - p u.2)⁻¹ = i at *
  have k := mul_le_left (c := ofRat C.psi + 1) (a := 1 - ofRat C.pmax) (b := 1 - p u.1 - p u.2) (by grind) (by grind)
  have k2 : i ≤ ofRat C.psi + 1 := Noise.le_of_mul_le w (by grind)
  have k3 := mul_le_right (c := i) (a := 1 - ofRat C.pmax) (b := 1 - p u.1 - p u.2) (by grind) (by grind)
  exact ⟨a1, b1, i0, by grind, by grind, by grind⟩

section
variable (T : R.Test C ν p A A' ok) (v : Vs)
noncomputable def gq (a t : Nat) : ℝ := T.c t * exp (R.qf ν a (T.ex t))
noncomputable def al0 (p : Nat → ℝ) (v : Vs) (a : Nat) : Nat → ℝ := fam (iw p (v a)) (-(p (v a).1 * iw p (v a))) (-(p (v a).2 * iw p (v a))) fun _ => 0
noncomputable def alD (a : Nat) : Nat → ℝ :=
  fam 0 (ofRat C.eps * (p (v a).1 * iw p (v a))) (ofRat C.eps * (p (v a).2 * iw p (v a))) (gq T a)
noncomputable def alT (i a t : Nat) : ℝ := if a = i then alD T v a t else al0 p v a t + 2 * alD T v a t
noncomputable def sT (ε : ℝ) (i a : Nat) : ℝ := if a = i then ε else 1 + 2 * ε
theorem sum_alT (i a : Nat) (X : Nat → ℝ) : sumTo (T.T + 3) (fun t => alT T v i a t * X t) = if a = i then sumTo (T.T + 3) (fun t => alD T v a t * X t)
    else sumTo (T.T + 3) (fun t => al0 p v a t * X t) + 2 * sumTo (T.T + 3) (fun t => alD T v a t * X t) := by
  unfold alT; split
  · rfl
  · rw [← sumTo_mul_left, ← sumTo_add]; exact sumTo_congr fun _ _ => by grind
end

theorem acc_near {P E ε A k : ℝ} (hP : 0 < P) (hk : 0 < k) (h1 : P * E * (1 - ε) ≤ A) (h2 : A ≤ P * E * (1 + ε)) :
    A / P * k - 1 * (E * k) ≤ ε * (E * k) ∧ 1 * (E * k) - A / P * k ≤ ε * (E * k) := by
  have m : A / P * P = A := Field.div_mul_cancel (by grind)
  generalize A / P = r at *
  have a : r ≤ E * (1 + ε) := Noise.le_of_mul_le hP (by grind)
  have c : E * (1 - ε) ≤ r := Noise.le_of_mul_le hP (by grind)
  have a' := mul_le_right (Std.le_of_lt hk) a
  have c' := mul_le_right (Std.le_of_lt hk) c
  constructor <;> grind

theorem rej_near {i p1 p2 E1 E2 ε A1 A2 D1 D2 S m : ℝ} (hi : 0 < i) (hS : 0 ≤ S) (hm : m * i ≤ 1) (u1 : A1 ≤ p1 * E1 * (1 + ε)) (u2 : A2 ≤ p2 * E2 * (1 + ε))
    (l1 : p1 * E1 * (1 - ε) - A1 ≤ D1) (l2 : p2 * E2 * (1 - ε) - A2 ≤ D2) (hD : D1 + D2 ≤ m * S) :
    (1 - A1 - A2) * i - (i * 1 + -(p1 * i) * E1 + -(p2 * i) * E2 + 0) ≤ 0 * 1 + ε * (p1 * i) * E1 + ε * (p2 * i) * E2 + S ∧
    (i * 1 + -(p1 * i) * E1 + -(p2 * i) * E2 + 0) - (1 - A1 - A2) * i ≤ 0 * 1 + ε * (p1 * i) * E1 + ε * (p2 * i) * E2 + S := by
  have h0 := Std.le_of_lt hi
  have a1 := mul_le_right h0 u1
  have a2 := mul_le_right h0 u2
  have a3 := mul_le_right h0 (show p1 * E1 * (1 - ε) - A1 + (p2 * E2 * (1 - ε) - A2) ≤ m * S by grind)
  have a4 := mul_le_right hS hm
  constructor <;> grind

section
variable (h1 : R.p1.Ok R.L) (h2 : R.p2.Ok R.L) (hC : RF C) (T : R.Test C ν p A A' ok) (hv : InV v)
include h1 h2 hC hv
theorem factor (y : XR) (x : XI) {a : Nat} (ha : a < 32) :
    let f : ℝ := match b a with
      | some j => Aup R ν p (ofRat C.eps) A' a j (v a) x / wt p (v a) (some j) * R.Kb N a y (R.ctr (ν j) x)
      | none => rej A' a (v a) x / wt p (v a) none
    let g : ℝ := if (b a).isSome then 1 * R.Kb N a (sub2 R ν b y) (R.xh x) else sumTo (T.T + 3) fun t => al0 p v a t * Xb R a (BB R ν T.ex t) x
    let d : ℝ := if (b a).isSome then ofRat C.eps * R.Kb N a (sub2 R ν b y) (R.xh x)
      else sumTo (T.T + 3) fun t => alD T v a t * Xb R a (BB R ν T.ex t) x
    0 ≤ f ∧ f - g ≤ d ∧ g - f ≤ d := by
  obtain ⟨i1, i2, i3, _, _, i6⟩ := iw_facts hC T (hv a ha)
  obtain ⟨_, r1, r2, r3⟩ := T.range a (v a) x
  cases hb : b a with
  | some j =>
    have pj : 0 < p (sd j (v a)) := by cases j; exact i1; exact i2
    have kp : 0 < R.Kb N a y (R.ctr (ν j) x) := mul_pos' (Part.Kb_pos h1 _ _ _ _) (Part.Kb_pos h2 _ _ _ _)
    have s := plus_spec (p (sd j (v a)) * exp (R.tht (ν j) a x) * (1 - ofRat C.eps) - A' a j (v a) x)
    have u := T.up a j (v a) x ha (hv a ha)
    have a0 : 0 ≤ A' a j (v a) x := by cases j; exact r1; exact r2
    have pe := mul_nonneg' (Std.le_of_lt (mul_pos' pj (exp_pos (R.tht (ν j) a x)))) hC.eps.1
    simp only [Option.isSome_some, if_true]
    rw [tilt h1 h2 hb, show wt p (v a) (some j) = p (sd j (v a)) from rfl]
    refine ⟨mul_nonneg' ?_ (Std.le_of_lt kp), acc_near pj kp ?_ ?_⟩
    · rw [Field.div_eq_mul_inv]
      exact mul_nonneg' (by unfold Aup; grind) (Noise.inv_nonneg' (Std.le_of_lt pj))
    · unfold Aup; grind
    · unfold Aup; grind
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    unfold al0 alD
    rw [sum_fam (X := fun u => Xb R a u x), sum_fam (X := fun u => Xb R a u x), Field.div_eq_mul_inv]
    simp only [Xb_zero, Xb_dh, Semiring.zero_mul (Xb _ _ _ _), sumTo_zero_fun]
    have e : (sumTo T.T fun t => gq T a t * Xb R a (R.bv ν (T.ex t)) x)
        = sumTo T.T fun t => T.c t * exp (((T.ex t).1 : ℝ) * R.tht (ν false) a x + ((T.ex t).2 : ℝ) * R.tht (ν true) a x) :=
      sumTo_congr fun t _ => by unfold gq; rw [← Xb_bv, Semiring.mul_assoc]
    rw [e]
    refine ⟨mul_nonneg' (by unfold rej; grind) (Std.le_of_lt i3), rej_near i3
      (sumTo_nonneg fun t _ => mul_nonneg' (T.c_nonneg t) (Std.le_of_lt (exp_pos _))) i6
      (T.up a false (v a) x ha (hv a ha)) (T.up a true (v a) x ha (hv a ha)) (plus_spec _).2.1 (plus_spec _).2.1 (T.low a (v a) x ha (hv a ha))⟩

theorem tele (b : Pat) (y : XR) :
    ab (Lup R N ν p (ofRat C.eps) A' v b y - LH R N b (fun _ => 1) (T.T + 3) (al0 p v) (BB R ν T.ex) (sub2 R ν b y))
      ≤ sumTo 32 fun i => LH R N b (sT (ofRat C.eps) i) (T.T + 3) (alT T v i) (BB R ν T.ex) (sub2 R ν b y) := by
  have M := mean_Ex R
  unfold Lup Lw LH
  rw [← M.sub, ← M.sumTo]
  refine Std.le_trans ((Pos.of_mean M).ab_le _) (M.mono _ _ (fun x => ?_))
  rw [Semiring.one_mul]
  refine Std.le_trans (prod_tele 32 _ _ _ (fun a ha => (factor (N := N) (b := b) h1 h2 hC T hv y x ha).1)
    (fun a ha => (factor (N := N) (b := b) h1 h2 hC T hv y x ha).2)) ?_
  apply sumTo_le; intro i _
  apply Std.le_of_eq
  apply prodTo_congr; intro a _
  rw [sum_alT]; unfold sT
  split <;> split <;> grind
end
end Lighter.As
