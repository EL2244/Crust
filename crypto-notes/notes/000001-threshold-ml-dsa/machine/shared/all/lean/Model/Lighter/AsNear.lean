import Model.Lighter.AsNear3
/-! The densities near their ideal forms. -/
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

theorem Ga2_spec (b : Pat) (G : XR → ℝ) (y : XR) : 0 ≤ Ga2 R N b G y ∧ Ga2 R N b G y * Ga2 R N b G y = ER2 R N b (fun z => G z * G z) y :=
  sqrt_spec ((Pos.of_mean (mean_EE R N)).nonneg fun _ => sq_nn _)
theorem cs2 (b : Pat) (G Ω : XR → ℝ) (y : XR) {a : ℝ} (ha : 0 ≤ a) (h : EE R N (fun y' => Ω y' * Ω y') ≤ a * a) :
    ab (EE R N fun y' => G (mg R b y y') * Ω y') ≤ Ga2 R N b G y * a := by
  have s := Ga2_spec (R := R) (N := N) b G y
  exact (Pos.of_mean (mean_EE R N)).cs (fun y' => G (mg R b y y')) Ω s.1 ha (by rw [s.2]; exact Std.le_refl _) h
theorem split1 (b : Pat) (G Ω : XR → ℝ) (y : XR) :
    EE R N (fun y' => (G (mg R b y y') + 1) * Ω y') = EE R N (fun y' => G (mg R b y y') * Ω y') + EE R N Ω := by
  rw [← (mean_EE R N).add]; congr 1; funext y'; grind
theorem split2 (b : Pat) (G Ω : XR → ℝ) (y : XR) :
    EE R N (fun y' => G (mg R b y y') * Ω y') = EE R N (fun y' => G (mg R b y y') * (Ω y' - 1)) + ER2 R N b G y := by
  unfold ER2
  rw [← (mean_EE R N).add]; congr 1; funext y'; grind

section
variable (h1 : R.p1.Ok R.L) (h2 : R.p2.Ok R.L)
include h1 h2
theorem ev_L0 (b : Pat) : Ev fun N => ∀ y, ab (R.L0 N b y - (1 + ER2 R N b (FF R N) y)) ≤ e0 := by
  refine (hidden h1 h2 b (fun _ => 1) 1 (fun _ _ => 1) (fun _ => (fun _ => 0, fun _ => 0)) e0_facts.2.1).mono fun N hN y => ?_
  have k := hN y
  have e1 : LH R N b (fun _ => 1) 1 (fun _ _ => 1) (fun _ => (fun _ => 0, fun _ => 0)) y = R.L0 N b y := by
    unfold LH Row.L0
    congr 1; funext x
    apply prodTo_congr; intro a _
    rw [sumTo_succ, sumTo_zero, Xb_zero]
    split <;> grind
  have e2 : ∀ y', (prodTo 32 fun a => om R b (fun _ => 1) 1 (fun _ _ => 1) (fun _ => (fun _ => 0, fun _ => 0)) a y') = 1 := fun y' => by
    refine (prodTo_congr (g := fun _ => 1) fun a _ => ?_).trans (prodTo_one 32)
    unfold om
    rw [sumTo_succ, sumTo_zero, Kc_zero]
    split <;> grind
  simp only [e2, Semiring.mul_one] at k
  rw [e1, (mean_EE R N).add, (mean_EE R N).const] at k
  unfold ER2
  rw [show (1 : ℝ) + EE R N (fun y' => FF R N (mg R b y y')) = EE R N (fun y' => FF R N (mg R b y y')) + 1 by grind]
  exact k

variable (hC : RF C) (T : R.Test C ν p A A' ok) (hv : InV v) (b : Pat) {η : ℝ} (hη : 0 < η)
include hC hv hη
theorem ev_T {i : Nat} (hi : i < 32) : Ev fun N => ∀ z, LH R N b (sT (ofRat C.eps) i) (T.T + 3) (alT T v i) (BB R ν T.ex) z
    ≤ (if (b i).isSome then ofRat C.eps else ofRat C.mu0) * (1 + 2 * ofRat C.mu0) ^ 31
      + (2 * η + Ga2 R N b (FF R N) z * (ofRat C.mu1 * ofRat C.w ^ 31 + η)) := by
  obtain ⟨f1, f2⟩ := omT_facts h1 h2 hC T hv b hi
  refine (((hidden h1 h2 b (sT (ofRat C.eps) i) (T.T + 3) (alT T v i) (BB R ν T.ex) hη).and (f1 η hη)).and (f2.2.sq f2.1 hη)).mono
    fun N hN z => ?_
  have a := Std.le_trans (le_ab _).1 (hN.1.1 z)
  have c := Std.le_trans (le_ab _).1 (cs2 b (FF R N) _ z (by have := f2.1; grind) hN.2)
  have d := hN.1.2
  rw [split1] at a
  grind
theorem ev_0 : Ev fun N => ∀ z, ab (LH R N b (fun _ => 1) (T.T + 3) (al0 p v) (BB R ν T.ex) z - (1 + ER2 R N b (FF R N) z))
    ≤ 2 * η + Ga2 R N b (FF R N) z * (ofRat (C.om (cnt b)) + η) := by
  obtain ⟨f1, f2⟩ := om0_facts h1 h2 hC T hv b
  refine ((((hidden h1 h2 b (fun _ => 1) (T.T + 3) (al0 p v) (BB R ν T.ex) hη).and (lim_ev_le f1 (c := 1 + η) (by grind))).and
    (lim_ev_ge f1 (c := 1 - η) (by grind))).and (f2.2.sq f2.1 hη)).mono fun N hN z => ?_
  have a := hN.1.1.1 z
  have c := cs2 b (FF R N) _ z (by have := f2.1; grind) hN.2
  have d := hN.1.1.2
  have d' := hN.1.2
  rw [split1, split2] at a
  have a1 := Std.le_trans (le_ab _).1 a
  have a2 := Std.le_trans (le_ab _).2 a
  have c1 := Std.le_trans (le_ab _).1 c
  have c2 := Std.le_trans (le_ab _).2 c
  apply ab_le <;> grind
end

theorem ev_near (h1 : R.p1.Ok R.L) (h2 : R.p2.Ok R.L) (hC : RF C) (T : R.Test C ν p A A' ok) (hv : InV v) (b : Pat) :
    Ev fun N => NearAt R N C ν p A' v b := by
  have hη : 0 < e0 / 66 := by have := e0_facts.2.1; grind
  refine (((ev_L0 h1 h2 b).and (ev_0 h1 h2 hC T hv b hη)).and
    (ev_forall_lt 32 fun i hi => ev_T h1 h2 hC T hv b hη hi)).mono fun N hN y => ⟨?_, hN.1.1 y⟩
  have t := tele (N := N) h1 h2 hC T hv b y
  have s := sumTo_le (n := 32) fun i hi => hN.2 i hi (sub2 R ν b y)
  have z := hN.1.2 (sub2 R ν b y)
  rw [sumTo_add, sumTo_mul_right, sum_cnt, sumTo_const, Noise.cast_lit 32] at s
  have x0 := (hC.X0 (cnt b) (cnt_le b)).1
  have x1 := hC.X1.1
  have g0 := (Ga2_spec (R := R) (N := N) b (FF R N) (sub2 R ν b y)).1
  have ge := mul_nonneg' g0 (Std.le_of_lt hη)
  rw [show cntN b 32 = cnt b from rfl, ← x0] at s
  have t1 := Std.le_trans (le_ab _).1 (Std.le_trans t s)
  have t2 := Std.le_trans (le_ab _).2 (Std.le_trans t s)
  have z1 := Std.le_trans (le_ab _).1 z
  have z2 := Std.le_trans (le_ab _).2 z
  rw [x1]
  generalize ofRat C.w ^ 31 = W at *
  apply ab_le <;> grind
end Lighter.As
