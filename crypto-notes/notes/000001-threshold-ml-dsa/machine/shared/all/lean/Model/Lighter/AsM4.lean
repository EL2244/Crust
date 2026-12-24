import Model.Lighter.AsM3
import Model.Lighter.AsCast
/-! The masses of the bound on the grid. -/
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
namespace M
theorem plus_nn (x : ℝ) : 0 ≤ plus x := by have := le_ab x; unfold plus; grind
theorem ok01 (ok : Nat → XI → Prop) (x : XI) : 0 ≤ okAll ok x ∧ 0 ≤ 1 - okAll ok x := by
  have := iv_01 (∀ a, a < 32 → ok a x); unfold okAll; constructor <;> grind
theorem ok_t {x : XI} (h : ∀ a, a < 32 → ok a x) : okAll ok x = 1 := by unfold okAll iv; exact if_pos h
theorem ok_f {x : XI} (h : ¬ ∀ a, a < 32 → ok a x) : okAll ok x = 0 := by unfold okAll iv; exact if_neg h
theorem nn_A (T : R.Test C ν p A A' ok) : NN A (rej A) := fun a u x o => by
  have := (T.range a u x).1
  rcases o with _ | _ | _ <;> simp only [pickA, rej] <;> grind
theorem nn_up (T : R.Test C ν p A A' ok) (ε : ℝ) : NN (Aup R ν p ε A') (rej A') := fun a u x o => by
  have := (T.range a u x).2
  rcases o with _ | j
  · simp only [pickA, rej]; grind
  · have q := plus_nn (p (sd j u) * exp (R.tht (ν j) a x) * (1 - ε) - A' a j u x)
    simp only [pickA, Aup]
    cases j <;> grind
theorem sum_one (A : Acc) (a : Nat) (x : XI) : avg2 (fun u => sum3 (pickA A (rej A) a u x)) ≤ 1 := by
  have e : (fun u => sum3 (pickA A (rej A) a u x)) = fun _ => 1 := by
    funext u; simp only [sum3, pickA, rej]; grind
  rw [e, avg2_const]; exact Std.le_refl _
theorem Lre_one (y : XR) : R.Lre N ν p A v b y = Lw R N ν p (fun _ => 1) A (rej A) v b y := by
  rw [Lre_eq, Lw_eq]; simp only [Semiring.one_mul]
theorem notok_le (ok : Nat → XI → Prop) (x : XI) : (1 - okAll ok x) * prodTo 32 (fun _ => (1 : ℝ)) ≤ sumTo 32 fun a => 1 - iv (ok a x) := by
  rw [prodTo_one, Semiring.mul_one]
  have h0 : ∀ j, j < 32 → (0 : ℝ) ≤ 1 - iv (ok j x) := fun j _ => by have := (iv_01 (ok j x)).2; grind
  by_cases h : ∀ a, a < 32 → ok a x
  · rw [ok_t h]; have := sumTo_nonneg h0; grind
  · rw [ok_f h]
    obtain ⟨j, hj⟩ := Classical.not_forall.1 h
    obtain ⟨hj, hn⟩ := Classical.not_imp.1 hj
    have := term_le hj h0
    rw [iv_false hn] at this
    grind
end M
open M
theorem pr_of (hC : RF C) (T : R.Test C ν p A A' ok) : PR p := fun v hv => by
  have a := T.p_range v hv
  have := hC.pmax.2.1
  exact ⟨a.1, by grind⟩
section
variable (h1 : R.p1.Ok R.L) (h2 : R.p2.Ok R.L) (hC : RF C) (T : R.Test C ν p A A' ok)
include h1 h2 hC T
theorem L0_pos (N : Nat) (b : Pat) (y : XR) : 0 < R.L0 N b y := by
  unfold Row.L0 Row.Ex
  apply Part.Ex_pos; intro x
  apply Part.Ex_pos; intro z
  apply prodTo_pos; intro a _
  split
  · exact Kb_pos2 h1 h2 _ _ _ _
  · grind
theorem Lre_split (N : Nat) (v : Vs) (b : Pat) (y : XR) : R.Lre N ν p A v b y
    = Lw R N ν p (okAll ok) A (rej A) v b y + Lw R N ν p (fun x => 1 - okAll ok x) A (rej A) v b y := by
  rw [Lre_eq, Lw_eq, Lw_eq, ← (mean_Ex R).add]; congr 1; funext x
  generalize prodTo 32 _ = w
  grind
theorem Lw_nonneg (hv : InV v) (N : Nat) (b : Pat) (y : XR) :
    0 ≤ Lw R N ν p (okAll ok) A (rej A) v b y ∧ 0 ≤ Lw R N ν p (fun x => 1 - okAll ok x) A (rej A) v b y :=
  ⟨Lw_nn h1 h2 (pr_of hC T) (fun x => (ok01 ok x).1) (nn_A T) hv y, Lw_nn h1 h2 (pr_of hC T) (fun x => (ok01 ok x).2) (nn_A T) hv y⟩
theorem Lok_le_Lup (hv : InV v) (N : Nat) (b : Pat) (y : XR) :
    Lw R N ν p (okAll ok) A (rej A) v b y ≤ Lup R N ν p (ofRat C.eps) A' v b y := by
  have hp := pr_of hC T
  unfold Lup
  rw [Lw_eq, Lw_eq]
  apply (mean_Ex R).mono; intro x
  by_cases h : ∀ a, a < 32 → ok a x
  · rw [ok_t h, Semiring.one_mul, Semiring.one_mul]
    have q : ∀ a, a < 32 → _ := fun a ha => fac_le (N := N) (ν := ν) (A' := Aup R ν p (ofRat C.eps) A') (r' := rej A') h1 h2 hp (hv a ha) y x (b a)
      (nn_A T a (v a) x (b a)) (by
        have s := fun j => T.same a j (v a) x ha (hv a ha) (h a ha)
        rcases b a with _ | j
        · simp only [pickA, rej, s]; exact Std.le_refl _
        · have q := plus_nn (p (sd j (v a)) * exp (R.tht (ν j) a x) * (1 - ofRat C.eps) - A' a j (v a) x)
          simp only [pickA, Aup, s]; grind)
    exact prodTo_le (fun a ha => (q a ha).1) (fun a ha => (q a ha).2)
  · rw [ok_f h, Semiring.zero_mul, Semiring.one_mul]
    exact prodTo_nonneg (fun a ha => (fac_le h1 h2 hp (hv a ha) y x (b a) (nn_up T _ _ _ _ _) (Std.le_refl _)).1)
theorem mass_Lup (N : Nat) : Epat p (fun v b => R.EA N fun k => Lup R N ν p (ofRat C.eps) A' v b (R.pt N k)) ≤ 1 + ofRat C.epsW := by
  have a := mass_gen (N := N) (ν := ν) h1 h2 (pr_of hC T) (w := fun _ => 1) (B := fun a x => 1 + T.W a x) (G := fun _ _ => 1) (c := 1)
    (fun _ => by grind) (nn_up T (ofRat C.eps)) (by grind) (fun a x ha => by
      have m := T.mean a x ha
      have e : (fun u => sum3 (pickA (Aup R ν p (ofRat C.eps) A') (rej A') a u x)) = fun u => 1 +
          (plus (p u.1 * exp (R.tht (ν false) a x) * (1 - ofRat C.eps) - A' a false u x)
            + plus (p u.2 * exp (R.tht (ν true) a x) * (1 - ofRat C.eps) - A' a true u x)) := by
        funext u
        simp only [sum3, pickA, rej, Aup, sd, if_true, Bool.false_eq_true, if_false]
        generalize plus _ = s; generalize plus _ = t; grind
      rw [e, lin_avg2.add (fun _ => 1), avg2_const]
      grind) (fun b _ x y _ _ => blur2 h1 h2 N b _ _)
  have m := T.mass
  simp only [Semiring.one_mul] at a
  exact Std.le_trans a m
theorem mass_notok (N : Nat) :
    Epat p (fun v b => R.EA N fun k => Lw R N ν p (fun x => 1 - okAll ok x) A (rej A) v b (R.pt N k)) ≤ 32 * ofRat C.dW := by
  have a := mass_gen (N := N) (ν := ν) h1 h2 (pr_of hC T) (w := fun x => 1 - okAll ok x) (B := fun _ _ => 1) (G := fun _ _ => 1) (c := 1)
    (fun x => (ok01 ok x).2) (nn_A T) (by grind) (fun a x _ => sum_one A a x) (fun b _ x y _ _ => blur2 h1 h2 N b _ _)
  have c := (mean_Ex R).mono _ _ (notok_le ok)
  rw [lin_sumTo (mean_Ex R).toLinExp] at c
  have d := sumTo_le (n := 32) (g := fun _ => ofRat C.dW) T.okmass
  rw [sumTo_const, Noise.cast_lit] at d
  simp only [Semiring.one_mul] at a
  exact Std.le_trans a (Std.le_trans c d)
theorem mass_out : Ev fun N => Epat p (fun v b => R.EA N fun k => (1 - in2 R N ν b k) * R.Lre N ν p A v b (R.pt N k)) ≤ e0 := by
  have ε0 := hC.e1.2.1
  refine (ev_pat (fun b _ => ev_box (R := R) (fun x => ev_in2 h1 h2 ν b (R.ctr (sel2 R ν b) x) ε0))).mono (fun N hN => ?_)
  have M := mean_EA2 R N
  have a := mass_gen (N := N) (ν := ν) h1 h2 (pr_of hC T) (w := fun _ => 1) (B := fun _ _ => 1) (G := fun b k => 1 - in2 R N ν b k) (c := e0)
    (fun _ => by grind) (nn_A T) (Std.le_of_lt ε0) (fun a x _ => sum_one A a x) (fun b hb x y hx hy => by
      have u := blur2 h1 h2 N b (sel2 R ν b) (x, y)
      have l := hN b hb x y hx hy
      have e := lin_sub M.toLinExp (fun k => 1 * KK R N b (R.pt N k) (R.ctr (sel2 R ν b) (x, y)))
        (fun k => in2 R N ν b k * KK R N b (R.pt N k) (R.ctr (sel2 R ν b) (x, y)))
      have e' : (fun k => (1 - in2 R N ν b k) * KK R N b (R.pt N k) (R.ctr (sel2 R ν b) (x, y)))
          = fun k => 1 * KK R N b (R.pt N k) (R.ctr (sel2 R ν b) (x, y)) - in2 R N ν b k * KK R N b (R.pt N k) (R.ctr (sel2 R ν b) (x, y)) := by
        funext k; grind
      rw [e', e]; grind)
  simp only [prodTo_one, Semiring.one_mul] at a
  rw [(mean_Ex R).const, Semiring.mul_one] at a
  simp only [Lre_one]
  exact a
theorem mass_in (b : Pat) : Ev fun N => 1 - e0 ≤ R.EA N fun k => in2 R N ν b k * R.L0 N b (R.pt N k) := by
  refine (ev_box (R := R) (fun x => ev_in2 h1 h2 ν b (R.xh x) hC.e1.2.1)).mono (fun N hN => ?_)
  have e : (fun k => in2 R N ν b k * R.L0 N b (R.pt N k)) = fun k => R.Ex fun x => in2 R N ν b k * KK R N b (R.pt N k) (R.xh x) := by
    funext k; rw [(mean_Ex R).smul]; rfl
  rw [e, ← comm_Ex R _ _ (mean_EA2 R N).toLinExp, ← (mean_Ex R).const (1 - e0)]
  exact Ex_monoB h1 h2 (fun x y hx hy => hN x y hx hy)
end
end Lighter.As
