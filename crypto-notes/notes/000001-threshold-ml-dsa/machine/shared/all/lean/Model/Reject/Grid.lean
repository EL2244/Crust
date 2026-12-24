import Model.Reject.Grid3
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

namespace GridAux

theorem tele (K : Nat) (F : Int → ℝ) : symSum K (fun a => F (a + 1) - F a) = F ((K : Int) + 1) - F (-(K : Int)) := by
  have key : ∀ m : Nat, sumTo m (fun i => F ((i : Int) - K + 1) - F ((i : Int) - K)) = F ((m : Int) - K) - F (-(K : Int)) := by
    intro m
    induction m with
    | zero => rw [sumTo_zero, show ((0 : Nat) : Int) - (K : Int) = -(K : Int) by omega]; grind
    | succ m ih => rw [sumTo_succ, ih, show ((m + 1 : Nat) : Int) - (K : Int) = (m : Int) - K + 1 by omega]; grind
  have := key (2 * K + 1)
  rw [show ((2 * K + 1 : Nat) : Int) - (K : Int) = (K : Int) + 1 by omega] at this
  exact this

theorem sym_ab (K : Nat) (f : Int → ℝ) : ab (symSum K f) ≤ symSum K (fun a => ab (f a)) := ab_sumTo _ _

noncomputable def mom (v c : ℝ) (d : Nat) : ℝ :=
  2 ^ d * (exp ((d : ℝ) * c + (d : ℝ) * (d : ℝ) * v / 2) + exp (-(d : ℝ) * c + -(d : ℝ) * -(d : ℝ) * v / 2))
theorem mom_nonneg (v c : ℝ) (d : Nat) : 0 ≤ mom v c d :=
  mul_nonneg' (pow_nonneg' (by grind) d) (by
    have := exp_pos ((d : ℝ) * c + (d : ℝ) * (d : ℝ) * v / 2)
    have := exp_pos (-(d : ℝ) * c + -(d : ℝ) * -(d : ℝ) * v / 2); grind)

theorem point_le {v : ℝ} (hv : 0 < v) (c y : ℝ) (d : Nat) : rho v (y - c) * env y ^ d ≤ mom v c d := by
  have a := mul_le_left (rho_nonneg v (y - c)) (env_pow_le y d)
  have t1 := tilt hv c (d : ℝ) y
  have t2 := tilt hv c (-(d : ℝ)) y
  have r1 := mul_le_left (Std.le_of_lt (exp_pos ((d : ℝ) * c + (d : ℝ) * (d : ℝ) * v / 2))) (rho_le_one hv (y - (c + (d : ℝ) * v)))
  have r2 := mul_le_left (Std.le_of_lt (exp_pos (-(d : ℝ) * c + -(d : ℝ) * -(d : ℝ) * v / 2)))
    (rho_le_one hv (y - (c + -(d : ℝ) * v)))
  rw [← t1] at r1
  rw [← t2] at r2
  have s := mul_le_left (pow_nonneg' (a := 2) (by grind) d) (show rho v (y - c) * exp ((d : ℝ) * y) + rho v (y - c) * exp (-(d : ℝ) * y)
    ≤ exp ((d : ℝ) * c + (d : ℝ) * (d : ℝ) * v / 2) + exp (-(d : ℝ) * c + -(d : ℝ) * -(d : ℝ) * v / 2) by grind)
  unfold mom
  refine Std.le_trans a (Std.le_trans (Std.le_of_eq ?_) s)
  grind

theorem sum_env_le {v h : ℝ} (hv : 0 < v) (hh : 0 < h) (h1 : h ≤ 1) (c : ℝ) (d K : Nat) :
    h * symSum K (fun a => rho v (h * (a : ℝ) - c) * env (h * (a : ℝ)) ^ d) ≤ mom v c d * (G v + 4) := by
  have t : (0 : ℝ) ≤ 2 ^ d := pow_nonneg' (by grind) d
  have a : symSum K (fun a => rho v (h * (a : ℝ) - c) * env (h * (a : ℝ)) ^ d) ≤ symSum K (fun a => 2 ^ d *
      (rho v (h * (a : ℝ) - c) * exp ((d : ℝ) * (h * (a : ℝ))) + rho v (h * (a : ℝ) - c) * exp (-(d : ℝ) * (h * (a : ℝ))))) :=
    sym_le (fun a _ => by
      have := mul_le_left (rho_nonneg v (h * (a : ℝ) - c)) (env_pow_le (h * (a : ℝ)) d)
      grind)
  rw [sym_mul, sym_add] at a
  have b := mul_le_left (Std.le_of_lt hh) a
  have s1 := mul_le_left t (sum_exp_le hv hh c (d : ℝ) K)
  have s2 := mul_le_left t (sum_exp_le hv hh c (-(d : ℝ)) K)
  have m := mul_le_left (mom_nonneg v c d) (show G v + 4 * h ≤ G v + 4 by grind)
  unfold mom at m ⊢
  generalize exp ((d : ℝ) * c + _) = x1 at *
  generalize exp (-(d : ℝ) * c + _) = x2 at *
  grind

theorem edge_le {f f' : ℝ → ℝ} (hf : Tay f f') {v : ℝ} (hv : 0 < v) (c : ℝ) :
    ∃ B : ℝ, ∀ y R, 0 ≤ R → R ≤ ab y → ab (rho v (y - c) * f y) * R ≤ B := by
  obtain ⟨C, d, c0, hf⟩ := hf
  refine ⟨C * mom v c (d + 1), fun y R r0 hR => ?_⟩
  have w0 := rho_nonneg v (y - c)
  have a := ab_mul_le (x := rho v (y - c)) (a := rho v (y - c)) (by rw [ab_of_nonneg w0]; exact Std.le_refl _)
    (hf y 0 (Std.le_refl _) (by grind)).1
  have b := Noise.mul_le_mul4 (ab_nonneg _) a r0 (Std.le_trans hR (env_ge y).2)
  have p := mul_le_left c0 (point_le hv c y (d + 1))
  rw [Semiring.pow_succ] at p
  refine Std.le_trans b (Std.le_trans (Std.le_of_eq ?_) p)
  grind

theorem small_of_mul {x R B ε : ℝ} (hR : 0 < R) (h1 : x * R ≤ B) (h2 : B ≤ ε * R) : x ≤ ε :=
  Noise.le_of_mul_le hR (by grind)

theorem S_add (g : GSeq) (v c : ℝ) (f f' : ℝ → ℝ) (N : Nat) :
    g.S v c (fun y => f y + f' y) N = g.S v c f N + g.S v c f' N := by
  unfold GSeq.S
  rw [sym_congr (f := fun a => rho v (g.h N * (a : ℝ) - c) * (f (g.h N * (a : ℝ)) + f' (g.h N * (a : ℝ))))
    (g := fun a => rho v (g.h N * (a : ℝ) - c) * f (g.h N * (a : ℝ)) + rho v (g.h N * (a : ℝ) - c) * f' (g.h N * (a : ℝ)))
    (fun _ _ => by grind), sym_add, Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  grind
theorem S_mul (g : GSeq) (v c t : ℝ) (f : ℝ → ℝ) (N : Nat) : g.S v c (fun y => t * f y) N = t * g.S v c f N := by
  unfold GSeq.S
  rw [sym_congr (f := fun a => rho v (g.h N * (a : ℝ) - c) * (t * f (g.h N * (a : ℝ))))
    (g := fun a => t * (rho v (g.h N * (a : ℝ) - c) * f (g.h N * (a : ℝ)))) (fun _ _ => by grind), sym_mul,
    Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  grind

end GridAux
open GridAux

variable (g : GSeq)

theorem GSeq.S_add (v c : ℝ) (f f' : ℝ → ℝ) (N : Nat) :
    g.S v c (fun y => f y + f' y) N = g.S v c f N + g.S v c f' N := GridAux.S_add g v c f f' N
theorem GSeq.S_mul (v c t : ℝ) (f : ℝ → ℝ) (N : Nat) : g.S v c (fun y => t * f y) N = t * g.S v c f N :=
  GridAux.S_mul g v c t f N

theorem GSeq.stein {f f' : ℝ → ℝ} (hf : PD f f') {v : ℝ} (hv : 0 < v) (c : ℝ) :
    IsLim (g.S v c (fun y => (y - c) * f y - v * f' y)) 0 := by
  have T := tay_of_pd hf
  obtain ⟨C, d, c0, st⟩ := step T hv c
  obtain ⟨B, ed⟩ := edge_le T hv c
  have main : IsLim (fun N => g.h N * symSum (g.K N) (fun a => rho v (g.h N * (a : ℝ) - c)
      * ((g.h N * (a : ℝ) - c) * f (g.h N * (a : ℝ)) - v * f' (g.h N * (a : ℝ))))) 0 := by
    apply lim_of_ev; intro ε hε
    have Q0 : 0 ≤ C * (mom v c d * (G v + 4)) :=
      mul_nonneg' c0 (mul_nonneg' (mom_nonneg v c d) (by have := G_pos hv; grind))
    have Q1 : 0 < C * (mom v c d * (G v + 4)) + 1 := by grind
    refine ((((g.fine 1 (by grind)).and (g.fine v hv)).and
      (g.fine _ (div_pos' (show 0 < ε / 2 by grind) Q1))).and (ev_decay g (v * B) (ε := ε / 4) (by grind))).mono
      (fun N hN => ?_)
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, r0, r1⟩ := hN
    have hh := g.pos N
    generalize g.h N = h at *
    generalize g.K N = K at *
    have tl := tele K (fun a => rho v (h * (a : ℝ) - c) * f (h * (a : ℝ)))
    have s1 := Std.le_trans (sym_ab K _) (sym_le (K := K) (fun a _ => st (h * (a : ℝ)) h hh h1 h2))
    rw [sym_add, sym_mul, sym_mul, sym_mul, sym_mul,
      sym_congr (f := fun a => rho v (h * (a : ℝ) + h - c) * f (h * (a : ℝ) + h) - rho v (h * (a : ℝ) - c) * f (h * (a : ℝ)))
        (g := fun a => rho v (h * ((a + 1 : Int) : ℝ) - c) * f (h * ((a + 1 : Int) : ℝ)) - rho v (h * (a : ℝ) - c) * f (h * (a : ℝ)))
        (fun a _ => by
          rw [show h * ((a + 1 : Int) : ℝ) = h * (a : ℝ) + h by rw [Ring.intCast_add, Ring.intCast_one]; grind]), tl] at s1
    have s2 := mul_le_left (mul_nonneg' (Std.le_of_lt hh) c0) (sum_env_le hv hh h1 c d K)
    have s3 : h * (C * (mom v c d * (G v + 4))) ≤ ε / 2 := by
      have a := mul_le_right (Std.le_of_lt Q1) h3
      rw [Field.div_mul_cancel (by grind)] at a
      grind
    have k0 := Noise.cast_nonneg (K := ℝ) K
    have e1 := ed (h * (((K : Int) + 1 : Int) : ℝ)) (h * (K : ℝ)) (by grind) (by
      have := (le_ab (h * (((K : Int) + 1 : Int) : ℝ))).1
      rw [Ring.intCast_add, Ring.intCast_one, Ring.intCast_natCast] at this ⊢
      grind)
    have e2 := ed (h * ((-(K : Int) : Int) : ℝ)) (h * (K : ℝ)) (by grind) (by
      have := (le_ab (h * ((-(K : Int) : Int) : ℝ))).2
      rw [Ring.intCast_neg, Ring.intCast_natCast] at this ⊢
      grind)
    have f1 := small_of_mul (x := v * ab (rho v (h * (((K : Int) + 1 : Int) : ℝ) - c) * f (h * (((K : Int) + 1 : Int) : ℝ))))
      r0 (by have := mul_le_left (Std.le_of_lt hv) e1; grind) r1
    have f2 := small_of_mul (x := v * ab (rho v (h * ((-(K : Int) : Int) : ℝ) - c) * f (h * ((-(K : Int) : Int) : ℝ))))
      r0 (by have := mul_le_left (Std.le_of_lt hv) e2; grind) r1
    have l1 := le_ab (rho v (h * (((K : Int) + 1 : Int) : ℝ) - c) * f (h * (((K : Int) + 1 : Int) : ℝ)))
    have l2 := le_ab (rho v (h * ((-(K : Int) : Int) : ℝ) - c) * f (h * ((-(K : Int) : Int) : ℝ)))
    have m1 := mul_le_left (Std.le_of_lt hv) l1.1
    have m2 := mul_le_left (Std.le_of_lt hv) l1.2
    have m3 := mul_le_left (Std.le_of_lt hv) l2.1
    have m4 := mul_le_left (Std.le_of_lt hv) l2.2
    have l3 := le_ab (h * symSum K (fun a => rho v (h * (a : ℝ) - c) * ((h * (a : ℝ) - c) * f (h * (a : ℝ)) - v * f' (h * (a : ℝ))))
      + v * (rho v (h * (((K : Int) + 1 : Int) : ℝ) - c) * f (h * (((K : Int) + 1 : Int) : ℝ))
        - rho v (h * ((-(K : Int) : Int) : ℝ) - c) * f (h * ((-(K : Int) : Int) : ℝ))))
    have u1 := Std.le_trans l3.1 s1
    have u2 := Std.le_trans l3.2 s1
    clear l1 l2 l3 s1 e1 e2 tl st ed
    generalize ab (rho v (h * (((K : Int) + 1 : Int) : ℝ) - c) * _) = a1 at *
    generalize ab (rho v (h * ((-(K : Int) : Int) : ℝ) - c) * _) = a2 at *
    generalize rho v (h * (((K : Int) + 1 : Int) : ℝ) - c) * _ = b1 at *
    generalize rho v (h * ((-(K : Int) : Int) : ℝ) - c) * _ = b2 at *
    generalize symSum K (fun a => rho v (h * (a : ℝ) - c) * env (h * (a : ℝ)) ^ d) = sE at *
    generalize symSum K _ = sG at *
    generalize mom v c d * (G v + 4) = Q at *
    constructor <;> grind
  have a := lim_div main (G v)
  rw [show (0 : ℝ) / G v = 0 by rw [Field.div_eq_mul_inv, Semiring.zero_mul]] at a
  exact a

theorem GSeq.lim_He {v : ℝ} (hv : 0 < v) (c w : ℝ) (d : Nat) : IsLim (g.S v c (He w d)) (He (w - v) d c) := by
  have nxt : ∀ d, IsLim (g.S v c (He w d)) (He (w - v) d c) → IsLim (g.S v c (He w (d - 1))) (He (w - v) (d - 1) c) →
      IsLim (g.S v c (He w (d + 1))) (He (w - v) (d + 1) c) := fun d i1 i2 => by
    have a := IsLim.add (IsLim.add (g.stein (PD.He w d) hv c) (IsLim.smul c i1)) (IsLim.smul ((v - w) * (d : ℝ)) i2)
    rw [He_succ, show c * He (w - v) d c - (d : ℝ) * (w - v) * He (w - v) (d - 1) c
      = 0 + c * He (w - v) d c + (v - w) * (d : ℝ) * He (w - v) (d - 1) c by grind]
    refine lim_congr a (ev_of_forall (fun N => ?_))
    rw [← g.S_mul, ← g.S_mul, ← g.S_add, ← g.S_add]
    congr 1; funext y
    rw [He_succ]; grind
  have both : ∀ d, IsLim (g.S v c (He w d)) (He (w - v) d c) ∧ IsLim (g.S v c (He w (d + 1))) (He (w - v) (d + 1) c) := by
    intro d
    induction d with
    | zero => exact ⟨g.lim_mass hv c, nxt 0 (g.lim_mass hv c) (g.lim_mass hv c)⟩
    | succ d ih => exact ⟨ih.2, nxt (d + 1) ih.2 ih.1⟩
  exact (both d).1

end Rej
