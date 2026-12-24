import Model.Reject.Grid1
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

namespace GridAux
variable {v h : ℝ}

theorem th_near (hv : 0 < v) (hh : 0 < h) (c : ℝ) :
    h * th (v / (h * h)) c ≤ G v + 4 * h ∧ G v ≤ h * th (v / (h * h)) c + 4 * h := by
  have h2 : 0 < h * h := mul_pos' hh hh
  have T : 0 < v / (h * h) := div_pos' hv h2
  have a := G_near T (N := 1) (by omega) c
  have e : h * h * (v / (h * h)) = v := by
    have m := Field.mul_inv_cancel (a := h * h) (by grind)
    rw [Field.div_eq_mul_inv]
    generalize (h * h)⁻¹ = j at *
    generalize h * h = w at *
    have : w * (v * j) = (w * j) * v := by grind
    rw [this, m, Semiring.one_mul]
  have b := G_scale hh T
  rw [e] at b
  rw [Noise.cast_one, Semiring.one_mul, Semiring.one_mul, Semiring.one_mul] at a
  have a1 := mul_le_left (Std.le_of_lt hh) a.1
  have a2 := mul_le_left (Std.le_of_lt hh) a.2
  generalize th (v / (h * h)) c = t at *
  generalize G (v / (h * h)) = g at *
  constructor <;> grind

theorem tilt (hv : 0 < v) (c μ y : ℝ) :
    rho v (y - c) * exp (μ * y) = exp (μ * c + μ * μ * v / 2) * rho v (y - (c + μ * v)) := by
  have a := rho_tilt hv μ (y - c)
  have e1 : exp (μ * y) = exp (μ * (y - c)) * exp (μ * c) := by rw [← exp_add]; congr 1; grind
  rw [e1, exp_add, ← Semiring.mul_assoc, a, show y - c - μ * v = y - (c + μ * v) by grind]
  grind

theorem tilt_hasSum (hv : 0 < v) (hh : 0 < h) (c μ : ℝ) :
    HasSum All (fun a : Int => rho v (h * (a : ℝ) - c) * exp (μ * (h * (a : ℝ))))
      (exp (μ * c + μ * μ * v / 2) * th (v / (h * h)) ((c + μ * v) / h)) :=
  ((grid_hasSum hv (h := h) (by grind) (c + μ * v)).mul_left (Std.le_of_lt (exp_pos _))).congr
    (fun _ => Iff.rfl) (fun _ _ => (tilt hv c μ _).symm)

theorem sum_exp_le (hv : 0 < v) (hh : 0 < h) (c μ : ℝ) (K : Nat) :
    h * symSum K (fun a => rho v (h * (a : ℝ) - c) * exp (μ * (h * (a : ℝ))))
      ≤ exp (μ * c + μ * μ * v / 2) * (G v + 4 * h) := by
  have a := mul_le_left (Std.le_of_lt hh) ((tilt_hasSum hv hh c μ).ub.symSum_le K)
  have b := mul_le_left (Std.le_of_lt (exp_pos (μ * c + μ * μ * v / 2))) (th_near hv hh ((c + μ * v) / h)).1
  generalize symSum K _ = s at *
  generalize th _ _ = t at *
  generalize exp _ = x at *
  grind

theorem one_le_exp {x : ℝ} (hx : 0 ≤ x) : 1 ≤ exp x := by have := add_one_le_exp x; grind

theorem cast_natAbs (a : Int) : ((a.natAbs : Nat) : ℝ) = (a : ℝ) ∨ ((a.natAbs : Nat) : ℝ) = -(a : ℝ) := by
  rcases Int.natAbs_eq a with e | e
  · left; rw [e, Int.natAbs_natCast, Ring.intCast_natCast]
  · right; rw [e, Int.natAbs_neg, Int.natAbs_natCast, Ring.intCast_neg, Ring.intCast_natCast]; grind

theorem tail_le (hv : 0 < v) (hh : 0 < h) (c : ℝ) (K : Nat) :
    h * th (v / (h * h)) (c / h) ≤ h * symSum K (fun a => rho v (h * (a : ℝ) - c))
      + exp (-(h * (K : ℝ))) * ((exp (c + v / 2) + exp (-c + v / 2)) * (G v + 4 * h)) := by
  classical
  have x0 := Std.le_of_lt (exp_pos (-(h * (K : ℝ))))
  have s0 : SumLe All (fun a : Int => if a.natAbs ≤ K then rho v (h * (a : ℝ) - c) else 0)
      (symSum K (fun a => rho v (h * (a : ℝ) - c))) :=
    SumLe.of_supp (S' := fun a : Int => a.natAbs ≤ K)
      ((sym_hasSum K (fun a _ => rho_nonneg v (h * (a : ℝ) - c))).ub.mono (fun _ ha => ha)
        (fun a ha => by rw [if_pos ha]; exact Std.le_refl _))
      (fun a _ => by
        by_cases e : a.natAbs ≤ K
        · exact Or.inl e
        · right; rw [if_neg e]; exact Std.le_refl _)
  have s1 := ((tilt_hasSum hv hh c 1).ub.add (tilt_hasSum hv hh c (-1)).ub).mul_left x0
  have tot := (grid_hasSum hv (h := h) (by grind) c).le (s0.add s1) (fun _ ha => ha) (fun a _ => by
    have r := rho_nonneg v (h * (a : ℝ) - c)
    have p1 := Std.le_of_lt (exp_pos (1 * (h * (a : ℝ))))
    have p2 := Std.le_of_lt (exp_pos (-1 * (h * (a : ℝ))))
    have q1 := mul_nonneg' x0 (mul_nonneg' r p1)
    have q2 := mul_nonneg' x0 (mul_nonneg' r p2)
    show _ ≤ (if a.natAbs ≤ K then _ else 0) + _ * (_ + _)
    split
    · grind
    · rename_i e
      have k : (K : ℝ) ≤ ((a.natAbs : Nat) : ℝ) := Noise.cast_le (by omega)
      have k2 := mul_le_left (Std.le_of_lt hh) k
      rcases cast_natAbs a with z | z
      · have u : 1 ≤ exp (-(h * (K : ℝ))) * exp (1 * (h * (a : ℝ))) := by
          rw [← exp_add]; exact one_le_exp (by rw [z] at k2; grind)
        have := mul_le_left r u
        grind
      · have u : 1 ≤ exp (-(h * (K : ℝ))) * exp (-1 * (h * (a : ℝ))) := by
          rw [← exp_add]; exact one_le_exp (by rw [z] at k2; grind)
        have := mul_le_left r u
        grind)
  have t1 := mul_le_left (mul_nonneg' x0 (Std.le_of_lt (exp_pos (1 * c + 1 * 1 * v / 2)))) (th_near hv hh ((c + 1 * v) / h)).1
  have t2 := mul_le_left (mul_nonneg' x0 (Std.le_of_lt (exp_pos (-1 * c + -1 * -1 * v / 2)))) (th_near hv hh ((c + -1 * v) / h)).1
  have t3 := mul_le_left (Std.le_of_lt hh) tot
  rw [show 1 * c + 1 * 1 * v / 2 = c + v / 2 by grind] at t1 t3
  rw [show -1 * c + -1 * -1 * v / 2 = -c + v / 2 by grind] at t2 t3
  generalize th _ (c / h) = a0 at *
  generalize th _ ((c + 1 * v) / h) = a1 at *
  generalize th _ ((c + -1 * v) / h) = a2 at *
  generalize symSum K _ = s at *
  generalize exp (-(h * (K : ℝ))) = x at *
  generalize exp (c + v / 2) = y1 at *
  generalize exp (-c + v / 2) = y2 at *
  grind

theorem ev_decay (g : GSeq) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Ev (fun N => 0 < g.h N * (g.K N : ℝ) ∧ C ≤ ε * (g.h N * (g.K N : ℝ))) := by
  refine ((g.wide 1).and (g.wide (C * ε⁻¹))).mono (fun N hN => ⟨by grind, ?_⟩)
  have a := mul_le_left (Std.le_of_lt hε) hN.2
  have m := Field.mul_inv_cancel (a := ε) (by grind)
  generalize ε⁻¹ = j at *
  have : ε * (C * j) = C * (ε * j) := by grind
  rw [this, m, Semiring.mul_one] at a
  exact a

theorem exp_neg_mul_le {R C ε : ℝ} (hε : 0 < ε) (_hR : 0 < R) (h : C ≤ ε * R) : exp (-R) * C ≤ ε := by
  have a := add_one_le_exp R
  have b := exp_mul_exp_neg R
  have p := Std.le_of_lt (exp_pos (-R))
  have c1 := mul_le_left p h
  have c2 := mul_le_left (mul_nonneg' p (Std.le_of_lt hε)) (show R ≤ exp R by grind)
  generalize exp (-R) = x at *
  generalize exp R = y at *
  have : x * ε * y = (y * x) * ε := by grind
  rw [this, b] at c2
  grind

theorem lim_sum (g : GSeq) (hv : 0 < v) (c : ℝ) :
    IsLim (fun N => g.h N * symSum (g.K N) (fun a => rho v (g.h N * (a : ℝ) - c))) (G v) := by
  apply lim_of_ev; intro ε hε
  have A0 : 0 ≤ exp (c + v / 2) + exp (-c + v / 2) := by
    have := exp_pos (c + v / 2); have := exp_pos (-c + v / 2); grind
  refine (((g.fine (ε / 8) (by grind)).and (g.fine 1 (by grind))).and
    (ev_decay g ((exp (c + v / 2) + exp (-c + v / 2)) * (G v + 4)) (ε := ε / 2) (by grind))).mono (fun N hN => ?_)
  have hh := g.pos N
  have a := mul_le_left (Std.le_of_lt hh) ((grid_hasSum hv (h := g.h N) (by grind) c).ub.symSum_le (g.K N))
  have b := th_near hv hh (c / g.h N)
  have t := tail_le hv hh c (g.K N)
  have d := exp_neg_mul_le (ε := ε / 2) (by grind) hN.2.1 hN.2.2
  have e := mul_le_left (mul_nonneg' (Std.le_of_lt (exp_pos (-(g.h N * (g.K N : ℝ))))) A0)
    (show G v + 4 * g.h N ≤ G v + 4 by have := hN.1.2; grind)
  have f := hN.1.1
  generalize th _ _ = th0 at *
  generalize symSum _ _ = s at *
  generalize exp (-(g.h N * (g.K N : ℝ))) = x at *
  generalize exp (c + v / 2) + exp (-c + v / 2) = A at *
  constructor <;> grind

theorem lim_div {x : Nat → ℝ} {y : ℝ} (hx : IsLim x y) (c : ℝ) : IsLim (fun N => x N / c) (y / c) := by
  have := IsLim.smul c⁻¹ hx
  rw [Field.div_eq_mul_inv, CommSemiring.mul_comm]
  refine lim_congr this (ev_of_forall (fun N => ?_))
  rw [Field.div_eq_mul_inv, CommSemiring.mul_comm]

theorem div_self' {a : ℝ} (ha : 0 < a) : a / a = 1 := by
  rw [Field.div_eq_mul_inv]; exact Field.mul_inv_cancel (by grind)

end GridAux
open GridAux

variable (g : GSeq)

theorem GSeq.lim_mass {v : ℝ} (hv : 0 < v) (c : ℝ) : IsLim (g.S v c (fun _ => 1)) 1 := by
  have a := lim_div (lim_sum g hv c) (G v)
  rw [div_self' (G_pos hv)] at a
  refine lim_congr a (ev_of_forall (fun N => ?_))
  unfold GSeq.S
  rw [sym_congr (f := fun a => rho v (g.h N * (a : ℝ) - c) * 1) (g := fun a => rho v (g.h N * (a : ℝ) - c))
    (fun _ _ => Semiring.mul_one _)]

theorem GSeq.lim_th {v : ℝ} (hv : 0 < v) : IsLim (fun N => g.h N * th (v / (g.h N * g.h N)) 0) (G v) := by
  apply lim_of_ev; intro ε hε
  refine (g.fine (ε / 4) (by grind)).mono (fun N hN => ?_)
  have b := th_near hv (g.pos N) 0
  generalize th _ _ = t at *
  constructor <;> grind

theorem GSeq.lim_Zg : IsLim (fun N => g.h N * Zg (g.h N) (g.K N)) (G 1) := by
  refine lim_congr (lim_sum g (v := 1) (by grind) 0) (ev_of_forall (fun N => ?_))
  unfold Zg
  rw [sym_congr (f := fun a => rho 1 (g.h N * (a : ℝ) - 0)) (g := fun a => rho 1 (g.h N * (a : ℝ)))
    (fun a _ => by rw [show g.h N * (a : ℝ) - 0 = g.h N * (a : ℝ) by grind])]

theorem GSeq.lim_E1 {f : ℝ → ℝ} {L : ℝ} (h : IsLim (g.S 1 0 f) L) :
    IsLim (fun N => E1 (g.h N) (g.K N) (fun a => f (g.h N * (a : ℝ)))) L := by
  have g1 : 0 < G 1 := G_pos (by grind)
  have a := IsLim.mul (IsLim.smul (G 1) h) (lim_inv g.lim_Zg (by grind))
  have e : G 1 * L * (G 1)⁻¹ = L := by
    have m := Field.mul_inv_cancel (a := G 1) (by grind)
    generalize (G 1)⁻¹ = j at *
    have : G 1 * L * j = L * (G 1 * j) := by grind
    rw [this, m, Semiring.mul_one]
  rw [e] at a
  refine lim_congr a (ev_of_forall (fun N => ?_))
  have hh := g.pos N
  have z := Zg_pos (g.h N) (g.K N)
  unfold GSeq.S E1
  rw [sym_congr (f := fun a => rho 1 (g.h N * (a : ℝ) - 0) * f (g.h N * (a : ℝ)))
    (g := fun a => rho 1 (g.h N * (a : ℝ)) * f (g.h N * (a : ℝ)))
    (fun a _ => by rw [show g.h N * (a : ℝ) - 0 = g.h N * (a : ℝ) by grind])]
  generalize symSum _ _ = s
  generalize Zg _ _ = Z at *
  generalize g.h N = h at *
  generalize G 1 = c at *
  have : h ≠ 0 := by grind
  have : Z ≠ 0 := by grind
  have : c ≠ 0 := by grind
  grind

theorem GSeq.lim_exp {v : ℝ} (hv : 0 < v) (c s : ℝ) :
    IsLim (g.S v c (fun y => exp (s * y))) (exp (s * c + s * s * v / 2)) := by
  have a := IsLim.smul (exp (s * c + s * s * v / 2)) (g.lim_mass hv (c + s * v))
  rw [Semiring.mul_one] at a
  refine lim_congr a (ev_of_forall (fun N => ?_))
  unfold GSeq.S
  rw [sym_congr (f := fun a => rho v (g.h N * (a : ℝ) - c) * exp (s * (g.h N * (a : ℝ))))
    (g := fun a => exp (s * c + s * s * v / 2) * (rho v (g.h N * (a : ℝ) - (c + s * v)) * 1))
    (fun a _ => by rw [tilt hv, Semiring.mul_one]), sym_mul, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  grind

end Rej
