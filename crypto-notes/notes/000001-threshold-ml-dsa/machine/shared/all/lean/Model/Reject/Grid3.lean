import Model.Reject.Grid2
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

inductive PD : (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | const (c : ℝ) : PD (fun _ => c) (fun _ => 0)
  | id : PD (fun y => y) (fun _ => 1)
  | add {f f' g g' : ℝ → ℝ} : PD f f' → PD g g' → PD (fun y => f y + g y) (fun y => f' y + g' y)
  | mul {f f' g g' : ℝ → ℝ} : PD f f' → PD g g' → PD (fun y => f y * g y) (fun y => f' y * g y + f y * g' y)

theorem PD.congr {f f' g g' : ℝ → ℝ} (h : PD f f') (e : ∀ y, f y = g y) (e' : ∀ y, f' y = g' y) : PD g g' := by
  rw [← funext e, ← funext e']; exact h

theorem GridAux.pd_He (v : ℝ) (d : Nat) : PD (He v d) (fun y => (d : ℝ) * He v (d - 1) y) ∧
    PD (He v (d + 1)) (fun y => ((d + 1 : Nat) : ℝ) * He v (d + 1 - 1) y) := by
  induction d with
  | zero =>
    exact ⟨(PD.const 1).congr (fun _ => rfl) (fun y => by rw [Noise.cast_zero, Semiring.zero_mul]),
      PD.id.congr (fun _ => rfl) (fun y => by rw [Nat.zero_add, Noise.cast_one, Semiring.one_mul]; rfl)⟩
  | succ d ih =>
    refine ⟨ih.2, ((PD.id.mul ih.2).add ((PD.const (-(((d : ℝ) + 1) * v))).mul ih.1)).congr (fun y => ?_) (fun y => ?_)⟩
    · show _ = y * He v (d + 1) y - ((d : ℝ) + 1) * v * He v d y
      grind
    · have e := He_succ v d y
      rw [show d + 1 + 1 - 1 = d + 1 from rfl, show d + 1 - 1 = d from rfl, Noise.cast_add (d + 1) 1, Noise.cast_add d 1,
        Noise.cast_one]
      generalize He v (d + 1) y = a at *
      generalize He v d y = b at *
      generalize He v (d - 1) y = c at *
      rw [e]; grind

theorem PD.He (v : ℝ) (d : Nat) : PD (He v d) (fun y => (d : ℝ) * He v (d - 1) y) := (GridAux.pd_He v d).1

namespace GridAux

noncomputable def env (y : ℝ) : ℝ := exp y + exp (-y)
theorem env_ge (y : ℝ) : 1 ≤ env y ∧ ab y ≤ env y := by
  have a := add_one_le_exp y
  have b := add_one_le_exp (-y)
  have c := exp_pos y
  have d := exp_pos (-y)
  unfold env
  exact ⟨by grind, ab_le (by grind) (by grind)⟩
theorem env_pow_ge (y : ℝ) (d : Nat) : 1 ≤ env y ^ d := Noise.one_le_pow' (env_ge y).1 d
theorem env_pow_le (y : ℝ) (d : Nat) : env y ^ d ≤ 2 ^ d * (exp ((d : ℝ) * y) + exp (-(d : ℝ) * y)) := by
  have key : ∀ z : ℝ, 0 ≤ z → env z ^ d ≤ 2 ^ d * exp ((d : ℝ) * z) := fun z hz => by
    have a : exp (-z) ≤ exp z := exp_le_exp (by grind)
    have b := pow_le_pow_left' (a := env z) (b := 2 * exp z) (by have := (env_ge z).1; grind) (by unfold env; grind) d
    rwa [CommSemiring.mul_pow, ← exp_nat_mul] at b
  have t : (0 : ℝ) ≤ 2 ^ d := pow_nonneg' (by grind) d
  have p1 := mul_nonneg' t (Std.le_of_lt (exp_pos ((d : ℝ) * y)))
  have p2 := mul_nonneg' t (Std.le_of_lt (exp_pos (-(d : ℝ) * y)))
  rcases Std.le_total (a := 0) (b := y) with h | h
  · have := key y h; grind
  · have k := key (-y) (by grind)
    have e : env (-y) = env y := by unfold env; rw [show - -y = y by grind]; grind
    rw [e, show (d : ℝ) * -y = -(d : ℝ) * y by grind] at k
    grind

theorem ab_mul_le {x y a b : ℝ} (hx : ab x ≤ a) (hy : ab y ≤ b) : ab (x * y) ≤ a * b := by
  rw [ab_mul]; exact Noise.mul_le_mul4 (ab_nonneg x) hx (ab_nonneg y) hy
theorem ab_add_le {x y a b : ℝ} (hx : ab x ≤ a) (hy : ab y ≤ b) : ab (x + y) ≤ a + b := by
  have := ab_add x y; grind
theorem ab_neg' (x : ℝ) : ab (-x) = ab x := by
  have a := ab_mul (-1) x
  have b : ab (-1 : ℝ) = 1 := by unfold ab; rw [if_neg (by grind)]; grind
  rw [b, show (-1 : ℝ) * x = -x by grind, Semiring.one_mul] at a
  exact a

def Tay (f f' : ℝ → ℝ) : Prop := ∃ (C : ℝ) (d : Nat), 0 ≤ C ∧ ∀ y h, 0 ≤ h → h ≤ 1 →
  ab (f y) ≤ C * env y ^ d ∧ ab (f' y) ≤ C * env y ^ d ∧ ab (f (y + h) - f y - h * f' y) ≤ h * h * (C * env y ^ d)

theorem tay_of_pd {f f' : ℝ → ℝ} (hf : PD f f') : Tay f f' := by
  induction hf with
  | const c =>
    refine ⟨ab c, 0, ab_nonneg c, fun y h h0 _ => ?_⟩
    have a := ab_nonneg c
    have b := mul_nonneg' (mul_nonneg' h0 h0) a
    rw [Semiring.pow_zero, Semiring.mul_one]
    exact ⟨Std.le_refl _, ab_le (by grind) (by grind), ab_le (by grind) (by grind)⟩
  | id =>
    refine ⟨1, 1, by grind, fun y h h0 _ => ?_⟩
    have a := env_ge y
    have b := mul_nonneg' (mul_nonneg' h0 h0) (show 0 ≤ env y by grind)
    rw [Semiring.pow_one, Semiring.one_mul]
    exact ⟨a.2, ab_le (by grind) (by grind), ab_le (by grind) (by grind)⟩
  | @add f f' g g' _ _ i1 i2 =>
    obtain ⟨C1, d1, c1, i1⟩ := i1
    obtain ⟨C2, d2, c2, i2⟩ := i2
    refine ⟨C1 + C2, d1 + d2, by grind, fun y h h0 h1 => ?_⟩
    obtain ⟨a1, a2, a3⟩ := i1 y h h0 h1
    obtain ⟨b1, b2, b3⟩ := i2 y h h0 h1
    have e1 := env_pow_ge y d1
    have e2 := env_pow_ge y d2
    have m1 := mul_le_left (mul_nonneg' c1 (show 0 ≤ env y ^ d1 by grind)) e2
    have m2 := mul_le_left (mul_nonneg' c2 (show 0 ≤ env y ^ d2 by grind)) e1
    have m : C1 * env y ^ d1 + C2 * env y ^ d2 ≤ (C1 + C2) * env y ^ (d1 + d2) := by
      rw [Semiring.pow_add]; grind
    have m3 := mul_le_left (mul_nonneg' h0 h0) m
    have s3 := ab_add_le a3 b3
    rw [show f (y + h) - f y - h * f' y + (g (y + h) - g y - h * g' y)
      = f (y + h) + g (y + h) - (f y + g y) - h * (f' y + g' y) by grind] at s3
    exact ⟨Std.le_trans (ab_add_le a1 b1) m, Std.le_trans (ab_add_le a2 b2) m, Std.le_trans s3 (by grind)⟩
  | @mul f f' g g' _ _ i1 i2 =>
    obtain ⟨C1, d1, c1, i1⟩ := i1
    obtain ⟨C2, d2, c2, i2⟩ := i2
    refine ⟨6 * (C1 * C2), d1 + d2, mul_nonneg' (by grind) (mul_nonneg' c1 c2), fun y h h0 h1 => ?_⟩
    obtain ⟨a1, a2, a3⟩ := i1 y h h0 h1
    obtain ⟨b1, b2, b3⟩ := i2 y h h0 h1
    rw [Semiring.pow_add, show 6 * (C1 * C2) * (env y ^ d1 * env y ^ d2) = 6 * ((C1 * env y ^ d1) * (C2 * env y ^ d2)) by grind]
    have A0 : 0 ≤ C1 * env y ^ d1 := Std.le_trans (ab_nonneg _) a1
    have B0 : 0 ≤ C2 * env y ^ d2 := Std.le_trans (ab_nonneg _) b1
    generalize C1 * env y ^ d1 = A at *
    generalize C2 * env y ^ d2 = B at *
    have AB := mul_nonneg' A0 B0
    have hh : ab h ≤ h := by rw [ab_of_nonneg h0]; exact Std.le_refl _
    have hA := mul_le_right A0 h1
    have hB := mul_le_right B0 h1
    have h2 : h * h ≤ 1 := by have := mul_le_left h0 h1; grind
    have hB2 := mul_le_right B0 h2
    have u1 : ab (f y + h * f' y) ≤ 2 * A := Std.le_trans (ab_add_le a1 (ab_mul_le hh a2)) (by grind)
    have u2 : ab (g y + h * g' y + (g (y + h) - g y - h * g' y)) ≤ 3 * B :=
      Std.le_trans (ab_add_le (ab_add_le b1 (ab_mul_le hh b2)) b3) (by grind)
    have t := ab_add_le (ab_add_le (ab_mul_le (ab_mul_le hh hh) (ab_mul_le a2 b2)) (ab_mul_le a3 u2)) (ab_mul_le b3 u1)
    rw [show h * h * (f' y * g' y) + (f (y + h) - f y - h * f' y) * (g y + h * g' y + (g (y + h) - g y - h * g' y))
        + (g (y + h) - g y - h * g' y) * (f y + h * f' y)
      = f (y + h) * g (y + h) - f y * g y - h * (f' y * g y + f y * g' y) by grind] at t
    have p1 := ab_mul_le a1 b1
    have p2 := ab_add_le (ab_mul_le a2 b1) (ab_mul_le a1 b2)
    exact ⟨Std.le_trans p1 (by grind), Std.le_trans p2 (by grind), Std.le_trans t (by grind)⟩

theorem exp_rem (u : ℝ) : ab (exp u - 1 - u) ≤ u * u * (1 + exp u) := by
  have a := add_one_le_exp u
  have b := mul_le_left (Std.le_of_lt (exp_pos u)) (add_one_le_exp (-u))
  rw [exp_mul_exp_neg] at b
  have p := exp_pos u
  have s := sq_nn u
  have s2 := mul_nonneg' s (Std.le_of_lt p)
  generalize exp u = e at *
  refine ab_le ?_ (by grind)
  rcases Std.le_total (a := 0) (b := u) with h | h
  · have := mul_le_left h (show e - 1 ≤ u * e by grind); grind
  · have := mul_le_left (show 0 ≤ -u by grind) (show 1 - e ≤ -u by grind); grind

theorem step {f f' : ℝ → ℝ} (hf : Tay f f') {v : ℝ} (hv : 0 < v) (c : ℝ) : ∃ (C : ℝ) (d : Nat), 0 ≤ C ∧
    ∀ y h, 0 < h → h ≤ 1 → h ≤ v →
      ab (h * (rho v (y - c) * ((y - c) * f y - v * f' y))
        + v * (rho v (y + h - c) * f (y + h) - rho v (y - c) * f y)) ≤ h * h * (C * (rho v (y - c) * env y ^ d)) := by
  obtain ⟨C, d, c0, hf⟩ := hf
  have jv := Noise.inv_pos' hv
  have mv := Field.mul_inv_cancel (a := v) (by grind)
  have ac := ab_nonneg c
  have xc := exp_pos (ab c)
  have B0 : 0 ≤ (2 + ab c) * v⁻¹ := mul_nonneg' (by grind) (by grind)
  have X0 : 0 ≤ 1 + exp (ab c) := by grind
  refine ⟨v * (C * (1 + v⁻¹ + 2 * ((2 + ab c) * v⁻¹) + 3 * ((2 + ab c) * v⁻¹ * ((2 + ab c) * v⁻¹) * (1 + exp (ab c))))),
    d + 3, mul_nonneg' (by grind) (mul_nonneg' c0 (by have := mul_nonneg' (mul_nonneg' B0 B0) X0; grind)),
    fun y h h0 h1 h2 => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hf y h (by grind) h1
  have e1 := env_ge y
  have yc : ab (y - c) ≤ env y + ab c := by
    have := ab_add_le e1.2 (show ab (-c) ≤ ab c by rw [ab_neg']; exact Std.le_refl _)
    rwa [show y + -c = y - c by grind] at this
  have w0 := rho_nonneg v (y - c)
  have hw : rho v (y + h - c) = rho v (y - c) * exp (-(h * (y - c) * v⁻¹) - h * h * v⁻¹ / 2) := by
    unfold rho; rw [← exp_add]; congr 1
    have : v ≠ 0 := by grind
    grind
  have hj : h * v⁻¹ ≤ 1 := by have := mul_le_right (Std.le_of_lt jv) h2; grind
  have hj0 : 0 ≤ h * v⁻¹ := mul_nonneg' (by grind) (by grind)
  have ub : ab (-(h * (y - c) * v⁻¹) - h * h * v⁻¹ / 2) ≤ h * ((2 + ab c) * v⁻¹ * env y) := by
    have l := le_ab (y - c)
    have k1 := mul_le_left hj0 (Std.le_trans l.1 yc)
    have k2 := mul_le_left hj0 (Std.le_trans l.2 yc)
    have k3 := mul_le_left hj0 h1
    have k4 := mul_le_left (mul_nonneg' hj0 ac) e1.1
    have k5 := mul_le_left hj0 e1.1
    have k6 := mul_nonneg' hj0 (show 0 ≤ h by grind)
    exact ab_le (by grind) (by grind)
  have eu : exp (-(h * (y - c) * v⁻¹) - h * h * v⁻¹ / 2) ≤ exp (ab c) * env y := by
    have l := le_ab (y - c)
    have k1 := mul_le_right (ab_nonneg (y - c)) hj
    have k2 := mul_le_left hj0 l.2
    have k6 := mul_nonneg' hj0 (show 0 ≤ h by grind)
    have k7 : ab (y - c) ≤ ab y + ab c := by
      have := ab_add y (-c); rwa [ab_neg', show y + -c = y - c by grind] at this
    have m : exp (-(h * (y - c) * v⁻¹) - h * h * v⁻¹ / 2) ≤ exp (ab c + ab y) := exp_le_exp (by grind)
    have n : exp (ab y) ≤ env y := by
      have := exp_pos y; have := exp_pos (-y)
      unfold ab env; split <;> grind
    rw [exp_add] at m
    exact Std.le_trans m (mul_le_left (Std.le_of_lt xc) n)
  have rem := exp_rem (-(h * (y - c) * v⁻¹) - h * h * v⁻¹ / 2)
  rw [hw, Semiring.pow_add]
  have us := ab_sq (-(h * (y - c) * v⁻¹) - h * h * v⁻¹ / 2)
  have id1 : h * ((y - c) * f y - v * f' y) + v * (exp (-(h * (y - c) * v⁻¹) - h * h * v⁻¹ / 2) * f (y + h) - f y)
      = v * ((f (y + h) - f y - h * f' y) + -(h * h * v⁻¹ / 2) * f y
        + (h * f' y + (f (y + h) - f y - h * f' y)) * (-(h * (y - c) * v⁻¹) - h * h * v⁻¹ / 2)
        + (f y + h * f' y + (f (y + h) - f y - h * f' y))
          * (exp (-(h * (y - c) * v⁻¹) - h * h * v⁻¹ / 2) - 1 - (-(h * (y - c) * v⁻¹) - h * h * v⁻¹ / 2))) := by
    generalize exp _ = e
    generalize v⁻¹ = j at *
    have : v * (h * (y - c) * j * f y) = (v * j) * (h * (y - c) * f y) := by grind
    rw [mv] at this
    grind
  generalize -(h * (y - c) * v⁻¹) - h * h * v⁻¹ / 2 = u at *
  have A0 : 0 ≤ C * env y ^ d := Std.le_trans (ab_nonneg _) a1
  have u2 : u * u ≤ h * ((2 + ab c) * v⁻¹ * env y) * (h * ((2 + ab c) * v⁻¹ * env y)) := by
    rw [← us]; exact Noise.mul_le_mul4 (ab_nonneg u) ub (ab_nonneg u) ub
  have rem2 : ab (exp u - 1 - u) ≤ h * ((2 + ab c) * v⁻¹ * env y) * (h * ((2 + ab c) * v⁻¹ * env y))
      * ((1 + exp (ab c)) * env y) :=
    Std.le_trans rem (Noise.mul_le_mul4 (sq_nn u) u2 (by have := exp_pos u; grind) (by grind))
  have hh : ab h ≤ h := by rw [ab_of_nonneg (by grind)]; exact Std.le_refl _
  have hA := mul_le_right A0 h1
  have h22 : h * h ≤ h := by have := mul_le_left (show 0 ≤ h by grind) h1; grind
  have hA2 := mul_le_right A0 h22
  have q1 : ab (-(h * h * v⁻¹ / 2)) ≤ h * h * v⁻¹ := by
    have := mul_nonneg' hj0 (show 0 ≤ h by grind)
    exact ab_le (by grind) (by grind)
  have q2 : ab (h * f' y + (f (y + h) - f y - h * f' y)) ≤ 2 * h * (C * env y ^ d) :=
    Std.le_trans (ab_add_le (ab_mul_le hh a2) a3) (by grind)
  have q3 : ab (f y + h * f' y + (f (y + h) - f y - h * f' y)) ≤ 3 * (C * env y ^ d) :=
    Std.le_trans (ab_add_le (ab_add_le a1 (ab_mul_le hh a2)) a3) (by grind)
  have t := ab_add_le (ab_add_le (ab_add_le a3 (ab_mul_le q1 a1)) (ab_mul_le q2 ub)) (ab_mul_le q3 rem2)
  have t2 := ab_mul_le (x := rho v (y - c)) (a := rho v (y - c)) (by rw [ab_of_nonneg w0]; exact Std.le_refl _)
    (ab_mul_le (x := v) (a := v) (by rw [ab_of_nonneg (by grind)]; exact Std.le_refl _) t)
  rw [← id1, show rho v (y - c) * (h * ((y - c) * f y - v * f' y) + v * (exp u * f (y + h) - f y))
    = h * (rho v (y - c) * ((y - c) * f y - v * f' y)) + v * (rho v (y - c) * exp u * f (y + h) - rho v (y - c) * f y)
    by grind] at t2
  refine Std.le_trans t2 ?_
  have E1' : env y ≤ env y ^ 3 := by
    have := Noise.pow_le_pow_exp e1.1 (show 1 ≤ 3 by omega); rwa [Semiring.pow_one] at this
  have E0 : 1 ≤ env y ^ 3 := env_pow_ge y 3
  have E3 : env y * env y * env y = env y ^ 3 := by grind
  have base : 0 ≤ rho v (y - c) * v * (h * h) * (C * env y ^ d) :=
    mul_nonneg' (mul_nonneg' (mul_nonneg' w0 (by grind)) (sq_nn h)) A0
  have z1 := mul_le_left (mul_nonneg' base (show 0 ≤ 1 + v⁻¹ by grind)) E0
  have z2 := mul_le_left (mul_nonneg' base B0) E1'
  rw [← E3] at z1 z2 ⊢
  generalize (2 + ab c) * v⁻¹ = B at *
  generalize 1 + exp (ab c) = X at *
  generalize env y ^ d = D at *
  generalize env y = E at *
  generalize rho v (y - c) = w at *
  generalize v⁻¹ = j at *
  clear t t2 q1 q2 q3 rem rem2 u2 id1 ub eu us hw a1 a2 a3
  grind

end GridAux

end Rej
