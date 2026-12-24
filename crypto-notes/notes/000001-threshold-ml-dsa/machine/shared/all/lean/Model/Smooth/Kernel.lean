import Model.Smooth.Kernel1
import Model.Smooth.Pmf
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo tsum th G eps exp rho

open Skel (Dist)
open Sig.Real (ofRat)

variable {s t c : ℝ}

/-- The integers −L, …, L. -/
def box (L : Nat) : List Int := (List.range (2 * L + 1)).map fun i : Nat => (i : Int) - L
/-- 1 − x + x²/2, a rational number just above exp(−x). -/
def ratBase (x : Rat) : Rat := 1 - x + x * x / 2
def ratZ (x : Rat) (L : Nat) : Rat := Skel.lsum (box L) fun k => ratBase x ^ (k.natAbs * k.natAbs)

theorem mem_box {L : Nat} {k : Int} (hk : k.natAbs ≤ L) : k ∈ box L :=
  List.mem_map.2 ⟨(k + L).toNat, List.mem_range.2 (by omega), by omega⟩

theorem box_nodup (L : Nat) : (box L).Nodup :=
  List.pairwise_map.2 (List.pairwise_lt_range.imp (fun h => by omega))

theorem ratBase_pos (x : Rat) : 0 < ratBase x := by
  have := OrderedRing.sq_nonneg (a := 1 - x)
  unfold ratBase; grind

theorem ratZ_pos (x : Rat) (L : Nat) : 0 < ratZ x L := by
  have h := Skel.le_lsum_of_mem (u := box L) (f := fun k : Int => ratBase x ^ (k.natAbs * k.natAbs))
    (fun _ _ => Rat.pow_nonneg (Rat.le_of_lt (ratBase_pos x))) (mem_box (k := 0) (by simp))
  have e : ratBase x ^ ((0 : Int).natAbs * (0 : Int).natAbs) = 1 := Rat.pow_zero _
  unfold ratZ
  rw [e] at h
  grind

theorem ratZ_sum (x : Rat) (L : Nat) :
    Skel.lsum (box L) (fun k => ratBase x ^ (k.natAbs * k.natAbs) / ratZ x L) = 1 := by
  have p := ratZ_pos x L
  rw [Skel.lsum_congr (g := fun k : Int => ratBase x ^ (k.natAbs * k.natAbs) * (ratZ x L)⁻¹)
    (fun _ _ => Rat.div_def _ _), Skel.lsum_mul_right]
  exact Rat.mul_inv_cancel (ratZ x L) (by grind)

/-- A discrete Gaussian with rational weights r^(k²) on [−L, L], r = 1 − x + x²/2, x = 1/2t.  It is sampled by rejection
from a two-sided geometric law, with coins of bias r^n that compare a lazily drawn uniform number with an enclosure of r^n
from repeated squaring (as in Canonne, Kamath and Steinke, 2020). -/
def ratGauss (x : Rat) (L : Nat) : Dist Int where
  atoms := (box L).map fun k => (k, ratBase x ^ (k.natAbs * k.natAbs) / ratZ x L)
  nn := by
    intro p hp
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp
    exact Skel.div_nonneg' (Rat.pow_nonneg (Rat.le_of_lt (ratBase_pos x))) (Rat.le_of_lt (ratZ_pos x L))
  le1 := by rw [Skel.lsum_map]; exact Skel.le_of_eq' (ratZ_sum x L)

theorem ratGauss_mass (x : Rat) (L : Nat) : (ratGauss x L).mass = 1 := by
  unfold Dist.mass Dist.E ratGauss
  rw [Skel.lsum_map]
  exact (Skel.lsum_congr (fun _ _ => Rat.mul_one _)).trans (ratZ_sum x L)

theorem le_pm_ratGauss (x : Rat) (L : Nat) {k : Int} (hk : k.natAbs ≤ L) :
    ofRat (ratBase x) ^ (k.natAbs * k.natAbs) / ofRat (ratZ x L) ≤ pm (ratGauss x L) k := by
  rw [pm_eq, ← Real.ofRat_pow, ← Real.ofRat_div]
  apply Real.ofRat_le.2
  unfold Dist.pmf Dist.E ratGauss
  rw [Skel.lsum_map]
  have nn : ∀ j : Int, 0 ≤ ratBase x ^ (j.natAbs * j.natAbs) / ratZ x L := fun j =>
    Skel.div_nonneg' (Rat.pow_nonneg (Rat.le_of_lt (ratBase_pos x))) (Rat.le_of_lt (ratZ_pos x L))
  have h := Skel.le_lsum_of_mem (u := box L)
    (f := fun j : Int => ratBase x ^ (j.natAbs * j.natAbs) / ratZ x L * (if j = k then 1 else 0))
    (fun j _ => Rat.mul_nonneg (nn j) (by split <;> decide)) (mem_box hk)
  rw [if_pos rfl, Rat.mul_one] at h
  exact h

theorem kn_rho_eq_pow {X : ℝ} (hX : 2 * t * X = 1) (k : Int) :
    rho t ((k : ℝ) - 0) = exp (-X) ^ (k.natAbs * k.natAbs) := by
  have c : ((k.natAbs * k.natAbs : Nat) : ℝ) = (k : ℝ) * (k : ℝ) := by
    rw [← Ring.intCast_natCast, Int.natAbs_mul_self, Ring.intCast_mul]
  have i : (2 * t)⁻¹ = X := (Field.eq_inv_of_mul_eq_one (by rw [CommSemiring.mul_comm]; exact hX)).symm
  rw [← exp_nat_mul, c]
  unfold rho
  rw [Field.div_eq_mul_inv, i]; congr 1; grind

theorem kn_base_le_exp {X : ℝ} (h0 : 0 < X) (h1 : 2 * X ≤ 1) : 1 - X + X * X / 2 ≤ exp (-(X * (1 - X * X))) := by
  have s1 := Noise.mul_pos' h0 h0
  have s2 : X * X ≤ 1 / 4 := by
    have := Noise.mul_le_mul4 (Std.le_of_lt h0) (show X ≤ 1 / 2 by grind) (Std.le_of_lt h0) (show X ≤ 1 / 2 by grind)
    grind
  have y0 : 0 ≤ X * (1 - X * X) := Noise.mul_nonneg' (Std.le_of_lt h0) (by grind)
  have s3 := Noise.mul_pos' s1 h0
  have y1 : X * (1 - X * X) ≤ 1 := by grind
  refine Std.le_trans ?_ (exp_neg_bounds y0 y1).1
  have a1 := Noise.mul_nonneg' (Std.le_of_lt s1) (show 0 ≤ 1 - X * X by grind)
  have a2 := Noise.mul_pos' s3 s3
  have br : 0 ≤ 5 / 6 - X + X * X / 2 + X * X * X / 2 - X * X * (X * X) / 2 + X * X * X * (X * X * X) / 6 := by grind
  have a3 := Noise.mul_nonneg' (Std.le_of_lt s3) br
  grind

theorem kn_ofRat_base (x : Rat) : ofRat (ratBase x) = 1 - ofRat x + ofRat x * ofRat x / 2 := by
  unfold ratBase
  rw [Real.ofRat_add, Real.ofRat_sub, Real.ofRat_div, Real.ofRat_mul]; rfl

theorem ratZ_le {x : Rat} (hx0 : 0 < x) (hx1 : 2 * x ≤ 1) (ht : 2 * t * ofRat x = 1) (L : Nat) :
    0 < t ∧ ofRat (ratZ x L) ≤ (1 + ofRat x * ofRat x) * th t 0 := by
  have X0 : (0 : ℝ) < ofRat x := Real.ofRat_lt.2 hx0
  have X1 : 2 * ofRat x ≤ 1 := by
    have := Real.ofRat_le.2 hx1
    rwa [Real.ofRat_mul] at this
  have bl := kn_base_le_exp X0 X1
  have b0 : (0 : ℝ) ≤ ofRat (ratBase x) := Real.ofRat_le.2 (Rat.le_of_lt (ratBase_pos x))
  rw [← kn_ofRat_base] at bl
  have zs : ofRat (ratZ x L) = lsum (box L) (fun k => ofRat (ratBase x) ^ (k.natAbs * k.natAbs)) := by
    unfold ratZ; rw [ofRat_lsum]; exact lsum_congr (fun _ _ => Real.ofRat_pow _ _)
  rw [zs]
  generalize ofRat (ratBase x) = R at *
  generalize ofRat x = X at *
  have t0 : 0 < t := by
    apply Noise.lt_of_mul_lt (c := 2 * X) (by grind); grind
  have s1 := Noise.mul_pos' X0 X0
  have s2 : X * X ≤ 1 / 4 := by
    have := Noise.mul_le_mul4 (Std.le_of_lt X0) (show X ≤ 1 / 2 by grind) (Std.le_of_lt X0) (show X ≤ 1 / 2 by grind)
    grind
  have d0 : 0 < 1 - X * X := by grind
  have dn : 1 - X * X ≠ 0 := by grind
  have u0 := kn_div_pos t0 d0
  have hu : 2 * (t / (1 - X * X)) * (X * (1 - X * X)) = 1 := by
    have : t / (1 - X * X) * (1 - X * X) = t := Field.div_mul_cancel dn
    grind
  have tu : t ≤ t / (1 - X * X) := by
    have := kn_div_le (a := t) (b := 1) (c := t) (d := 1 - X * X) (by grind) d0
      (by have := Noise.mul_pos' t0 s1; grind)
    rwa [show t / 1 = t by grind] at this
  have uu : t / (1 - X * X) ≤ (1 + X * X) * (1 + X * X) * t := by
    have w := Noise.mul_nonneg' (Std.le_of_lt s1) (show 0 ≤ 1 - X * X - X * X * (X * X) by
      have := Noise.mul_le_mul4 (Std.le_of_lt s1) s2 (Std.le_of_lt s1) s2; grind)
    have w2 := Noise.mul_nonneg' (Std.le_of_lt t0) w
    have := kn_div_le (a := t) (b := 1 - X * X) (c := (1 + X * X) * (1 + X * X) * t) (d := 1) d0 (by grind) (by grind)
    rwa [show (1 + X * X) * (1 + X * X) * t / 1 = (1 + X * X) * (1 + X * X) * t by grind] at this
  refine ⟨t0, ?_⟩
  have a1 : lsum (box L) (fun k => R ^ (k.natAbs * k.natAbs))
      ≤ lsum (box L) (fun k : Int => rho (t / (1 - X * X)) ((k : ℝ) - 0)) :=
    lsum_le (fun k _ => by rw [kn_rho_eq_pow hu k]; exact pow_le_pow_left' b0 bl _)
  have a2 := (th_hasSum u0 0).ub (box L) (box_nodup L) (fun _ _ => trivial)
  have a3 := G_mono u0 uu
  rw [G_scale (show 0 < 1 + X * X by grind) t0] at a3
  have a4 := eps_anti t0 tu
  have a5 := Noise.mul_le_mul4 (Std.le_of_lt (G_pos u0)) a3
    (show 0 ≤ 1 + eps (t / (1 - X * X)) by have := eps_nonneg u0; grind)
    (show 1 + eps (t / (1 - X * X)) ≤ 1 + eps t by grind)
  rw [th_zero u0] at a2
  rw [th_zero t0, ← Semiring.mul_assoc]
  exact Std.le_trans a1 (Std.le_trans a2 a5)

theorem DG_le_ratGauss {x : Rat} (hx0 : 0 < x) (hx1 : 2 * x ≤ 1) (ht : 2 * t * ofRat x = 1) (L : Nat) {k : Int}
    (hk : k.natAbs ≤ L) : DG t 0 k ≤ ofRat (1 + x * x) * pm (ratGauss x L) k := by
  obtain ⟨t0, z⟩ := ratZ_le hx0 hx1 ht L
  have X0 : (0 : ℝ) < ofRat x := Real.ofRat_lt.2 hx0
  have X1 : 2 * ofRat x ≤ 1 := by
    have := Real.ofRat_le.2 hx1
    rwa [Real.ofRat_mul] at this
  have z0 : (0 : ℝ) < ofRat (ratZ x L) := Real.ofRat_lt.2 (ratZ_pos x L)
  have c0 : (0 : ℝ) ≤ 1 + ofRat x * ofRat x := by have := Noise.mul_pos' X0 X0; grind
  have ub : exp (-ofRat x) ≤ ofRat (ratBase x) := by
    have := (exp_neg_bounds (Std.le_of_lt X0) (show ofRat x ≤ 1 by grind)).2
    rw [kn_ofRat_base]; grind
  have r1 : rho t ((k : ℝ) - 0) ≤ ofRat (ratBase x) ^ (k.natAbs * k.natAbs) := by
    rw [kn_rho_eq_pow ht k]; exact pow_le_pow_left' (Std.le_of_lt (exp_pos _)) ub _
  have e : ofRat (1 + x * x) = 1 + ofRat x * ofRat x := by rw [Real.ofRat_add, Real.ofRat_mul]; rfl
  rw [e]
  refine Std.le_trans ?_ (Noise.mul_le_left c0 (le_pm_ratGauss x L hk))
  rw [Field.mul_div]
  unfold DG
  apply kn_div_le (th_pos t0 0) z0
  have := Noise.mul_le_mul4 (Std.le_of_lt (rho_pos _ _)) r1 (Std.le_of_lt z0) z
  refine Std.le_trans this (Std.le_of_eq ?_)
  grind

end Sm
