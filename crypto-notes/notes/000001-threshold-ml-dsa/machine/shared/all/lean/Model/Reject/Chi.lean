import Model.Reject.Trunc
import Model.Reject.Chi3
import Model.Smooth.Kernel
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo exp th G eps
attribute [local irreducible] prodTo expPow vecE sumVec sumSub
namespace ChiAux

noncomputable def tq : ℝ := 15434627940 / 7700347200
theorem tq_pos : 0 < tq := by unfold tq; grind
theorem eps_tq : eps tq * 18014398509481984 ≤ 1 := by
  have := eps_le_pow (t := tq) 2 (by decide) (by rw [Noise.cast_lit]; unfold tq; grind)
  rwa [show ((2 ^ (27 * 2) : Nat) : ℝ) = 18014398509481984 from Noise.cast_lit 18014398509481984] at this

theorem sumLe_box (K : Nat) {f : Int → ℝ} (h0 : ∀ k, 0 ≤ f k) : SumLe (fun k : Int => k.natAbs ≤ K) f (symSum K f) := by
  intro l hl hS
  have a := lsum_le_of_subset (f := f) (m := box K) hl (fun k hk => mem_box (hS k hk)) (fun k _ => h0 k)
  rw [box, lsum_map, lsum_range] at a
  exact a

theorem inv_tq (x : ℝ) : x / (2 * tq) = x * (7700347200 / 30869255880) := by
  have h : (2 * tq) * (7700347200 / 30869255880) = 1 := by unfold tq; grind
  have p : 2 * tq ≠ 0 := by have := tq_pos; grind
  have m := Field.mul_inv_cancel p
  rw [Field.div_eq_mul_inv]
  generalize (2 * tq)⁻¹ = j at *
  generalize 2 * tq = a at *
  have : j = 7700347200 / 30869255880 := by
    calc j = (a * (7700347200 / 30869255880)) * j := by rw [h, Semiring.one_mul]
      _ = (a * j) * (7700347200 / 30869255880) := by grind
      _ = _ := by rw [m, Semiring.one_mul]
  rw [this]

theorem box_mass {c : ℝ} (h1 : -(1001 / 10) ≤ c) (h2 : c ≤ 1001 / 10) :
    G tq * (1 - 1 / 1099511627776) ≤ symSum 110 (fun k => rho tq ((k : ℝ) - c)) := by
  have e1 := eps_tq
  have e0 := eps_nonneg tq_pos
  have he : eps tq < 1 := by grind
  have tl := DG_tail tq_pos he c (r := 109 / 10) (by grind)
  have bx := sumLe_box 110 (f := DG tq c) (fun k => Std.le_of_lt (DG_pos tq_pos c k))
  have one := (DG_hasSum tq_pos c).least _ (SumLe.union (T := All) bx tl (fun k _ => by
    by_cases hk : k.natAbs ≤ 110
    · exact Or.inl hk
    · refine Or.inr ?_
      rcases (show (111 : Int) ≤ k ∨ k ≤ -111 by omega) with h | h
      · have := OrderedRing.nonneg_intCast_of_nonneg (R := ℝ) (k - 111) (by omega)
        rw [Ring.intCast_sub, show ((111 : Int) : ℝ) = 111 from Ring.intCast_ofNat 111] at this
        exact Or.inl (by grind)
      · have := OrderedRing.nonneg_intCast_of_nonneg (R := ℝ) (-k - 111) (by omega)
        rw [Ring.intCast_sub, Ring.intCast_neg, show ((111 : Int) : ℝ) = 111 from Ring.intCast_ofNat 111] at this
        exact Or.inr (by grind)))
  have rr : rho tq (109 / 10) * 4398046511104 ≤ 1 := by
    have := exp_neg_le_two_pow (x := (109 / 10 : ℝ) * (109 / 10) / (2 * tq)) 42 (by rw [inv_tq, Noise.cast_lit]; grind)
    rwa [show ((2 ^ 42 : Nat) : ℝ) = 4398046511104 from Noise.cast_lit 4398046511104] at this
  have r0 := rho_pos tq (109 / 10)
  have q : (1 + eps tq) / (1 - eps tq) ≤ 3 / 2 := kn_div_le (by grind) (by grind) (by grind)
  have tb := mul_le_left (show (0 : ℝ) ≤ 2 * rho tq (109 / 10) by grind) q
  have es : symSum 110 (fun k => rho tq ((k : ℝ) - c)) = symSum 110 (DG tq c) * th tq c := by
    unfold symSum; rw [← sumTo_mul_right]
    exact sumTo_congr (fun i _ => (kn_DG_mul_th tq_pos c _).symm)
  have lt := le_th tq_pos c
  have g0 := G_pos tq_pos
  have s1 : 1 - 3 / 4398046511104 ≤ symSum 110 (DG tq c) := by grind
  have s2 : G tq * (1 - 1 / 18014398509481984) ≤ th tq c :=
    Std.le_trans (mul_le_left (Std.le_of_lt g0) (by grind)) lt
  have s3 := Noise.mul_le_mul4 (show (0 : ℝ) ≤ 1 - 3 / 4398046511104 by grind) s1 (by grind) s2
  rw [es]
  refine Std.le_trans ?_ s3
  generalize G tq = g at *
  grind

theorem ck_le : ck ≤ 19163702506 / 10000000000 * G tq := by
  have a := ck_sq
  have b := G_sq tq_pos
  have g := G_one.1
  have g0 := G_pos tq_pos
  have k : (250662827 : ℝ) / 100000000 * (250662827 / 100000000) ≤ kappa :=
    Noise.mul_le_mul4 (by grind) g (by grind) g
  apply RealForm.le_of_sq_le (by grind)
  unfold r2 at a
  unfold tq at b ⊢
  generalize G (15434627940 / 7700347200) = x at *
  grind

theorem xi_mul (e e' : Int) : xi e * xi e' = (e : ℝ) * (e' : ℝ) * (91 * 4 / (92 * 167767695)) := by
  have h := xi_sq 1
  have a : ∀ z : Int, xi z = (z : ℝ) * xi 1 := fun z => by
    unfold xi; rw [Ring.intCast_one, Semiring.one_mul, Field.mul_div]
  rw [Ring.intCast_one] at h
  rw [a e, a e']
  generalize xi 1 = u at *
  grind

theorem term_eq (e e' k : Int) : ww k * (gw (340 * k - e) * gw (340 * k - e'))
    = exp (-((xi e * xi e + xi e' * xi e') / (2 * bb)) + (xi e + xi e') * (xi e + xi e') / (2 * bb * (2 - bb)))
      * rho tq ((k : ℝ) - ((e : ℝ) + (e' : ℝ)) * (92 / 62220)) := by
  have s : (xi e + xi e') * (xi e + xi e') = xi e * xi e + 2 * (xi e * xi e') + xi e' * xi e' := by grind
  rw [s, xi_mul, xi_mul, xi_mul, rho, inv_tq, ww, gw, gw, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  simp only [Ring.intCast_sub, Ring.intCast_mul, show ((340 : Int) : ℝ) = 340 from Ring.intCast_ofNat 340]
  have b1 : ∀ x : ℝ, x / (2 * bb) = x * 46 := fun x => by unfold bb; grind
  have b2 : ∀ x : ℝ, x / (2 * bb * (2 - bb)) = x * (4232 / 183) := fun x => by unfold bb; grind
  rw [b1, b2]
  grind

theorem pair_le {e e' : Int} (h : e.natAbs ≤ 33843) (h' : e'.natAbs ≤ 33843) :
    (1 - 1 / 1099511627776) * kk (xi e) (xi e')
      ≤ 19163702506 / 10000000000 * symSum 110 (fun k => ww k * (gw (340 * k - e) * gw (340 * k - e'))) := by
  have u := OrderedRing.nonneg_intCast_of_nonneg (R := ℝ) (67686 - (e + e')) (by omega)
  have l := OrderedRing.nonneg_intCast_of_nonneg (R := ℝ) (67686 + (e + e')) (by omega)
  rw [Ring.intCast_sub, Ring.intCast_add, show ((67686 : Int) : ℝ) = 67686 from Ring.intCast_ofNat 67686] at u
  rw [Ring.intCast_add, Ring.intCast_add, show ((67686 : Int) : ℝ) = 67686 from Ring.intCast_ofNat 67686] at l
  have m := box_mass (c := ((e : ℝ) + (e' : ℝ)) * (92 / 62220)) (by grind) (by grind)
  simp only [term_eq]
  unfold kk
  have p := exp_pos (-((xi e * xi e + xi e' * xi e') / (2 * bb)) + (xi e + xi e') * (xi e + xi e') / (2 * bb * (2 - bb)))
  generalize exp (-((xi e * xi e + xi e' * xi e') / (2 * bb)) + (xi e + xi e') * (xi e + xi e') / (2 * bb * (2 - bb))) = Q at *
  have es : symSum 110 (fun k => Q * rho tq ((k : ℝ) - ((e : ℝ) + (e' : ℝ)) * (92 / 62220)))
      = Q * symSum 110 (fun k => rho tq ((k : ℝ) - ((e : ℝ) + (e' : ℝ)) * (92 / 62220))) := by
    unfold symSum; rw [← sumTo_mul_left]
  rw [es]
  have a := mul_le_left (Std.le_of_lt p) m
  have b := mul_le_left (Std.le_of_lt p) ck_le
  generalize symSum 110 _ = X at *
  generalize Q * X = Y at *
  have c : Q * (G tq * (1 - 1 / 1099511627776)) = Q * G tq * (1 - 1 / 1099511627776) := by grind
  have d : Q * (19163702506 / 10000000000 * G tq) = 19163702506 / 10000000000 * (Q * G tq) := by grind
  rw [c] at a; rw [d] at b
  rw [CommSemiring.mul_comm ck Q]
  generalize Q * G tq = Z at *
  generalize Q * ck = V at *
  grind

theorem mean_sum : enR (fun e => enR (fun e' => symSum 110 (fun k => ww k * (gw (340 * k - e) * gw (340 * k - e')))))
    = symSum 110 (fun k => ww k * (pR (340 * k) * pR (340 * k))) := by
  have L := mean_en.toLinExp
  unfold symSum
  simp only [mean_en.sumTo]
  apply sumTo_congr; intro i _
  simp only [L.smul]
  congr 1
  exact lin_mul_right L _ _

end ChiAux
open ChiAux

theorem kk_mean_le : enR (fun e => enR (fun e' => kk (xi e) (xi e'))) ≤ 1 + 368 / 10 ^ 8 := by
  have L := mean_en.toLinExp
  have a := enR_mono (F := fun e => enR (fun e' => (1 - 1 / 1099511627776) * kk (xi e) (xi e')))
    (G := fun e => enR (fun e' => 19163702506 / 10000000000
      * symSum 110 (fun k => ww k * (gw (340 * k - e) * gw (340 * k - e')))))
    (fun e h => enR_mono (fun e' h' => pair_le h h'))
  simp only [L.smul] at a
  rw [mean_sum] at a
  have b := quad_bound
  generalize symSum 110 _ = X at *
  generalize enR _ = Y at *
  grind

theorem chi_le (M : Nat) : chi (ct M) M ≤ 368 / 10 ^ 8 := by
  have := bessel M; have := kk_mean_le; grind

end Rej
