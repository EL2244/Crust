import Model.Smooth.Pmf
import Model.Smooth.Budget
import Model.Iface
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1000
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

open Skel (Dist setAt)
open Sig.Real (ofRat)

theorem hasSum_symSum (R : Nat) {f : Int → ℝ} (h0 : ∀ x, 0 ≤ f x) (hz : ∀ x : Int, R < x.natAbs → f x = 0) :
    HasSum All f (Gauss.symSum R f) := by
  have h1 := hasSum_range (2 * R + 1) (f := fun i : Nat => f ((i : Int) - R)) (fun _ _ => h0 _)
  have h2 := (hasSum_bij (S := fun x : Int => x.natAbs ≤ R) (f := f) (T := fun i : Nat => i < 2 * R + 1)
    (fun i : Nat => (i : Int) - R) (fun i hi => by show ((i : Int) - R).natAbs ≤ R; omega)
    (fun a b _ _ e => by have : (a : Int) - R = (b : Int) - R := e; omega)
    (fun x hx => ⟨(x + R).toNat, by show (x + R).toNat < 2 * R + 1; omega,
      by show (((x + R).toNat : Nat) : Int) - R = x; omega⟩)).1 h1
  refine h2.of_supp (fun _ _ => Or.inl trivial) (fun x _ => ?_)
  by_cases h : x.natAbs ≤ R
  · exact Or.inl h
  · exact Or.inr (hz x (by omega))

def wl (d : Dist Int) (w : Nat → Int) (n : Nat) : Dist Int :=
  (E2E.draws d 0 n).map (fun G => sumTo n (fun i => w i * G i))

theorem wl_congr (d : Dist Int) {w w' : Nat → Int} {n : Nat} (h : ∀ i, i < n → w i = w' i) : wl d w n = wl d w' n := by
  unfold wl; congr 1; funext G; exact sumTo_congr (fun i hi => by rw [h i hi])

theorem wl_pmf_succ (d : Dist Int) (w : Nat → Int) (n : Nat) (y : Int) :
    (wl d w (n + 1)).pmf y = d.E (fun x => (wl d w n).pmf (y - w n * x)) := by
  unfold wl Dist.pmf E2E.draws
  simp only [Dist.E_map]
  rw [prodF_range_succ, Dist.E_comm]
  refine Dist.E_congr _ (fun x => Dist.E_congr _ (fun e => ?_))
  have : sumTo (n + 1) (fun i => w i * setAt e n x i) = sumTo n (fun i => w i * e i) + w n * x := by
    rw [sumTo_succ, Skel.setAt_self]
    congr 1
    exact sumTo_congr (fun i hi => by rw [Skel.setAt_ne _ _ (by omega)])
  rw [this]
  generalize sumTo n (fun i => w i * e i) = a
  generalize w n * x = b
  by_cases h : a + b = y
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem wl_one (d : Dist Int) {w : Nat → Int} (h : w 0 = 1) (y : Int) : pm (wl d w 1) y = pm d y := by
  rw [pm_eq, pm_eq, wl_pmf_succ, h]
  refine congrArg ofRat (Dist.E_congr _ (fun x => ?_))
  unfold wl Dist.pmf E2E.draws
  rw [Dist.E_map]
  show (Dist.pure _).E _ = _
  rw [Dist.E_pure, sumTo_zero]
  by_cases e : x = y
  · rw [if_pos e, if_pos (by omega)]
  · rw [if_neg e, if_neg (by omega)]

theorem wl_succ (d : Dist Int) (w : Nat → Int) (n R : Nat) {a : Int → ℝ} {b : Int → ℝ} (ha : ∀ x, pm d x = a x)
    (hb : ∀ x, pm (wl d w n) x = b x) (hz : ∀ x : Int, R < x.natAbs → a x = 0) (y : Int) :
    pm (wl d w (n + 1)) y = Gauss.symSum R (fun x => a x * b (y - w n * x)) := by
  have h1 := E_hasSum d (g := fun x => (wl d w n).pmf (y - w n * x)) (fun _ => Dist.pmf_nonneg _ _)
  rw [← wl_pmf_succ, ← pm_eq] at h1
  refine (h1.congr (fun _ => Iff.rfl) (fun x _ => by rw [← pm_eq, ha, hb])).unique
    (hasSum_symSum R (fun x => ?_) (fun x hx => by rw [hz x hx, Semiring.zero_mul]))
  rw [← ha, ← hb]; exact Noise.mul_nonneg' (pm_nonneg _ _) (pm_nonneg _ _)

theorem pm_map_unif (N : Nat) (g : Nat → Int) (k : Int) :
    pm ((Dist.unif (List.range N)).map g) k = ((sumTo N (fun x => (iv (g x = k) : Int)) : Int) : ℝ) * (N : ℝ)⁻¹ := by
  rw [pm_eq]; unfold Dist.pmf
  rw [Dist.E_map, E_unif_range, Noise.avg_eq, intCast_sumTo]
  congr 1
  refine sumTo_congr (fun x _ => ?_)
  unfold iv; split
  · exact Ring.intCast_one.symm
  · exact Ring.intCast_zero.symm

theorem Mlist_eq : E2E.Mlist = Gauss.Mlist := by decide +kernel
theorem gaussM_eq (k : Nat) : E2E.gaussM k = Gauss.M k := by unfold E2E.gaussM Gauss.M; rw [Mlist_eq]
theorem M_zero_eq : (2 ^ 128 - 2 * 164999023481687556270983098898619259518 : Int) = ((Gauss.M 0 : Nat) : Int) := by
  decide +kernel

theorem gauss_count' (k : Int) :
    sumTo (2 ^ 128) (fun x => (iv (gauss E2E.gaussM x = k) : Int)) = ((Gauss.M k.natAbs : Nat) : Int) := by
  by_cases hk : -155 ≤ k ∧ k ≤ 155
  · rw [gauss_count E2E.gaussM (by rw [E2E.gauss_ends.1]; decide) k hk]
    split
    · next c => rw [E2E.gauss_ends.1, c]; exact M_zero_eq
    · rw [gaussM_eq]
  · rw [Gauss.M_zero _ (by omega)]
    exact sumTo_eq_zero (fun x _ => by have := gauss_range E2E.gaussM x; exact iv_false (by omega))

theorem pm_gaussLaw' (k : Int) : pm E2E.gaussLaw k = Gauss.p k.natAbs := by
  have h := pm_map_unif (2 ^ 128) (gauss E2E.gaussM) k
  rw [gauss_count', Ring.intCast_natCast] at h
  exact h

theorem p_zero (x : Int) (h : 155 < x.natAbs) : (Gauss.p x.natAbs : ℝ) = 0 := by
  unfold Gauss.p; rw [Gauss.M_zero _ h, Noise.cast_zero, Semiring.zero_mul]

theorem aa_eq (i : Nat) : (((Gauss.aa i).1 : Nat) : Int) = chainA (i + 1) ∧ (((Gauss.aa i).2 : Nat) : Int) = chainA (i + 2) := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    have := chainA_pos i
    obtain ⟨a, b⟩ := ih
    show ((7 * (Gauss.aa i).2 - (Gauss.aa i).1 : Nat) : Int) = 7 * chainA (i + 2) - chainA (i + 1)
    omega

theorem pm_plain (n : Nat) (y : Int) :
    pm (wl E2E.gaussLaw (fun i => chainA (i + 1)) (n + 1)) y = Gauss.law (Gauss.plain (n + 1)) y := by
  induction n generalizing y with
  | zero => rw [wl_one _ rfl]; exact pm_gaussLaw' y
  | succ n ih =>
    rw [wl_succ _ _ _ 155 pm_gaussLaw' ih p_zero, ← (aa_eq (n + 1)).1]
    rfl

theorem pm_chain (m a : Nat) (hm : 1 ≤ m) (y : Int) :
    pm ((E2E.draws E2E.gaussLaw 0 (m + 1)).map (chainVal m a)) y = Gauss.law (Gauss.chainA m a) y := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have e : (E2E.draws E2E.gaussLaw 0 (n + 1 + 1)).map (chainVal (n + 1) a)
      = wl E2E.gaussLaw (chainW (n + 1) a) (n + 1 + 1) := by
    unfold wl; congr 1; funext G
    unfold chainVal
    rw [sumTo_succ (n + 1)]
    congr 1
    · exact sumTo_congr (fun i hi => by unfold chainW; rw [if_pos hi])
    · unfold chainW; rw [if_neg (Nat.lt_irrefl _)]
  rw [e, wl_succ _ _ _ 155 pm_gaussLaw' (b := Gauss.law (Gauss.plain (n + 1))) (fun x => by
    rw [wl_congr (w' := fun i => chainA (i + 1)) _ (fun i hi => by unfold chainW; rw [if_pos hi])]
    exact pm_plain n x) p_zero]
  have : chainW (n + 1) a (n + 1) = a := by unfold chainW; rw [if_neg (Nat.lt_irrefl _)]
  rw [this]
  rfl

theorem pm_sum (d : Dist Int) (ws : List Nat) (hd : ∀ y, pm d y = Gauss.law ws y) (n : Nat) (y : Int) :
    pm ((E2E.draws d 0 (n + 1)).map (sumTo (n + 1))) y = Gauss.sumLaw ws n y := by
  have e : ∀ n, (E2E.draws d 0 n).map (sumTo n) = wl d (fun _ => 1) n := fun n => by
    unfold wl; congr 1; funext G; exact sumTo_congr (fun i _ => (Int.one_mul _).symm)
  rw [e]
  induction n generalizing y with
  | zero => rw [wl_one _ rfl]; exact hd y
  | succ n ih => rw [wl_succ _ _ _ (Gauss.supp ws) hd ih (Gauss.law_support ws)]; rfl

theorem rule_eq : ∀ f, f < 63 →
    ruleDither 20 (715 * 2 ^ 44) (f + 1)
      = ((Gauss.entry (f + 1) 0).1, (Gauss.entry (f + 1) 0).2.1 * 2 ^ (Gauss.entry (f + 1) 0).2.2) ∧
    ruleDither 19 (925 * 2 ^ 41) (f + 1)
      = ((Gauss.entry (f + 1) 1).1, (Gauss.entry (f + 1) 1).2.1 * 2 ^ (Gauss.entry (f + 1) 1).2.2) := by
  decide +kernel

theorem exp_le_ratio (n A B : Nat) (h1 : n < 2 ^ 300) (h2 : B * 2 ^ 300 ≤ A * (2 ^ 300 - n)) :
    exp ((n : ℝ) * Gauss.u) * (B : ℝ) ≤ (A : ℝ) := by
  have up := IsExp.up (E := exp) ⟨exp_add, add_one_le_exp⟩ ((n : ℝ) * Gauss.u)
  have ep := exp_pos ((n : ℝ) * Gauss.u)
  have c1 := Noise.cast_lt (K := ℝ) h1
  have c2 := Noise.cast_le (K := ℝ) h2
  rw [Noise.cast_mul, Noise.cast_mul, Noise.cast_sub (Nat.le_of_lt h1)] at c2
  have mu := Gauss.mul_inv' (K := ℝ) _ (Nat.two_pow_pos 300)
  have tp := Noise.cast_pos (K := ℝ) (Nat.two_pow_pos 300)
  have a0 := Noise.cast_nonneg (K := ℝ) A
  unfold Gauss.u at up ep ⊢
  generalize exp ((n : ℝ) * ((2 ^ 300 : Nat) : ℝ)⁻¹) = e at *
  generalize ((2 ^ 300 : Nat) : ℝ)⁻¹ = j at *
  generalize ((2 ^ 300 : Nat) : ℝ) = t at *
  generalize (n : ℝ) = x at *
  generalize (A : ℝ) = a at *
  generalize (B : ℝ) = b at *
  have k1 := Noise.mul_le_left (Std.le_of_lt ep) c2
  have k2 := Noise.mul_le_left (Noise.mul_nonneg' a0 (Std.le_of_lt tp)) up
  have e1 : a * t * (e * (1 - x * j)) = e * (a * (t - x)) := by
    have : a * t * (e * (1 - x * j)) = e * a * t - e * a * x * (t * j) := by grind
    rw [this, mu]; grind
  rw [e1] at k2
  apply Noise.le_of_mul_le tp
  grind

end Sm
