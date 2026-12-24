-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.SumLaw`.
import Common.Hops.Proof.Eval
import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Games.Eng.Join
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Core.RenyiEach
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
open Common Common.Gauss Shared.Gauss.Numbers
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Round
open Classical Finset Shared.Games Moulin.Proof Real
open Shared.Games.Engine (Near J)
open scoped ENNReal
variable {α : Type} [AddCommMonoid α]

def conv (p p' : PMF α) : PMF α := p.bind fun a => p'.map (a + ·)
def sumLaw (p : PMF α) (n : ℕ) : PMF α := (each n fun _ => p).map (∑ i, · i)
def prodLaw (p p' : PMF ℤ) : PMF Pair := do pure (← each _ fun _ => p, ← each _ fun _ => p')
theorem sumLaw_zero (p : PMF α) : sumLaw p 0 = PMF.pure 0 := by
  show (PMF.pure _).map _ = _
  rw [PMF.pure_map]; rfl
theorem sumLaw_succ (p : PMF α) (n : ℕ) : sumLaw p (n + 1) = conv p (sumLaw p n) := by
  show (p.bind fun a => (each n fun _ => p).bind fun v => PMF.pure (Fin.cons a v : Fin (n + 1) → α)).map _ = _
  simp only [conv, sumLaw, PMF.map_bind, PMF.pure_map, PMF.map_comp, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rfl
theorem sumLaw_one (p : PMF α) : sumLaw p 1 = p := by
  rw [sumLaw_succ, sumLaw_zero, conv]
  simp only [PMF.pure_map, add_zero, PMF.bind_pure]
theorem each_shift {n : ℕ} (p : PMF α) (x : Fin n → α) :
    (each n fun i => p.map (x i + ·)) = (each n fun _ => p).map (x + ·) := by
  induction n with
  | zero => show PMF.pure _ = (PMF.pure _).map _; rw [PMF.pure_map]; exact congrArg _ (Subsingleton.elim _ _)
  | succ n ih =>
    show (p.map (x 0 + ·)).bind (fun a => (each n fun i => p.map (x i.succ + ·)).bind fun v => PMF.pure (Fin.cons a v : Fin (n + 1) → α)) =
      (p.bind fun a => (each n fun _ => p).bind fun v => PMF.pure (Fin.cons a v : Fin (n + 1) → α)).map _
    simp only [ih, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
    refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg _ (funext fun i => ?_)))
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
theorem each_conv {n : ℕ} (p p' : PMF α) : (each n fun _ => conv p p') = conv (each n fun _ => p) (each n fun _ => p') := by
  rw [conv, conv, Shared.Gauss.Core.each_bind (fun _ => p) fun _ a => p'.map (a + ·)]
  simp only [each_shift]
theorem prodLaw_conv (p p' u u' : PMF ℤ) : conv (prodLaw p p') (prodLaw u u') = prodLaw (conv p u) (conv p' u') := by
  show ((each _ fun _ => p).bind fun a => (each _ fun _ => p').bind fun b => PMF.pure (a, b)).bind (fun x =>
      ((each _ fun _ => u).bind fun a => (each _ fun _ => u').bind fun b => PMF.pure (a, b)).map (x + ·)) =
    (each _ fun _ => conv p u).bind fun a => (each _ fun _ => conv p' u').bind fun b => PMF.pure (a, b)
  simp only [each_conv]
  simp only [conv, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def, Prod.mk_add_mk]
  exact congrArg _ (funext fun a => PMF.bind_comm ..)
theorem prodLaw_sum (p p' : PMF ℤ) : ∀ n, sumLaw (prodLaw p p') (n + 1) = prodLaw (sumLaw p (n + 1)) (sumLaw p' (n + 1))
  | 0 => by simp only [zero_add, sumLaw_one]
  | n + 1 => by rw [sumLaw_succ, prodLaw_sum p p' n, prodLaw_conv, ← sumLaw_succ, ← sumLaw_succ]
theorem prodLaw_le {p p' u u' : PMF ℤ} {c : ℝ≥0∞} (h : ∀ z, p z ≤ c * u z) (h' : ∀ z, p' z ≤ c * u' z) (x : Pair) :
    prodLaw p p' x ≤ c ^ 2816 * prodLaw u u' x := by
  have one {n : ℕ} {f g : Fin n → ℝ≥0∞} (h : ∀ k, f k ≤ c * g k) : ∏ k, f k ≤ c ^ n * ∏ k, g k :=
    (Finset.prod_le_prod' fun k _ => h k).trans_eq (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin])
  rw [prodLaw, prodLaw, pair_apply, pair_apply, each_apply, each_apply, each_apply, each_apply,
    show 2816 = 5 * 256 + 6 * 256 from rfl, pow_add, mul_mul_mul_comm]
  exact mul_le_mul' (one fun k => h _) (one fun k => h' _)
theorem conv_eq (p p' : PMF ℤ) : conv p p' = (do let v ← p; let x ← p'; pure (v + ((1 : ℕ) : ℤ) * x)) := by
  simp only [Nat.cast_one, one_mul]; rfl

theorem wide_join {s1 s2 s' : ℝ} (h1 : 5 ≤ s1) (h2 : 5 ≤ s2) (h' : 0 < s') (hs : s' ^ 2 = s1 ^ 2 + s2 ^ 2) : 3 ≤ s1 * s2 / s' := by
  rw [le_div_iff₀ h']
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  have a : 25 ≤ s1 ^ 2 := by nlinarith
  have b : 25 ≤ s2 ^ 2 := by nlinarith
  rw [mul_pow, mul_pow, hs]; nlinarith
theorem near_sum {p : PMF ℤ} {s F : ℝ} (hp : Engine.Near p s F) (hs : 5 ≤ s) :
    ∀ n : ℕ, Engine.Near (sumLaw p (n + 1)) (√((n + 1 : ℕ) * s ^ 2)) (F ^ (n + 1) * J 3 ^ n)
  | 0 => by simpa [sumLaw_one, Real.sqrt_sq (by linarith : 0 ≤ s)] using hp
  | n + 1 => by
    have n1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have big : 5 ≤ √((n + 1 : ℕ) * s ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    have e : s ^ 2 + ((1 : ℕ) : ℝ) ^ 2 * √((n + 1 : ℕ) * s ^ 2) ^ 2 = (n + 1 + 1 : ℕ) * s ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have j := Engine.join p _ s _ F _ 3 1 hp (near_sum hp hs n) (by linarith) (by linarith) (by norm_num)
      (wide_join hs big (Real.sqrt_pos.2 (by positivity)) (by rw [Real.sq_sqrt (by positivity)]; simp))
    rw [e, ← conv_eq, ← sumLaw_succ] at j
    exact j.mono (le_of_eq (by ring))
theorem thetas_down {s1 s2 s' s'' : ℝ} (h1 : 3 ≤ s1) (h2 : 3 ≤ s2) (h' : 3 ≤ s') (h'' : 3 ≤ s'') (hm : s'' * s' = s1 * s2) (u : ℝ) :
    theta s1 0 * theta s2 0 ≤ (1 + 1 / 2 ^ 250) * (theta s'' u * theta s' 0) := by
  have x := (theta_mem (a := 3) (by norm_num) h'' u).1
  have b := (theta_mem (a := 3) (by norm_num) h' 0).1
  have c := (theta_mem (a := 3) (by norm_num) h1 0).2
  have d := (theta_mem (a := 3) (by norm_num) h2 0).2
  have e2 := Engine.delta_three
  have p2 := delta_nonneg 3
  have hp : 0 < √(2 * π) := by positivity
  calc _ ≤ (s1 * √(2 * π) * (1 + 1 / 2 ^ 255)) * (s2 * √(2 * π) * (1 + 1 / 2 ^ 255)) :=
        mul_le_mul (c.trans (by gcongr)) (d.trans (by gcongr)) (theta_pos (by linarith) 0).le (by positivity)
    _ = (s'' * s') * √(2 * π) ^ 2 * ((1 + 1 / 2 ^ 255) * (1 + 1 / 2 ^ 255)) := by rw [hm]; ring
    _ ≤ (s'' * s') * √(2 * π) ^ 2 * ((1 + 1 / 2 ^ 250) * ((1 - 1 / 2 ^ 255) * (1 - 1 / 2 ^ 255))) :=
        mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = (1 + 1 / 2 ^ 250) * ((s'' * √(2 * π) * (1 - 1 / 2 ^ 255)) * (s' * √(2 * π) * (1 - 1 / 2 ^ 255))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (le_trans (by gcongr) x) (le_trans (by gcongr) b)
        (by positivity) (theta_pos (by linarith) u).le) (by positivity)
theorem split {s1 s2 s' : ℝ} (h1 : 5 ≤ s1) (h2 : 5 ≤ s2) (h' : 0 < s') (hs : s' ^ 2 = s1 ^ 2 + s2 ^ 2) (z : ℤ) :
    gauss s' 0 z ≤ .ofReal (1 + 1 / 2 ^ 250) * conv (gauss s1 0) (gauss s2 0) z := by
  have h3 : 3 ≤ s' := by nlinarith [abs_le_abs (le_refl s') (by linarith : -s' ≤ s')]
  have t1 := theta_pos (s := s1) (by linarith) 0
  have t2 := theta_pos (s := s2) (by linarith) 0
  have t' := theta_pos h' 0
  have hr := rho_pos s' (z - 0)
  set u : ℝ := (1 : ℤ) * s2 ^ 2 * z / s' ^ 2
  set M := rho s' (z - 0) / (theta s1 0 * theta s2 0)
  have hM : 0 ≤ M := by positivity
  have e : conv (gauss s1 0) (gauss s2 0) z = .ofReal M * .ofReal (theta (s1 * s2 / s') u) := by
    rw [conv_eq, Nat.cast_one, Annex.Tab.add_apply, ← tsum_weights (by positivity) u, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    have r1 := rho_pos s1 (((z - 1 * x : ℤ) : ℝ) - 0)
    rw [gauss_apply (by linarith), gauss_apply (by linarith), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM]
    congr 1
    have := Annex.Tab.square_join (k := (1 : ℤ)) (z := z) (a := x) (by linarith : 0 < s1) (by linarith : 0 < s2) (hs.trans (by simp))
    push_cast at this ⊢
    calc _ = rho s1 (z - 1 * x - 0) * rho s2 (x - 0) / (theta s1 0 * theta s2 0) := by field_simp
      _ = _ := by rw [this]; simp only [M, u, rho]; push_cast; ring
  rw [e, gauss_apply h'.ne', ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := thetas_down (s1 := s1) (s2 := s2) (by linarith) (by linarith) h3 (wide_join h1 h2 h' hs) (by field_simp) u
  calc rho s' (z - 0) / theta s' 0 = M * (theta s1 0 * theta s2 0) / theta s' 0 := by simp only [M]; field_simp
    _ ≤ M * ((1 + 1 / 2 ^ 250) * (theta (s1 * s2 / s') u * theta s' 0)) / theta s' 0 := by gcongr
    _ = _ := by field_simp
end MoulinMajority.Adaptive.Round
