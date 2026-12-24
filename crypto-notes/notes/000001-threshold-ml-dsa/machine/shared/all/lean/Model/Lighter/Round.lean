import Model.Lighter.Fun
import Model.Smooth.Pmf
/-! Rounding with f + 1 additive shares, read literally, has the law that the functionality uses. -/
namespace Lighter
open Skel Sig Lean.Grind E2E

/-- One party rounds its share X with its noise e. -/
def roundShare (Λ X e : Int) : Int := roundTo (𝐪 * (Λ * X % 𝐩) + e)
/-- f shares are uniform and the last one completes the sum to x − xa. Each party rounds, and ȳ is the sum modulo q. -/
def Row.literal (R : Row) (f : Nat) (x xa : Nat → Int) : Dist (Nat → Int) :=
  prodF (fun n => (draws (R.dither f n) 0 (f + 1)).bind fun e => (draws (unifNat 𝐩ₙ) 0 f).map fun X =>
    (roundShare (R.lam n) ((x n - xa n - sumTo f fun h => (X h : Int)) % 𝐩) (e f) + sumTo f fun h => roundShare (R.lam n) (X h) (e h)) % 𝐪)
    (fun _ => 0) (List.range R.d)

namespace Sm2
open Sm
attribute [local irreducible] sumTo
theorem unif_bij (N : Nat) (π τ : Nat → Nat) (hπ : ∀ i, i < N → π i < N) (hτ : ∀ j, j < N → τ j < N) (h1 : ∀ i, i < N → τ (π i) = i)
    (h2 : ∀ j, j < N → π (τ j) = j) (g : Nat → Rat) : (unifNat N).E (fun x => g (π x)) = (unifNat N).E g := by
  apply Real.ofRat_inj
  unfold unifNat
  rw [E_unif_range, E_unif_range]
  unfold Noise.avg
  rw [Lift.sumTo_bij N π τ hπ hτ h1 h2 fun u => Real.ofRat (g u)]

theorem sum_setAt {α : Type} (n : Nat) (φ : Nat → α → Int) (e : Nat → α) (x : α) :
    sumTo (n + 1) (fun h => φ h (setAt e n x h)) = sumTo n (fun h => φ h (e h)) + φ n x := by
  rw [sumTo_succ]
  congr 1
  · exact sumTo_congr (fun h hh => by rw [setAt_ne _ _ (by omega)])
  · unfold setAt; rw [if_pos rfl]

theorem draws_sum {α : Type} (d : Dist α) (a : α) (φ : Nat → α → Int) (ψ : α → Int)
    (h : ∀ j (g : Int → Rat), d.E (fun x => g (φ j x)) = d.E fun x => g (ψ x)) (n : Nat) : ∀ Φ : Int → Rat,
    (draws d a n).E (fun X => Φ (sumTo n fun j => φ j (X j))) = (draws d a n).E fun X => Φ (sumTo n fun j => ψ (X j)) := by
  unfold draws
  induction n with
  | zero => intro Φ; simp only [sumTo_zero]
  | succ n ih =>
    intro Φ
    rw [prodF_range_succ, prodF_range_succ]
    simp only [sum_setAt n φ, sum_setAt n fun _ => ψ]
    rw [← ih fun S => d.E fun x => Φ (S + ψ x)]
    exact Dist.E_congr _ fun e => h n fun y => Φ (sumTo n (fun j => φ j (e j)) + y)

theorem prodF_map {α : Type} (d : Nat → Dist α) (a : α) (g : Nat → α → Int) (n : Nat) : ∀ G : (Nat → Int) → Rat,
    (prodF (fun j => (d j).map (g j)) (fun _ => 0) (List.range n)).E G
      = (prodF d (fun _ => a) (List.range n)).E fun X => G fun j => if j < n then g j (X j) else 0 := by
  induction n with
  | zero => intro G; simp [prodF]
  | succ n ih =>
    intro G
    rw [prodF_range_succ, prodF_range_succ, ih]
    refine Dist.E_congr _ fun X => ?_
    rw [Dist.E_map]
    refine Dist.E_congr _ fun x => congrArg G (funext fun j => ?_)
    unfold setAt
    by_cases e : j = n
    · subst e; simp
    · by_cases c : j < n
      · simp only [if_neg e, if_pos c, if_pos (show j < n + 1 by omega)]
      · simp only [if_neg e, if_neg c, if_neg (show ¬ j < n + 1 by omega)]

theorem round_exact (N : Int) : 𝐩 * roundTo N = N + cmod (-N) 𝐩 := by unfold roundTo cmod; split <;> omega
def res (Λ e : Int) (X : Nat) : Nat := ((-(𝐪 * Λ * X) - e) % 𝐩).toNat
theorem share_exact (Λ X e : Int) : ∃ k : Int, 𝐩 * roundShare Λ X e = 𝐪 * Λ * X + e + cmod ((-(𝐪 * Λ * X) - e) % 𝐩) 𝐩 - 𝐩 * (𝐪 * k) := by
  refine ⟨Λ * X / 𝐩, ?_⟩
  unfold roundShare
  rw [round_exact, Int.mul_assoc]
  generalize Λ * X = y
  unfold cmod
  split <;> split <;> omega

theorem res_unif {G Λ : Int} (hG : G * 𝐪 * Λ = 𝐩 - 1) (e : Int) (g : Int → Rat) :
    (unifNat 𝐩ₙ).E (fun X => g (cmod (res Λ e X) 𝐩)) = (unifNat 𝐩ₙ).E fun u => g (cmod u 𝐩) := by
  refine unif_bij 𝐩ₙ (res Λ e) (fun u => (G * (u + e) % 𝐩).toNat) (fun i _ => ?_) (fun j _ => ?_) (fun X hX => ?_) (fun u hu => ?_)
    fun u => g (cmod u 𝐩)
  · unfold res; omega
  · omega
  · unfold res
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), Int.emod_def (-(𝐪 * Λ * X) - e)]
    generalize (-(𝐪 * Λ * X) - e) / 𝐩 = k
    have : G * (-(𝐪 * Λ * X) - e - 𝐩 * k + e) = X + 𝐩 * (-X - G * k) := by grind
    rw [this]
    generalize -(X : Int) - G * k = z
    omega
  · unfold res
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), Int.emod_def (G * (u + e))]
    generalize G * (u + e) / 𝐩 = k
    have : -(𝐪 * Λ * (G * (u + e) - 𝐩 * k)) - e = u + 𝐩 * (𝐪 * Λ * k - u - e) := by grind
    rw [this]
    generalize 𝐪 * Λ * k - u - e = z
    omega

theorem shares_exact (Λ : Int) (X : Nat → Nat) (e : Nat → Int) (f : Nat) : ∃ k : Int,
    𝐩 * sumTo f (fun h => roundShare Λ (X h) (e h)) = 𝐪 * Λ * sumTo f (fun h => (X h : Int)) + sumTo f e
      + sumTo f (fun h => cmod (res Λ (e h) (X h)) 𝐩) - 𝐩 * (𝐪 * k) := by
  induction f with
  | zero => exact ⟨0, by simp only [sumTo_zero]; omega⟩
  | succ f ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨j, hj⟩ := share_exact Λ (X f) (e f)
    refine ⟨k + j, ?_⟩
    simp only [sumTo_succ]
    unfold res at *
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), Int.mul_add (𝐪 * Λ)]
    omega

theorem sum_round (Λ x : Int) (X : Nat → Nat) (e : Nat → Int) (f : Nat) :
    (roundShare Λ ((x - sumTo f fun h => (X h : Int)) % 𝐩) (e f) + sumTo f fun h => roundShare Λ (X h) (e h)) % 𝐪
      = roundTo (𝐪 * Λ * x + sumTo (f + 1) e + sumTo f fun h => cmod (res Λ (e h) (X h)) 𝐩) % 𝐪 := by
  obtain ⟨k, hk⟩ := shares_exact Λ X e f
  obtain ⟨j, hj⟩ := share_exact Λ ((x - sumTo f fun h => (X h : Int)) % 𝐩) (e f)
  rw [sumTo_succ]
  generalize sumTo f (fun h => (X h : Int)) = S at *
  have c : ∀ y : Int, -8145765324 ≤ cmod y 𝐩 ∧ cmod y 𝐩 ≤ 8145765324 := fun y => by unfold cmod; split <;> omega
  have c0 := c ((-(𝐪 * Λ * ((x - S) % 𝐩)) - e f) % 𝐩)
  generalize cmod ((-(𝐪 * Λ * ((x - S) % 𝐩)) - e f) % 𝐩) 𝐩 = r at *
  have m : 𝐪 * Λ * ((x - S) % 𝐩) = 𝐪 * Λ * x - 𝐪 * Λ * S - 𝐩 * (𝐪 * (Λ * ((x - S) / 𝐩))) := by rw [Int.emod_def]; grind
  rw [m] at hj
  generalize Λ * ((x - S) / 𝐩) = i at *
  generalize 𝐪 * Λ * x = a at *
  generalize 𝐪 * Λ * S = b at *
  generalize roundShare Λ ((x - S) % 𝐩) (e f) = y at *
  generalize sumTo f (fun h => roundShare Λ (X h) (e h)) = Y at *
  generalize sumTo f (fun h => cmod (res Λ (e h) (X h)) 𝐩) = κ at *
  have : roundTo (a + (sumTo f e + e f) + κ) = y + Y + 𝐪 * (i + j + k) := by unfold roundTo; omega
  rw [this]; omega
end Sm2
open Sm2 in
theorem Row.literal_eq (R : Row) (hG : ∀ n, 0 < (R.part n).G ∧ 1944 % (R.part n).G = 0) (f : Nat) (x xa : Nat → Int) :
    Dist.Eqv (R.literal f x xa) ((R.rounded f x xa).map fun y n => y n % 𝐪) := by
  have hs : ∀ n, ((R.part n).G : Int) * 𝐪 * R.lam n = 𝐩 - 1 := fun n => by
    have a := Int.mul_ediv_cancel' (a := ((R.part n).G : Int)) (b := 1944)
      (Int.natCast_dvd_natCast.2 (Nat.dvd_of_mod_eq_zero (hG n).2))
    unfold Row.lam
    rw [Int.mul_right_comm, a]; rfl
  let C : Dist Int := (draws (unifNat 𝐩ₙ) 0 f).map fun u => sumTo f fun h => cmod (u h) 𝐩
  let g : Nat → Int → Int → Int := fun n E κ => roundTo (𝐪 * R.lam n * (x n - xa n) + E + κ) % 𝐪
  have one : Dist.Eqv (R.literal f x xa) (prodF (fun n => ((draws (R.dither f n) 0 (f + 1)).map (sumTo (f + 1))).bind fun E => C.map (g n E))
      (fun _ => 0) (List.range R.d)) := prodF_congr _ fun n _ Φ => by
    simp only [Dist.E_bind, Dist.E_map, C]
    refine Dist.E_congr _ fun e => ?_
    simp only [sum_round]
    exact draws_sum (unifNat 𝐩ₙ) 0 (fun h X => cmod (res (R.lam n) (e h) X) 𝐩) (fun u => cmod u 𝐩)
      (fun h => res_unif (hs n) (e h)) f fun κ => Φ (g n (sumTo (f + 1) e) κ)
  refine (one.trans (prodF_bind _ (fun n E => C.map (g n E)) (fun _ => 0) _ List.nodup_range)).trans fun Φ => ?_
  unfold Row.rounded Row.eLaw Row.carry
  simp only [Dist.E_bind, Dist.E_map]
  refine Dist.E_congr _ fun E => ?_
  rw [prodF_map (fun _ => C) 0 fun n => g n (E n)]
  refine Dist.E_congr _ fun κ => congrArg Φ (funext fun n => ?_)
  split <;> rfl
end Lighter
