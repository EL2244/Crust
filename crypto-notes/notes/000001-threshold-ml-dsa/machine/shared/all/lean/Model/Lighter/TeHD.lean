import Model.Lighter.TeHC
/-! The two laws. -/
namespace Lighter.TeH
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Num
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec avg_eq avg_congr avg_le avg_add avg_mul_left avg_mul_right avg_const avg_comm)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
variable (R : Row)
theorem fine_eq (F : Nat → ℝ) : R.fineR F =
    avg 𝐔 fun u => avg 𝐒 fun a => avg 𝐒 fun b => avg 𝐒 fun c => F (𝐒 * (15 - above R.A u) + (a + b + c)) := rfl
theorem fine_add (F G : Nat → ℝ) : R.fineR (fun d => F d + G d) = R.fineR F + R.fineR G := by
  simp only [fine_eq, avg_add]
theorem fine_smul (c : ℝ) (F : Nat → ℝ) : R.fineR (fun d => c * F d) = c * R.fineR F := by
  simp only [fine_eq, avg_mul_left]
theorem fine_const (c : ℝ) : R.fineR (fun _ => c) = c := by
  simp only [fine_eq, avg_const (show 0 < 𝐒 by decide), avg_const (show 0 < 𝐔 by decide)]
theorem fine_mono {F G : Nat → ℝ} (h : ∀ d, d ≤ 150994944 → F d ≤ G d) : R.fineR F ≤ R.fineR G := by
  rw [fine_eq, fine_eq]
  exact avg_le fun u _ => avg_le fun a _ => avg_le fun b _ => avg_le fun c _ => h _ (by omega)
noncomputable def iS : ℝ := ((𝐒 : Nat) : ℝ)⁻¹ * ((𝐒 : Nat) : ℝ)⁻¹ * ((𝐒 : Nat) : ℝ)⁻¹ / 6
theorem fine_cdf (y : Int) : R.fineR (fun d => cr f0 (y + d)) = avg 𝐔 (fun u => D3r 𝐒 f3 (y + (𝐒 * (15 - above R.A u) : Nat))) * iS := by
  rw [fine_eq, ← avg_mul_right]
  refine avg_congr fun u _ => ?_
  have t := three 𝐒 (y + (𝐒 * (15 - above R.A u) : Nat))
  have e : ∀ a b c : Nat, y + ((𝐒 * (15 - above R.A u) + (a + b + c) : Nat) : Int)
      = y + ((𝐒 * (15 - above R.A u) : Nat) : Int) + ((a + b + c : Nat) : Int) := fun a b c => by omega
  simp only [e]
  unfold iS
  grind
variable {R}
theorem avg_above (h : R.Ok) (F : Nat → ℝ) : avg 𝐔 (fun u => F (above R.A u)) = mixR F R.A 0 * ((𝐔 : Nat) : ℝ)⁻¹ := by
  have m := mix_sum 𝐔 rfl F R.A 0 h.tables.2.1 fun c hc =>
    ⟨Nat.zero_le _, Nat.le_of_lt (h.tables.2.2.2.2.2 c (List.mem_append_right _ hc)).2⟩
  simp only [Nat.sub_zero, Nat.zero_add] at m
  rw [avg_eq, m]
theorem ne0 {n : Nat} (h : 0 < n) : (n : ℝ) ≠ 0 := by have := Noise.cast_pos (K := ℝ) h; grind
theorem law0 (h : R.Ok) : Law (fun F => R.fineR fun d => F (-(d : Int))) R.A (D3r 𝐒 f3) ((D3 : Nat) : ℝ) where
  add F G := fine_add R _ _
  smul c F := fine_smul R _ _
  const c := fine_const R c
  mono F G k := fine_mono R fun d hd => k _ (by omega)
  cdf y := by
    have e : ∀ d : Nat, y - -(d : Int) = y + d := fun d => by omega
    simp only [e]
    rw [fine_cdf, avg_above h fun a => D3r 𝐒 f3 (y + (𝐒 * (15 - a) : Nat)), show D3 = 6 * (𝐒 * 𝐒 * 𝐒) * 𝐔 by decide +kernel]
    simp only [Noise.cast_mul]
    rw [Noise.cast_lit 6]
    have a := ne0 (show 0 < 𝐒 by decide)
    have b := ne0 (show 0 < 𝐔 by decide)
    unfold iS
    generalize ((𝐒 : Nat) : ℝ) = s at *
    generalize ((𝐔 : Nat) : ℝ) = U at *
    grind
theorem off_sum (R : Row) (G : Nat → ℝ) : sumTo 𝐩ₙ (fun v => G (R.off v)) = ((121 : Nat) : ℝ) * sumTo 𝐠 G + sumTo 51185561 G :=
  off_gen 𝐩ₙ 𝐠 121 51185561 (by decide) (by decide) R.wlo G
theorem off_avg (R : Row) (k : Int) : avg 𝐩ₙ (fun v => D3r 𝐒 f3 (k - (R.off v : Nat))) = Q4r k * (((𝐩ₙ : Nat) : ℝ)⁻¹ / 4) := by
  have a := tele_dn (anti43 𝐒) k 𝐠
  have b := tele_dn (anti43 𝐒) k 51185561
  rw [avg_eq, off_sum R fun o => D3r 𝐒 f3 (k - o), Noise.cast_lit 121]
  unfold Q4r
  rw [← a, ← b]
  grind
theorem law1 (h : R.Ok) : Law (fun F => avg 𝐩ₙ fun v => R.fineR fun d => F ((R.off v : Int) - d)) R.A Q4r ((D4 : Nat) : ℝ) where
  add F G := by rw [← avg_add]; exact avg_congr fun v _ => fine_add R _ _
  smul c F := by rw [← avg_mul_left]; exact avg_congr fun v _ => fine_smul R _ _
  const c := by rw [avg_congr fun v _ => fine_const R c, avg_const (by decide)]
  mono F G k := avg_le fun v _ => fine_mono R fun d hd => k _ (by omega)
  cdf y := by
    have e : ∀ v d : Nat, y - ((R.off v : Int) - d) = y - R.off v + d := fun v d => by omega
    have e' : ∀ v u : Nat, y - R.off v + ((𝐒 * (15 - above R.A u) : Nat) : Int) = y + ((𝐒 * (15 - above R.A u) : Nat) : Int) - R.off v :=
      fun v u => by omega
    simp only [e, fine_cdf, e']
    rw [avg_mul_right, avg_comm, avg_congr fun u _ => off_avg R _, avg_mul_right,
      avg_above h fun a => Q4r (y + (𝐒 * (15 - a) : Nat)), show D4 = 24 * (𝐒 * 𝐒 * 𝐒) * 𝐩ₙ * 𝐔 by decide +kernel]
    simp only [Noise.cast_mul]
    rw [Noise.cast_lit 24]
    have a := ne0 (show 0 < 𝐒 by decide)
    have b := ne0 (show 0 < 𝐔 by decide)
    have c := ne0 (show 0 < 𝐩ₙ by decide)
    unfold iS
    generalize ((𝐒 : Nat) : ℝ) = s at *
    generalize ((𝐔 : Nat) : ℝ) = U at *
    generalize ((𝐩ₙ : Nat) : ℝ) = P at *
    grind
theorem theta_of (h : R.Ok) {N s n x : Nat} {θ : List Nat} (hc : full R N s Q4 D4 θ n = true) (hx : x ≤ 8 * n) : R.Theta (thOf θ) x :=
  fun i hi φ => of_full (law1 h) (Nat.le_of_eq h.tables.2.2.1) Q4_ge (by decide +kernel) hc i (by omega) φ
theorem theta0_of (h : R.Ok) {N s n x : Nat} {θ : List Nat} (hc : full R N s Q3 D3 θ n = true) (hx : x ≤ 8 * n) : R.Theta0 (thOf θ) x :=
  fun i hi φ => of_full (law0 h) (Nat.le_of_eq h.tables.2.2.1) Q3_ge (by decide +kernel) hc i (by omega) φ
theorem sum_id (n : Nat) : 2 * sumTo n (fun o => (o : ℝ)) ≤ (n : ℝ) * n := by
  induction n with
  | zero => rw [sumTo_zero, Noise.cast_zero]; grind
  | succ n ih => rw [sumTo_succ, Noise.cast_add, Noise.cast_one]; grind
theorem off_mean (R : Row) : avg 𝐩ₙ (fun v => ((R.off v : Nat) : ℝ)) ≤ 67500000 := by
  have a := sum_id 𝐠
  have b := sum_id 51185561
  rw [Noise.avg, off_sum R fun o => (o : ℝ), Noise.cast_lit 121, Noise.cast_lit 16291530649]
  rw [Noise.cast_lit 134217728] at a
  rw [Noise.cast_lit 51185561] at b
  grind
end Lighter.TeH
