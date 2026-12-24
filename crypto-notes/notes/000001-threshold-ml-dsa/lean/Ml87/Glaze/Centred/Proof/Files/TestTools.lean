import Ml87.Glaze.Common.Tools.OracleTable
import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Centred.Common.Rare
-- A copy of `Glaze.Centred.Proof.Files.TestTools` at the constants of ML-DSA-87.
/-! # Runs on a filled table, and a Chernoff bound for trials that are nearly fresh -/
noncomputable section
namespace Glaze.Game.Named.Tools
open Common Classical Function Finset
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

theorem mean_random (p : Prog Z V α) (φ : α → ℝ≥0∞) : mean ((Env.random ν).law p) φ = mean (lawWith (ro ν) p fun _ => none) fun r => φ r.1 := by
  rw [Env.mean_law]; exact mean_pure ..
theorem keeps (p : Prog Z V α) {T : Tab V} {z : Z} {v : V z} (h : T z = some v) : ∀ r ∈ (lawWith (ro ν) p T).support, r.2 z = some v :=
  lawWith_inv (Inv := fun T : Tab V => T z = some v) (fun x s hs r hr => by
    obtain ⟨e, e'⟩ := mem_ro ν hr
    rw [e]
    by_cases c : z = x
    · subst c; rw [update_self, e' v hs]
    · rw [update_of_ne c, hs]) p h
theorem filled {x : Z} {T : Tab V} {r} (h : r ∈ (ro ν x T).support) : r.2 x = some r.1 := by rw [(mem_ro ν h).1, update_self]
theorem off {T : Tab V} {x z : Z} (h : z ≠ x) (v) : update T x v z = T z := update_of_ne h ..
/-- A program that never calls at the points of `B` leaves them as they are. -/
theorem avoids {B : Set Z} {p : Prog Z V α} (hp : p.Calls (fun z => decide (z ∈ B)) 0) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) p T).support, ∀ z ∈ B, r.2 z = T z := by
  intro r hr
  obtain ⟨_, h⟩ := lawWith_inv_calls (h := ro ν) (Inv := fun m U => m = 0 ∧ ∀ z ∈ B, U z = T z) (fun x s m hx hs r hr => by
    refine ⟨by omega, fun z hz => ?_⟩
    have : x ∉ B := by simpa [hs.1] using hx
    rw [(mem_ro ν hr).1, update_of_ne (fun e : z = x => this (e ▸ hz)), hs.2 z hz]) hp.law ⟨rfl, fun _ _ => rfl⟩ r hr
  exact h.2
/-- Two tables that agree off `B` give one result, unless the run touches `B`. -/
theorem apart (B : Set Z) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1) (p : Prog Z V α) (T U : Tab V) (h : ∀ z ∉ B, T z = U z) :
    mean (lawWith (ro ν) p T) (fun r => φ r.1) ≤ mean (lawWith (ro ν) p U) fun r => φ r.1 + ind (∃ z ∈ B, r.2 z ≠ none) := by
  induction p using Prog.induction_do generalizing T U with
  | hp a => simp
  | hs _ q k ih => simp only [mean_lawWith_sample_seq]; exact mean_mono _ fun b _ => ih b T U h
  | hc x k ih =>
    simp only [mean_lawWith_call_seq]
    by_cases c : x ∈ B
    · refine (mean_le_one _ fun _ => mean_le_one _ fun _ => hφ _).trans (le_mean _ fun r hr => le_mean _ fun s hs => ?_)
      have : s.2 x = some r.1 := keeps ν _ (filled ν hr) s hs
      rw [ind_pos ⟨x, c, by simp [this]⟩]
      exact le_add_self
    · rcases e : U x with _ | v
      · rw [ro_none ν e, ro_none ν ((h x c).trans e), mean_map, mean_map]
        refine mean_mono _ fun v _ => ih v _ _ fun z hz => ?_
        by_cases d : z = x
        · subst d; simp
        · simp [update_of_ne d, h z hz]
      · rw [ro_some ν e, ro_some ν ((h x c).trans e), mean_pure, mean_pure]
        exact ih v T U h
/-- The answers of a row of calls stay in the table. -/
theorem stored {n : ℕ} {P : α → Tab V → Prop} (stable : ∀ a T U, (∀ z v, T z = some v → U z = some v) → P a T → P a U)
    {f : Fin n → Prog Z V α} (h : ∀ j T, ∀ r ∈ (lawWith (ro ν) (f j) T).support, P r.1 r.2) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) (each n f) T).support, ∀ j, P (r.1 j) r.2 := by
  induction n generalizing T with
  | zero => exact fun _ _ j => j.elim0
  | succ n ih =>
    intro r hr j
    rw [each_succ, mem_lawWith_seq] at hr
    obtain ⟨x, hx, hr⟩ := hr
    rw [mem_lawWith_seq] at hr
    obtain ⟨y, hy, hr⟩ := hr
    rw [mem_lawWith_pure.1 hr]
    refine Fin.cases ?_ (fun j => ih (fun j => h j.succ) _ y hy j) j
    exact stable _ _ _ (fun z v e => keeps ν _ e y hy) (h 0 T x hx)

/-- Trials in a row, each within `ε` of the law `L` on each table that the trials before it leave. -/
theorem trials (L : PMF Prop) (pass : α → Prop) (w : Prop → ℝ≥0∞) (ε : ℝ≥0∞) (n : ℕ) (f : Fin n → Prog Z V α) (Inv : ℕ → Tab V → Prop)
    (h : ∀ (i : Fin n) T, Inv i T → (∀ r ∈ (lawWith (ro ν) (f i) T).support, Inv (i + 1) r.2) ∧
      ∀ φ : Prop → ℝ≥0∞, (∀ a, φ a ≤ 1) → mean (lawWith (ro ν) (f i) T) (fun r => φ (pass r.1)) ≤ mean L φ + ε)
    (T : Tab V) (hT : Inv 0 T) (c : ℝ≥0∞) :
    mean (lawWith (ro ν) (each n f) T) (fun r => min 1 (c * ∏ i, w (pass (r.1 i)))) ≤ min 1 (c * mean L w ^ n) + n * ε := by
  induction n generalizing Inv T c with
  | zero => simp [each_zero]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := h 0 T hT
    simp only [each_succ, mean_lawWith_seq, mean_lawWith_pure, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_assoc]
    refine (mean_mono _ fun r hr => ih (fun i => f i.succ) (fun i => Inv (i + 1)) (fun i => h i.succ) r.2 (by simpa using h0 r hr) _).trans ?_
    rw [mean_add_const, Nat.cast_succ, add_mul, one_mul, add_comm (n * ε), ← add_assoc]
    gcongr
    refine (h1 (fun a => min 1 (c * w a * mean L w ^ n)) fun _ => min_le_left ..).trans ?_
    gcongr
    refine le_min (mean_le_one _ fun _ => min_le_left ..) ((mean_mono _ fun _ _ => min_le_right ..).trans (le_of_eq ?_))
    rw [mean_mul_const, mean_mul, pow_succ', mul_assoc]

/-- A test on the second part leaves the first part uniform. -/
theorem given_first [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (test : β → Prop) (g : α → ℝ≥0∞) :
    mean (given (unif (α × β)) fun x => test x.2) (fun x => g x.1) = mean (unif α) g := by
  by_cases h : (unif (α × β)).toOuterMeasure {x | test x.2} = 0
  · rw [given_of_null h, mean_unif_prod]; simp
  · have := mul_mean_given (unif (α × β)) (fun x => test x.2) fun x => g x.1
    refine (ENNReal.mul_right_inj h (by rw [← mean_ind]; exact mean_ind_ne_top _ _)).1 (this.trans ?_)
    rw [← mean_ind, mean_unif_prod, mean_unif_prod]
    simp only [mean_const]
    rw [← mean_mul]
    refine mean_congr _ fun a _ => ?_
    rw [← mean_mul_const]
    exact mean_congr _ fun b _ => by simp [ind]

/-- The numbers of the Chernoff bound. -/
theorem chernoff {p b : ℝ} (n k : ℕ) (hb : b * n = k) (p0 : 0 < p) (pb : p < b) (b1 : b < 1) : let s := b * (1 - p) / (p * (1 - b))
    1 ≤ s ∧ (s ^ k)⁻¹ * (p * s + (1 - p)) ^ n = Real.exp (-n * (b * Real.log (b / p) + (1 - b) * Real.log ((1 - b) / (1 - p)))) := by
  intro s
  have q0 : 0 < 1 - b := by linarith
  have q1 : 0 < 1 - p := by linarith
  have b0 : 0 < b := by linarith
  refine ⟨(one_le_div (by positivity)).2 (by nlinarith), ?_⟩
  have e : p * s + (1 - p) = Real.exp (-Real.log ((1 - b) / (1 - p))) := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]; simp only [s]; field_simp; ring
  have e' : s = Real.exp (Real.log (b / p) - Real.log ((1 - b) / (1 - p))) := by
    rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]; simp only [s]; field_simp
  rw [e, e', ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, ← hb]
  congr 1; ring
theorem ofReal_tilt {s m : ℝ} (s0 : 0 < s) (m0 : 0 ≤ m) (k n : ℕ) : (ENNReal.ofReal s ^ k)⁻¹ * .ofReal m ^ n = .ofReal ((s ^ k)⁻¹ * m ^ n) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow s0.le, ENNReal.ofReal_pow m0]

end Glaze.Game.Named.Tools
