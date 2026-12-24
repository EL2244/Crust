import Rime.Proof.Figures.Bridge
open Common
noncomputable section
namespace Rime.Constants
open Classical Shared.Games Real
open scoped ENNReal
variable {α β γ : Type}
def byVerdict (a e m : β) : Verdict → β | .accept => a | .excuse => e | .mark => m
theorem given_mean {p : PMF α} {S : α → Prop} (hS : ∃ u, S u ∧ p u ≠ 0) (E : α → β) (b : β) :
    ∑' u, p u * (if S u then (given p S).map E b else 0) = ∑' u, p u * if S u then (PMF.pure (E u) : PMF β) b else 0 := by
  set σ := ∑' y, if S y then p y else 0 with hσ
  have h0 : σ ≠ 0 := by
    obtain ⟨u, h, h'⟩ := hS
    exact fun e => h' (by simpa [h] using ENNReal.tsum_eq_zero.1 e u)
  have h1 : σ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (p.tsum_coe ▸ ENNReal.tsum_le_tsum fun y => by split_ifs <;> simp)
  have e1 : ∑' u, p u * (if S u then (given p S).map E b else 0) = σ * (given p S).map E b := by
    rw [hσ, ← ENNReal.tsum_mul_right]; exact tsum_congr fun u => by split_ifs <;> simp
  have e2 : (given p S).map E b = σ⁻¹ * ∑' u, p u * if S u then (PMF.pure (E u) : PMF β) b else 0 := by
    rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [given_apply hS, PMF.pure_apply]
    split_ifs <;> simp [hσ]
  rw [e1, e2, ← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]
theorem late (p : PMF α) (r : PMF γ) {S : α → Prop} {T : γ → Prop} (g : α → γ → Verdict)
    (hg : ∀ u t, g u t = .excuse ↔ S u ∧ T t) (hS : ∃ u, S u ∧ p u ≠ 0) (A M : β) (E : α → β) :
    (p.bind fun u => r.bind fun t => PMF.pure (byVerdict A (E u) M (g u t))) =
      p.bind fun u => r.bind fun t => byVerdict (PMF.pure A) ((given p S).map E) (PMF.pure M) (g u t) := by
  ext b
  let N (u : α) (t : γ) : ℝ≥0∞ := byVerdict ((PMF.pure A : PMF β) b) 0 ((PMF.pure M : PMF β) b) (g u t)
  let τ := ∑' t, r t * if T t then 1 else 0
  have split (X : α → ℝ≥0∞) (F : α → γ → ℝ≥0∞) (hF : ∀ u t, F u t = N u t + if g u t = .excuse then X u else 0) :
      ∑' u, p u * ∑' t, r t * F u t = ∑' u, p u * ∑' t, r t * N u t + τ * ∑' u, p u * if S u then X u else 0 := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine tsum_congr fun u => ?_
    rw [mul_left_comm, ← mul_add, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
    congr 1
    refine tsum_congr fun t => ?_
    rw [hF, mul_add, mul_assoc]
    by_cases a : S u <;> by_cases c : T t <;> simp [hg, a, c]
  simp only [PMF.bind_apply]
  refine (split (fun u => (PMF.pure (E u) : PMF β) b) (fun u t => PMF.pure (byVerdict A (E u) M (g u t)) b)
    fun u t => by simp only [N]; cases g u t <;> simp [byVerdict]).trans (Eq.trans ?_ (split (fun _ => (given p S).map E b)
    (fun u t => byVerdict (PMF.pure A) ((given p S).map E) (PMF.pure M) (g u t) b)
    fun u t => by simp only [N]; cases g u t <;> simp [byVerdict]).symm)
  rw [given_mean hS]
theorem excuse_iff (P : Place) (E Q xi : ℤ) (U R : ℕ) :
    floorOn P E Q xi U R = .excuse ↔ P.Phi ≤ U ∧ floorOn P E Q xi P.Phi R = .excuse := by
  simp only [floorOn, lt_irrefl, if_false]
  by_cases h : U < P.Phi
  · rw [if_pos h]; split_ifs <;> simp [not_le.2 h]
  · rw [if_neg h]; simp [not_lt.1 h]
theorem phi_lt : ∀ ℓ ∈ lines, ∀ P ∈ ℓ.places, P.Phi < 2 ^ 64 := by decide +kernel
theorem some_excused {P : Place} (h : P.Phi < 2 ^ 64) : ∃ u : B 8, P.Phi ≤ le u ∧ unif (B 8) u ≠ 0 := by
  refine ⟨fun _ => 255, ?_, (PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _)⟩
  have : le (fun _ => 255 : B 8) = 2 ^ 64 - 1 := by decide +kernel
  omega
theorem late_under {δ : Type} (ξ : PMF δ) (p : PMF α) (r : PMF γ) {S : α → Prop} {T : δ → γ → Prop} (g : δ → α → γ → Verdict)
    (hg : ∀ d u t, g d u t = .excuse ↔ S u ∧ T d t) (hS : ∃ u, S u ∧ p u ≠ 0) (A M : β) (E : α → β) :
    (ξ.bind fun d => p.bind fun u => r.bind fun t => PMF.pure (byVerdict A (E u) M (g d u t))) =
      (ξ.bind fun d => p.bind fun u => r.bind fun t => PMF.pure (g d u t)).bind
        (byVerdict (PMF.pure A) ((given p S).map E) (PMF.pure M)) := by
  simp only [PMF.bind_bind, PMF.pure_bind]
  exact congrArg _ (funext fun d => late p r (g d) (hg d) hS A M E)
theorem verdictLaw_eq (P : Place) (c : Challenge) (N x : Pair) : verdictLaw P c N x = xiLaw.bind fun xi =>
    (unif (B 8)).bind fun U => (unif (B 8)).bind fun R => PMF.pure (floorRule P c N x xi (le U) (le R)) := by
  unfold verdictLaw; rfl
theorem rule_late {P : Place} (h : P.Phi < 2 ^ 64) (c : Challenge) (N x : Pair) (A M : β) (E : B 8 → β) :
    (xiLaw.bind fun xi => (unif (B 8)).bind fun U => (unif (B 8)).bind fun R =>
      PMF.pure (byVerdict A (E U) M (floorRule P c N x xi (le U) (le R)))) =
    (verdictLaw P c N x).bind (byVerdict (PMF.pure A) ((excused P).map E) (PMF.pure M)) := by
  rw [verdictLaw_eq, excused]
  exact late_under xiLaw (unif (B 8)) (unif (B 8)) (S := fun U => P.Phi ≤ le U)
    (T := fun xi R => floorOn P (2 * cross c N x + energy c N + P.lnMZ) (energy c N) xi P.Phi (le R) = .excuse)
    (fun xi U R => floorRule P c N x xi (le U) (le R))
    (fun xi U R => excuse_iff P _ _ xi (le U) (le R)) (some_excused h) A M E
end Rime.Constants
