import QuantumEngine.KeyBoundsModel
/-! key_amp_try_scalar, key_grover_search, key_finder_bound and key_finder_fixed. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding QueryEngine
noncomputable section
namespace EngineResults
open Classical

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
/-- For one try, with the small-angle bound for Amp; σ = ‖κ†s‖². -/
theorem key_amp_try_scalar {s : F} {κ : E →ₗ[ℂ] F} (hs : ‖s‖ = 1) (hκ : PIso κ) {m : ℕ} (hm : 0 < m) :
    (∀ c a : ℝ, 0 < c → a = (4 * m ^ 2 - 1) / (3 * c) → a ≤ 1 / 4 →
      a * (1 - 1.1 * a) * min 1 (c * ‖κ† s‖ ^ 2) ≤ (ampP s κ m 1).wt 1 ∧ (ampP s κ m 1).wt 1 ≤ a * (c * ‖κ† s‖ ^ 2)) ∧
    (2 * ‖κ† s‖ ^ 2 * m ^ 2 ≤ 1 → 0.4 * m ^ 2 * ‖κ† s‖ ^ 2 ≤ (ampP s κ m 1).wt 1) := by
  have e := ampP_ex hs hκ hm (fun x => ‖x‖ ^ 2) (fun a x => by rw [norm_smul, mul_pow]) 1 1
  rw [norm_one, one_pow, one_mul, gain, gain, mul_zero, add_zero] at e
  rw [Prog.wt, e]
  exact ⟨fun c a c0 h a1 => amp_try_scalar hm (sq_nonneg _) (good_le hs hκ) c0 (by rw [h]; field_simp) a1,
    g1_small hm (sq_nonneg _) (good_le hs hκ)⟩
/-- Seek with j = ⌈(π/4)√N⌉ turns leaves a unit vector, on (k, 1) if k is the only key.  Seek' with 2m² ≥ N
finds a string of a nonempty set with chance at least 1/4. -/
theorem key_grover_search {Ky : Type} [Fintype Ky] [Nonempty Ky] (key : Ky → Prop) :
    tq Ky ⌈Real.pi / 4 * √(Fintype.card Ky)⌉₊ ^ 2 ≤ 1 ∧
    (∀ j, tq Ky j ^ 2 ≤ 1 → ‖dec key j‖ ^ 2 = 1 ∧ ∀ k, (∀ k', key k' ↔ k' = k) → ∀ a, dec key j a ≠ 0 → a = (k, true)) ∧
    ∀ m : ℕ, (Fintype.card Ky : ℝ) ≤ 2 * m ^ 2 → (∃ k, key k) → 1 / 4 ≤ (sec key m).pr key 1 :=
  ⟨tq_ex, fun _ hj => ⟨dec_unit hj key, fun _ h => dec_exact hj h⟩, fun _ hm ex => by simpa using sec_pr ex hm 1⟩

variable {σ : Sig} {Key Ky : Type} [Fintype Key] [Fintype Ky] [Nonempty Ky] {π : Key → ℝ} {I : Key → Inst σ}
  {D : ∀ k, KeyD (I k).M Ky} {Φ : FPar} {n lb j m m' r t : ℕ} {cm : ℕ → ℝ} (o : ∀ k, (I k).Ok cm Φ r n t lb 0)
  (n0 : 0 < n) (hj : tq Ky j ^ 2 ≤ 1) (hm : 0 < m)
include o n0 hj hm
/-- The games are collapsing games for h and the finder is a program. -/
theorem key_programs (hm' : 0 < m') (k : Key) :
    (grid Φ.J lb (((I k).engK Φ).game (((I k).engK Φ).priorK ((I k).keys (D k)) n j m))).Valid (I k).M.h ∧
    ∀ c, (((I k).engK Φ).findK ((I k).keys (D k)) n j m m').wt c ≤ ‖c‖ ^ 2 :=
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  ⟨grid_valid (Eng.game_valid (o k).engK (Eng.priorK_le (M := (I k).engK Φ) _ hj n1 (o k).wt hm)),
    Eng.findK_wt (M := (I k).engK Φ) _ hj n1 (o k).wt hm (o k).engK hm'⟩
variable (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {B Cd Ch Cf X : ℝ} (f1 : ∀ k, (I k).P.F1 (I k).φ ≤ B)
  (a : AdvIn π I cm r n Cd Ch) (nv : ∀ k u, (I k).M.valid u = ∅) (w : ∀ k, (I k).WK (D k))
  (hm' : (Fintype.card Ky : ℝ) ≤ 2 * m' ^ 2) (c : AdvK π I D Φ n lb j m m' Cf X)
include π0 π1 f1 a nv w hm' c
/-- B bounds the term of f1_bound_free; X bounds the chance that the finder has a collision or two keys of one label. -/
theorem key_finder_bound {α : ℝ} (e : α = (4 * m ^ 2 - 1) / (3 * n)) (a1 : α ≤ 1 / 4) :
    (1 - Φ.ζ) * (1 - 1.1 * α) * ∑ k, π k * (I k).p ((I k).ΘK (D k))
      ≤ B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch) + (Φ.J / 2 * (lb * Cf) + 4 * X) / α :=
  key_mean_signed o π0 π1 n0 f1 a nv w hj hm hm' c e a1
/-- With no key; it bounds b ≥ p. -/
theorem key_finder_fixed [Unique Key] {ω0 : ℝ} (hω : n ≤ 2 * ω0 * m ^ 2)
    (c0 : 0 < 1 - Φ.ζ - 4 * (Φ.J / 2 * (lb * Cf) + 4 * X)) :
    (I default).b ((I default).ΘK (D default))
      ≤ max ω0 ((B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch)) / (1 - Φ.ζ - 4 * (Φ.J / 2 * (lb * Cf) + 4 * X))) :=
  key_mean_nokey o π0 π1 n0 f1 a nv w hj hm hm' c hω c0

end EngineResults
