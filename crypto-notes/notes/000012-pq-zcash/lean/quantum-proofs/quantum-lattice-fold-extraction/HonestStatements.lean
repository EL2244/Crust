import LatticeStatements
import LatticeFold.BlindRuns
/-! The hypotheses of extraction_four and of views_four hold together for the honest prover of the lattice protocol, under a uniform key. -/
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets Run

/-- The ring of the smaller set, eight columns and 3³² challenges. -/
abbrev small (Dg : Type) [Fintype Dg] : Sets := latSets (Rp := Neg (ZMod p₀) (2 ^ 5)) 8 35 9 (Fin 32 → Fin 3) Dg
variable {Dg : Type} [Fintype Dg] (H : (Option (Fin 8) → Fin 35 ⊕ Fin 9 → Neg (ZMod p₀) (2 ^ 5)) → Dg)
  (e : Fin 8 → Fin 35 ⊕ Fin 9 → Fin (2 * 2 ^ 5) → Bool)
/-- No mask, and columns that vanish on the first block and have the digits e after it. Each such column can be read off
its commitment. -/
def digitCols : Option (Fin 8) → Idx 471 35 9 → Neg (ZMod p₀) (2 ^ 5) :=
  ring₀.cols fun i => Sum.elim (fun _ _ => false) (e i)
/-- The honest prover at the smaller set, tuned for b = 2⁻²⁰ and one query. The two claims are that the first two
coordinates vanish. -/
def honestRun (κ : Keys (small Dg) Unit 471 35 9) :=
  latRun lowSeeds 8929000 H (fun b => LinearMap.proj (.inl (if b then 1 else 0))) κ.2 (digitCols e)
    (1 / 2 ^ 20 / (256 * 40)) (1 / 2 ^ 20 / 768)
    ((8 * (1 / 2 ^ 20 / (2560 * 8) / 40)) ^ 2) (1 / 2 ^ 20 / (2560 * 8))

/-- All hypotheses of extraction_four, with a = 40 and b = 2⁻²⁰. The prover is always accepted. -/
theorem honest_four : Law (keyw (𝕊 := small Dg) (m := 471) (n := 35) (t := 9) fun _ : Unit => 1) ∧
    Tuned (honestRun H e) 1 (1 / 2 ^ 20 / (256 * 40)) (1 / 2 ^ 20 / 768) (1 / 2 ^ 20 / (2560 * (8 : ℕ))) ∧
    (1 / Fintype.card (Fin 32 → Fin 3) / Fintype.card Unit : ℝ) ≤ 1 / 2 ^ 20 / (2560 * (8 : ℕ) * 40) ∧
    16 * (16 * Real.log (2 * √(768 / (1 / 2 ^ 20))) * √(40 / (1 / 2 ^ 20)) + 2) ^ 2
      * ∑ _ : Fin 3, (1 / Fintype.card (Fin 32 → Fin 3) : ℝ) ≤ 1 ∧
    Hard (keyw fun _ => 1) (honestRun H e) (1 / 2 ^ 20 / 2 ^ 12) (1 / 2 ^ 20 / 2 ^ 10) (1 / 2 ^ 20 / 2 ^ 15) (1 / 2 ^ 20 / 2 ^ 9)
      (√(1 / 2 ^ 20) / 8) ∧
    (∀ κ, (honestRun H e κ).w0 = 1) ∧ mean (keyw fun _ => 1) (fun κ => (honestRun H e κ).fail) ≤ 0.88 * (1 / 2 ^ 20) := by
  have l : Law (keyw (𝕊 := small Dg) (m := 471) (n := 35) (t := 9) fun _ : Unit => 1) :=
    ⟨fun κ => mul_nonneg zero_le_one (flat_nn _), by
      simp only [keyw, Fintype.sum_prod_type, Fintype.sum_unique, one_mul, flat_one]⟩
  have t : Tuned (honestRun H e) 1 (1 / 2 ^ 20 / (256 * 40)) (1 / 2 ^ 20 / 768) (1 / 2 ^ 20 / (2560 * (8 : ℕ))) :=
    fun _ => ⟨rfl, rfl, rfl, by show (_ : ℝ) ^ 2 = (8 * Fintype.card Unit * (_ / (4 * _ * (_ + ((3 : ℕ) + 1))))) ^ 2; norm_num,
      by show (1 / 2 ^ 20 / (2560 * 8) : ℝ) = _; norm_num⟩
  have hμ : (1 / Fintype.card (Fin 32 → Fin 3) / Fintype.card Unit : ℝ) ≤ 1 / 2 ^ 20 / (2560 * (8 : ℕ) * 40) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_unit]; norm_num
  have hε : 16 * (16 * Real.log (2 * √(768 / (1 / 2 ^ 20))) * √(40 / (1 / 2 ^ 20)) + 2) ^ 2
      * ∑ _ : Fin 3, (1 / Fintype.card (Fin 32 → Fin 3) : ℝ) ≤ 1 := by
    have s : √(768 / (1 / 2 ^ 20)) ≤ 2 ^ 15 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have s' : 1 ≤ √(768 / (1 / 2 ^ 20)) := Real.one_le_sqrt.2 (by norm_num)
    have l : Real.log (2 * √(768 / (1 / 2 ^ 20))) ≤ 12 :=
      (Real.log_le_log (y := 2 ^ 16) (by positivity) (by linarith)).trans (by
        rw [Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9])
    have l0 : 0 ≤ Real.log (2 * √(768 / (1 / 2 ^ 20))) := Real.log_nonneg (by linarith)
    have u : √(40 / (1 / 2 ^ 20)) ≤ 7 * 2 ^ 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    calc _ ≤ 16 * (16 * 12 * (7 * 2 ^ 10) + 2) ^ 2 * ∑ _ : Fin 3, (1 / Fintype.card (Fin 32 → Fin 3) : ℝ) := by gcongr
      _ ≤ 1 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  have k := fun κ : Keys (small Dg) Unit 471 35 9 =>
    lattice_honest (β := 8929000) lowSeeds H (fun b => LinearMap.proj (.inl (if b then 1 else 0))) κ.2
      (fun i => Sum.elim (fun _ _ => false) (e i)) (fun b i => by cases i <;> simp [Cyc.cols, Cyc.bits]) (by norm_num)
      (1 / 2 ^ 20 / (256 * 40)) (1 / 2 ^ 20 / 768) ((8 * (1 / 2 ^ 20 / (2560 * 8) / 40)) ^ 2) (1 / 2 ^ 20 / (2560 * 8))
  have h : Hard (keyw fun _ => 1) (honestRun H e) (1 / 2 ^ 20 / 2 ^ 12) (1 / 2 ^ 20 / 2 ^ 10) (1 / 2 ^ 20 / 2 ^ 15)
      (1 / 2 ^ 20 / 2 ^ 9) (√(1 / 2 ^ 20) / 8) :=
    own_core _ _ (fun _ => Submodule.span _ (Set.range fun i => digitCols e (some i))) (fun _ _ _ _ _ _ _ => rfl)
      (fun κ => (k κ).2.2.2.1) (fun κ => (k κ).2.2.2.2 (.inr fun _ _ _ => rfl))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity)
  exact ⟨l, t, hμ, hε, h, fun κ => (k κ).2.1, extraction_four l.w0 l.w1 rfl ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (by norm_num) t hμ hε h⟩

/-- All hypotheses of views_four for the same runs, with b = 2⁻²⁰ and e = 2⁻⁴⁰. Every reduction has the advantage 0. -/
theorem honest_lattice :
    Lattice (𝕊 := small Dg) ring₀ (honestRun H e) 0 smaller.τ smaller.β (rep ring₀ 88 8929000) ∧
    Law (fun _ : Unit => 1) ∧ (5 : ℝ) ≤ (8 : ℕ) * (2 : ℕ) ∧ ring₀.Short smaller.lam ∧ (∀ κ, (honestRun H e κ).𝒜.q = 1 ∧ (honestRun H e κ).Sane) ∧
    Blind (𝕊 := small Dg) ring₀ (fun _ => 1) (honestRun H e) 1 0 smaller.τ smaller.β (rep ring₀ 88 8929000) binomial smaller.ϱ1 ∧
    ((8 : ℕ) * (2 : ℕ) * (1 / (p₀ ^ 2 ^ 5 : ℕ)) : ℝ) ≤ 1 / 2 ^ 20 / 2 ^ 12 ∧
    (9 : ℕ) * (1 / 2 ^ 40) + Real.exp (-smaller.u) + smaller.δ / 2 ≤ 1 / 2 ^ 20 / (256 * (((8 : ℕ) : ℝ) * (2 : ℕ)) ^ 2) := by
  have l : Lattice (𝕊 := small Dg) ring₀ (honestRun H e) 0 smaller.τ smaller.β (rep ring₀ 88 8929000) :=
    lattice_protocol (β := 8929000) lowSeeds H (fun b => LinearMap.proj (.inl (if b then 1 else 0))) _ fun _ => by
      rw [honestRun, latRun]
  have k := lat_plan (β := 8929000) lowSeeds H (fun b => LinearMap.proj (.inl (if b then 1 else 0))) (digitCols e)
    (fun i j => by cases i <;> simp [digitCols, Cyc.cols, Cyc.bits]) (1 / 2 ^ 20 / (256 * 40)) (1 / 2 ^ 20 / 768)
    ((8 * (1 / 2 ^ 20 / (2560 * 8) / 40)) ^ 2) (1 / 2 ^ 20 / (2560 * 8))
  refine ⟨l, ⟨fun _ => zero_le_one, by simp⟩, by norm_num, ring₀_short, fun κ => ⟨rfl, ?_⟩,
    blind_core binomial l () (fun _ => k.2) (fun κ => k.1 κ.2) _, ?_, ?_⟩
  · exact (honest_four H e).2.1.sane (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) κ
  · have : ((2 ^ 36 : ℕ) : ℝ) ≤ (p₀ ^ 2 ^ 5 : ℕ) := Nat.cast_le.2 (by decide +kernel)
    linarith [one_div_le_one_div_of_le (by norm_num) this, show 1 / ((2 ^ 36 : ℕ) : ℝ) = 1 / 2 ^ 36 by norm_num,
      show ((8 : ℕ) : ℝ) * (2 : ℕ) * (1 / (p₀ ^ 2 ^ 5 : ℕ)) = 16 * (1 / (p₀ ^ 2 ^ 5 : ℕ)) by congr 1; norm_num]
  · have := smaller_δ
    rw [show Real.exp (-smaller.u) = _ from exp_u]; push_cast; linarith
/-- The theorem applies. -/
example : √(mean (keyw fun _ => 1) fun κ => (honestRun H e κ).viewStop viewOf)
    ≤ √(mean (keyw fun _ => 1) (fun κ => (honestRun H e κ).viewStop fun _ => ()) + 1 / 2 ^ 20 / 2 ^ 9) + √(1 / 2 ^ 20) / 8 := by
  obtain ⟨a, b, c, d, f, ⟨⟨ψ, u⟩, g⟩, h, i⟩ := honest_lattice H e
  exact (views_four binomial smaller a d b (fun κ => (f κ).1) (fun κ => (f κ).2) u (e := 1 / 2 ^ 40) (by positivity) (by positivity)
    (fun i j _ s x r => (g ψ i j s x r).trans_le (by positivity)) c h i).1
end LatticeFold
