import Sylvanite.Spec.Lemmas.Math.Projection.Main
import Sylvanite.Spec.Lemmas.Math.Sampler.Bin1
import Sylvanite.Spec.Lemmas.Math.Nizk.Prob
import Sylvanite.Spec.Nizk.Inst
/-!
A projection of the proof system as `R s + y`, the bound `2 ^ -lam` on the chance that it accepts a long vector, and
the soundness of `Front.ofProj`.
-/
namespace Sylvanite.Nizk
open Sampler Math.Projection ENNReal Privacy

variable {q B lam m k : ℕ} [Fact q.Prime] {St : Type}

/-- The affine map of one projection is `R s + y`, with `y` the mask entries of the table. -/
theorem Proj.row {J c : ℕ} (p : Proj q St m k J c) (sid : Fin 2) (st : St) (x : Raw B)
    (W : Fin m → Fin k → ZMod q) (r : Fin J) :
    ∑ i, ∑ c', p.A sid st x r i c' * W i c' + p.b sid st x r
      = ∑ j : Fin c, x.bin q c sid r j * p.s st W j + W (p.mask r).1 (p.mask r).2 := by
  have hW : W = ∑ i, ∑ c', W i c' • (Pi.single i (Pi.single c' 1) : Fin m → Fin k → ZMod q) := by
    ext a b
    simp [Finset.sum_apply, Pi.single_apply, ite_apply]
  have hl : ∀ j, p.lin st W j = ∑ i, ∑ c', p.lin st (Pi.single i (Pi.single c' 1)) j * W i c' := by
    intro j
    conv_lhs => rw [hW]
    simp [map_sum, Finset.sum_apply, mul_comm]
  have hm : ∑ i, ∑ c', (if p.mask r = (i, c') then (1 : ZMod q) else 0) * W i c'
      = W (p.mask r).1 (p.mask r).2 := by
    rw [← Finset.sum_product', Finset.sum_eq_single (p.mask r)] <;> simp +contextual [eq_comm]
  simp only [Proj.A, Proj.b, Proj.s, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, hm, hl,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [add_right_comm]
  congr 2
  rw [Finset.sum_comm (γ := Fin c)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- One projection passes the test on a long vector with probability at most `2 ^ -lam`. -/
theorem Proj.sound {J c B2 : ℕ} (p : Proj q St m k J c) (h : Sound J lam q B2 p.T2)
    (hJ : 4 ∣ J) (hc : 8 ∣ c) (hB : J / 4 * (c / 8) ≤ 17 * B) (sid : Fin 2) (s : Fin c → ZMod q)
    (hs : (B2 : ℤ) ≤ normSq s) (y : Fin J → ZMod q) :
    Pr (U (Raw B)) (fun x => p.zok (fun r => ∑ j : Fin c, x.bin q c sid r j * s j + y r) = true)
      ≤ ((2 : ℝ≥0∞) ^ lam)⁻¹ := by
  set E : Matrix (Fin J) (Fin c) ℤ → Prop :=
    fun R => p.zok (fun r => ∑ j, (R r j : ZMod q) * s j + y r) = true with hE
  have h1 := Pr_U_coord (α := Fin B → Block) sid
    fun x => E ((bin1Matrix J c).run (Hash.flat (extend x))).1
  rw [← Pr_map (U (Fin B → Block)), (reads_bin1Matrix J c).uniform_run_blocks hB,
    dist_bin1Matrix hJ hc, Pr_map] at h1
  simp only [run_bin1Matrix hJ hc] at h1
  refine h1.trans_le ((Pr_mono' _ fun ρ hρ => ?_).trans
    (Sound.projection_pmf (by simpa using h) isBin1_pairDiff s hs y))
  exact ⟨_, fun i => ZMod.coe_valMinAbs _, (of_decide_eq_true hρ).2⟩

variable {J₀ c₀ J₁ c₁ B₀ B₁ : ℕ} (p₀ : Proj q St m k J₀ c₀) (p₁ : Proj q St m k J₁ c₁)

/-- The first projection alone; the key proof uses this form. -/
theorem Front.ofProj_sound_left (h : Math.Projection.Sound J₀ lam q B₀ p₀.T2) (hJ : 4 ∣ J₀)
    (hc : 8 ∣ c₀) (hB : J₀ / 4 * (c₀ / 8) ≤ 17 * B) :
    (Front.ofProj (B := B) p₀ p₁).Sound (fun st W => normSq (p₀.s st W) < B₀)
      ((2 : ℝ≥0∞) ^ lam)⁻¹ := by
  intro st W hW
  refine (Pr_mono' _ fun x hx => ?_).trans (p₀.sound h hJ hc hB 0 _ (not_lt.1 hW)
    fun r => W (p₀.mask r).1 (p₀.mask r).2)
  simp only [Front.ofProj, Front.proj, Fin.addCases_left, Bool.and_eq_true, Proj.row] at hx
  exact hx.1

theorem Front.ofProj_sound_right (h : Math.Projection.Sound J₁ lam q B₁ p₁.T2) (hJ : 4 ∣ J₁)
    (hc : 8 ∣ c₁) (hB : J₁ / 4 * (c₁ / 8) ≤ 17 * B) :
    (Front.ofProj (B := B) p₀ p₁).Sound (fun st W => normSq (p₁.s st W) < B₁)
      ((2 : ℝ≥0∞) ^ lam)⁻¹ := by
  intro st W hW
  refine (Pr_mono' _ fun x hx => ?_).trans (p₁.sound h hJ hc hB 1 _ (not_lt.1 hW)
    fun r => W (p₁.mask r).1 (p₁.mask r).2)
  simp only [Front.ofProj, Front.proj, Fin.addCases_right, Bool.and_eq_true, Proj.row] at hx
  exact hx.2

/-- Both projections, with no union bound. -/
theorem Front.ofProj_sound (h₀ : Math.Projection.Sound J₀ lam q B₀ p₀.T2) (hJ₀ : 4 ∣ J₀)
    (hc₀ : 8 ∣ c₀) (hB₀ : J₀ / 4 * (c₀ / 8) ≤ 17 * B)
    (h₁ : Math.Projection.Sound J₁ lam q B₁ p₁.T2) (hJ₁ : 4 ∣ J₁) (hc₁ : 8 ∣ c₁)
    (hB₁ : J₁ / 4 * (c₁ / 8) ≤ 17 * B) :
    (Front.ofProj (B := B) p₀ p₁).Sound
      (fun st W => normSq (p₀.s st W) < B₀ ∧ normSq (p₁.s st W) < B₁) ((2 : ℝ≥0∞) ^ lam)⁻¹ := by
  intro st W hW
  rcases not_and_or.1 hW with h | h
  · exact Front.ofProj_sound_left p₀ p₁ h₀ hJ₀ hc₀ hB₀ st W h
  · exact Front.ofProj_sound_right p₀ p₁ h₁ hJ₁ hc₁ hB₁ st W h

end Sylvanite.Nizk
