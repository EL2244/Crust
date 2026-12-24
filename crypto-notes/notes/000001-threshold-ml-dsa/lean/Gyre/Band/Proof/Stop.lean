import Gyre.Band.Proof.StopRun
import Gyre.Band.Proof.WaveBound
/-! # A test of the view alone -/
noncomputable section
namespace Gyre.Band
open Classical Common.Regularity Common.Regularity.Windows
open Finset hiding image
open Common hiding law
open scoped BigOperators

/-- A density less 1 against a test, split by an event. -/
theorem split_tail {Ω : Type} [Fintype Ω] [Nonempty Ω] (R D : Ω → ℝ) (p : Ω → Prop) [DecidablePred p] (R0 : ∀ o, 0 ≤ R o)
    (R1 : 𝔼 o, R o = 1) (hD : ∀ o, |D o| ≤ 1) :
    |𝔼 o, (R o - 1) * D o| ≤ |𝔼 o, (R o - 1) * if p o then D o else 0| + |𝔼 o, (R o - 1) * if p o then 1 else 0| +
      2 * 𝔼 o, (if p o then 0 else 1 : ℝ) := by
  have e1 : 𝔼 o, (R o - 1) * D o = (𝔼 o, (R o - 1) * if p o then D o else 0) + 𝔼 o, (R o - 1) * if p o then 0 else D o := by
    rw [← expect_add_distrib]
    exact expect_congr rfl fun o _ => by split_ifs <;> ring
  have e2 : 𝔼 o, (R o + 1) * (if p o then 0 else 1 : ℝ) =
      (𝔼 o, R o) - 1 - (𝔼 o, (R o - 1) * if p o then 1 else 0) + 2 * 𝔼 o, (if p o then 0 else 1 : ℝ) := by
    rw [mul_expect, ← Fintype.expect_const (ι := Ω) (1 : ℝ), ← expect_sub_distrib, ← expect_sub_distrib,
      ← expect_add_distrib]
    exact expect_congr rfl fun o _ => by rw [Fintype.expect_const]; split_ifs <;> ring
  have b (o : Ω) : |(R o - 1) * if p o then 0 else D o| ≤ (R o + 1) * (if p o then 0 else 1 : ℝ) := by
    have := R0 o
    split_ifs
    · simp
    · rw [abs_mul, mul_one]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hD o)).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  have h1 := expect_le_expect (s := univ) fun o _ => (le_abs_self _).trans (b o)
  have h2 := expect_le_expect (s := univ) fun o _ => (neg_le_abs _).trans (b o)
  rw [expect_neg_distrib] at h2
  rw [e2, R1] at h1 h2
  rw [e1]
  have := neg_abs_le (𝔼 o, (R o - 1) * if p o then (1 : ℝ) else 0)
  refine (abs_add_le _ _).trans ?_
  have := abs_le.2 (And.intro (neg_le.1 h2) h1)
  linarith

/-- The density of `w = A y` against a uniform `w`. -/
def density (A : Mat) (y : Vec 5 Fq) (w : Vec 6 Fq) : ℝ := if A.app y = w then (q : ℝ) ^ 1536 else 0
theorem density_nonneg (A : Mat) (y : Vec 5 Fq) (w : Vec 6 Fq) : 0 ≤ density A y w := by
  unfold density; split_ifs; exacts [pow_nonneg (Nat.cast_nonneg _) _, le_rfl]
theorem wave_erase (h : WaveAll) (A : Mat) (y : Vec 5 Fq) (w : Vec 6 Fq) :
    wave A (univ.erase 0) y w = ((density A y w - 1 : ℝ) : ℂ) := by
  have e : wave A univ y w = 1 + wave A (univ.erase 0) y w := by
    rw [wave, ← add_sum_erase _ _ (mem_univ (0 : Vec 6 Fq)), wave]
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, AddChar.map_zero_eq_one]
  rw [Complex.ofReal_sub, Complex.ofReal_one, eq_sub_iff_add_eq', ← e, h, density]
  split_ifs
  · rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  · exact Complex.ofReal_zero.symm
theorem expect_point {α : Type} [Fintype α] [Nonempty α] (a : α) {c : ℝ} (hc : c = Fintype.card α) [∀ u, Decidable (a = u)] :
    𝔼 u, (if a = u then c else 0) = 1 := by
  have : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [expect_eq_sum_div_card, card_univ, div_eq_one_iff_eq this, ← hc]
  convert (sum_ite_eq univ a fun _ => c).trans (if_pos (mem_univ a))
theorem card_power {n : ℕ} : (q : ℝ) ^ n = Fintype.card (Fin n → Fq) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
theorem expect_density (A : Mat) (y : Vec 5 Fq) : 𝔼 u, density A y u = 1 := by
  unfold density
  generalize A.app y = a
  exact expect_point a (card_power (n := 6 * 256))

namespace Run
variable {Z V : Type} [Fintype Z] [Fintype V] (r : Run Z V) (A : Mat)
/-- The density at a point of the run. -/
def dens (o : Z × V × Masks) : ℝ := density A (fun i => r.y o.1 o.2.1 i (o.2.2.1 i)) fun k => r.w o.1 o.2.1 k (o.2.2.2 k)
theorem gap_eq (h : WaveAll) (D : Z → V → Masks → ℝ) :
    r.gap A (univ.erase 0) D = |𝔼 o : Z × V × Masks, (r.dens A o - 1) * D o.1 o.2.1 o.2.2| := by
  rw [gap, expect_pair, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_expect]
  refine congrArg _ (expect_congr rfl fun z _ => ?_)
  rw [expect_pair, Complex.ofReal_expect]
  refine expect_congr rfl fun v _ => ?_
  rw [Complex.ofReal_expect]
  exact expect_congr rfl fun m _ => by rw [wave_erase h, Complex.ofReal_mul]; rfl
theorem expect_dens [Nonempty Z] [Nonempty V] : 𝔼 o, r.dens A o = 1 := by
  rw [expect_pair, ← Fintype.expect_const (ι := Z) (1 : ℝ)]
  refine expect_congr rfl fun z _ => ?_
  have f := r.flat z fun y w _ => (density A y w : ℝ)
  simp only [← Complex.ofReal_expect, expect_density, Fintype.expect_const] at f
  rw [expect_pair]
  exact Complex.ofReal_injective f
end Run

theorem expect_middle {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α] [Nonempty γ] (F : β → ℝ) :
    𝔼 o : α × β × γ, F o.2.1 = 𝔼 b, F b := by
  rw [expect_snd fun o : β × γ => F o.1, expect_pair]
  simp only [Fintype.expect_const]
theorem expect_via {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (e : α × β ≃ γ) (F : γ → ℂ) :
    𝔼 v, F v = 𝔼 a, 𝔼 b, F (e (a, b)) :=
  (Fintype.expect_equiv e (fun o => F (e o)) F fun _ => rfl).symm.trans (expect_pair _)

/-- The view from the values that do not read the challenge. -/
def unshift (P : Vec 6 (ZMod 16) → Vec 5 Fq) (Q : Vec 6 (ZMod 16) → Vec 6 Fq) : Vec 5 Fq × Low ≃ Online.View where
  toFun o := (o.2.1, o.1 + P o.2.1, o.2.2 - Q o.2.1)
  invFun v := (v.2.1 - P v.1, v.1, v.2.2 + Q v.1)
  left_inv o := by simp only [add_sub_cancel_right, sub_add_cancel]
  right_inv v := by simp only [add_sub_cancel_right, sub_add_cancel]

theorem excess_unshift (A : Mat) (s : Pair) (c : Fin 256 → ℤ) (d : Vec 6 Fq) (z : Vec 5 Fq) (v : Low) (m : Masks) :
    excess A s c d (v.1, z + 8 • scale c (modq s.1), v.2 - 16 • scale c (modq s.2)) m = wave A (univ.erase 0)
      (fun i => fall (z i) (m.1 i)) fun k => commitOf (d k) (v.1 k) (v.2 k - 16 * ((m.2 k).val : Fq)) := by
  unfold excess fall
  generalize (8 • scale c (modq s.1) : Vec 5 Fq) = P
  generalize (16 • scale c (modq s.2) : Vec 6 Fq) = Q
  have e1 (a b c : Fq) : a + b - c - b = a - c := by ring
  have e2 (a b c : Fq) : a - b - c + b = a - c := by ring
  simp only [Pi.add_apply, Pi.sub_apply, e1, e2]

theorem stopped (hs : StopBound) (hw : WaveAll) : Stopped := by
  refine ⟨meanSquare, spread_meanSquare, fun A s c d D hD => ?_⟩
  let e := unshift (fun w1 => 8 • scale (c w1) (modq s.1)) fun w1 => 16 • scale (c w1) (modq s.2)
  let r := stopRun d
  have move : ‖𝔼 v : Online.View, 𝔼 m : Masks, excess A s (c v.1) d v m * D v‖ =
      r.gap A (univ.erase 0) fun z v _ => D (e (z, v)) := by
    rw [expect_via e, Run.gap]
    refine congrArg _ (expect_congr rfl fun z _ => expect_congr rfl fun v _ => expect_congr rfl fun m _ => ?_)
    exact congrArg (fun x : ℂ => x * (D (e (z, v)) : ℝ)) (excess_unshift A s (c v.1) d z v m)
  have small (F : Vec 5 Fq → Low → ℝ) (hF : ∀ z v, |F z v| ≤ 1) :
      r.gap A (univ.erase 0) (fun z v _ => if #(crossed d v.2) ≤ 145 then F z v else 0) ≤ stopGap meanSquare A :=
    hs _ _ r A _ meanSquare ⟨fun z v _ => by dsimp only; split_ifs; exacts [hF z v, by simp], fun _ _ _ _ _ _ => rfl⟩ (stop_mixes d)
      (fun _ _ => rfl) (stop_squares d) fun z v _ h => by_contra fun n => h (if_neg n)
  have s1 := small (fun z v => D (e (z, v))) fun z v => hD _
  have s2 := small (fun _ _ => 1) fun _ _ => abs_one.le
  have tail : 𝔼 o : Vec 5 Fq × Low × Masks, (if #(crossed d o.2.1.2) ≤ 145 then 0 else 1 : ℝ) ≤ 1 / 2 ^ 208 := by
    exact (expect_middle fun v : Low => (if #(crossed d v.2) ≤ 145 then 0 else 1 : ℝ)).trans_le (stop_tail d)
  have main := split_tail (r.dens A) (fun o => D (e (o.1, o.2.1))) (fun o => #(crossed d o.2.1.2) ≤ 145)
    (fun _ => density_nonneg _ _ _) (r.expect_dens A) fun _ => hD _
  rw [r.gap_eq A hw] at s1 s2
  rw [move, r.gap_eq A hw, div_eq_mul_one_div 2]
  exact main.trans (by linarith)
theorem stoppedHolds : Stopped := stopped stopBound waveAll
end Gyre.Band
