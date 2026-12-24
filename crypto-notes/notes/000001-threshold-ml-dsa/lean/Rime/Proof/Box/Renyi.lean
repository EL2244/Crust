import Common.Hops.Proof.On
import Common.Hops.Proof.RenyiBase
import Common.Tools.Mean
import Common.Tools.Prog
import Rime.Proof.Figures.Defs
import Rime.Proof.Tools.BoxSpec
open Common Common.Hop Common.Hop.Moment Rime.Constants
noncomputable section
namespace Rime.Core
open Classical Function Shared.Games Common
open scoped ENNReal
variable {I Q α β γ σ Z : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {a : ℝ}

abbrev xp (x : ℝ) : ℝ≥0∞ := .ofReal (Real.exp x)
theorem xp_add (x y : ℝ) : xp (x + y) = xp x * xp y := by rw [xp, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
theorem xp_zero : xp 0 = 1 := by simp [xp]
theorem xp_mono {x y : ℝ} (h : x ≤ y) : xp x ≤ xp y := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
theorem xp_le_one {x : ℝ} (h : x ≤ 0) : xp x ≤ 1 := xp_zero ▸ xp_mono h
theorem xp_pow (x : ℝ) (n : ℕ) : xp x ^ n = xp (n * x) := by
  rw [xp, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
theorem xp_rpow (x y : ℝ) : xp x ^ y = xp (x * y) := by rw [xp, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
theorem ofReal_le_xp (x : ℝ) : ENNReal.ofReal (1 + x) ≤ xp x := ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp x])
theorem fig_moment (p q : PMF β) : Constants.moment a p q = Hop.moment a p q 1 := by simp [Constants.moment, Hop.moment]
theorem moment_of_le (ha : 1 < a) {P P' : PMF β} {e : ℝ} (he : 1 ≤ e) (h : ∀ b, P b ≤ .ofReal e * P' b) (w : β → ℝ≥0∞) :
    Hop.moment a P P' w ≤ xp (a * Real.log e) * Common.avg P' w := by
  rw [← moment_self ha, Hop.moment, Hop.moment, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  have : P b ^ a ≤ xp (a * Real.log e) * P' b ^ a := by
    refine (ENNReal.rpow_le_rpow (h b) (by linarith)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_comm a, ← xp_rpow, xp, Real.exp_log (by linarith)]
  calc _ ≤ xp (a * Real.log e) * P' b ^ a * P' b ^ (1 - a) * w b := by gcongr
    _ = _ := by ring
theorem avg_le_moment (ha : 1 < a) (P P' : PMF β) {c : ℝ≥0∞} (hc : c ≠ ⊤) (hm : Hop.moment a P P' 1 ≤ c) (φ Y : β → ℝ≥0∞)
    (l : ∀ r ∈ P'.support, φ r ≤ Y r ^ (1 - a⁻¹)) : Common.avg P φ ≤ c ^ a⁻¹ * Common.avg P' Y ^ (1 - a⁻¹) := by
  have a0 : 0 < a := by linarith
  have i1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  simp only [Hop.moment, Pi.one_apply, mul_one] at hm
  refine le_trans (ENNReal.tsum_le_tsum fun r => ?_) ((holder (fun r => P r ^ a * P' r ^ (1 - a)) (fun r => P' r * Y r)
    (inv_pos.2 a0) i1).trans (mul_le_mul_left (ENNReal.rpow_le_rpow hm (by positivity)) _))
  rcases root_term ha (P r) (P'.apply_ne_top r) with e | ⟨-, e⟩
  · by_cases z : P' r = 0
    · rw [z, ENNReal.zero_rpow_of_pos (y := 1 - a⁻¹) (by linarith), mul_zero, nonpos_iff_eq_zero] at e
      simp [e]
    · rw [ENNReal.mul_rpow_of_nonneg (P' r) _ (by linarith), ← mul_assoc]; exact mul_le_mul' e (l r z)
  · exact absurd (top_le_iff.1 (e ▸ (ENNReal.le_tsum (f := fun r => P r ^ a * P' r ^ (1 - a)) r).trans hm)) hc

variable (ν)
def Lands (P : β → Prop) (p : Prog Z V β) : Prop := ∀ T, ∀ r ∈ (lazyT ν p T).support, P r.1
def Mom (a : ℝ) (p p' : Prog Z V β) (w : β → ℝ≥0∞) (c : ℝ≥0∞) : Prop :=
  ∀ T, Hop.moment a (lazyT ν p T) (lazyT ν p' T) (fun r => w r.1) ≤ c
variable {ν}
theorem lazyT_sample (P : PMF β) (T : Tab V) : lazyT ν (sample P) T = P.map (·, T) := rfl
theorem Lands.pure {P : β → Prop} {b : β} (h : P b) : Lands ν P (Pure.pure b) := fun _ r hr => by
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
theorem Lands.bind {P : β → Prop} {P' : γ → Prop} {p : Prog Z V β} {f : β → Prog Z V γ} (h : Lands ν P p)
    (h' : ∀ b, P b → Lands ν P' (f b)) : Lands ν P' (p >>= f) := fun T r hr => by
  rw [lazyT_bind] at hr
  obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
  exact h' _ (h T y hy) _ r hb
theorem Lands.map {P' : γ → Prop} {p : Prog Z V β} {f : β → γ} (h : Lands ν (fun b => P' (f b)) p) : Lands ν P' (f <$> p) :=
  fun T r hr => by
    rw [lazyT_map] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact h T y hy
theorem Lands.sample {P : β → Prop} {p : PMF β} (h : ∀ b ∈ p.support, P b) : Lands ν P (Common.sample p) := fun T r hr => by
  rw [lazyT_sample] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact h y hy
theorem Lands.all {P : β → Prop} (p : Prog Z V β) (h : ∀ b, P b) : Lands ν P p := fun _ r _ => h r.1
theorem Lands.mono {P P' : β → Prop} {p : Prog Z V β} (h : Lands ν P p) (l : ∀ b, P b → P' b) : Lands ν P' p :=
  fun T r hr => l _ (h T r hr)
variable {w : β → ℝ≥0∞} {c : ℝ≥0∞}
theorem Mom.same (ha : 1 < a) {p : Prog Z V β} (h : Lands ν (w · ≤ c) p) : Mom ν a p p w c := fun T => by
  rw [moment_self ha]; exact (avg_le_avg fun r hr => h T r hr).trans (avg_const ..).le
theorem Mom.bind (ha : 1 < a) {p p' : Prog Z V γ} {k k' : γ → Prog Z V β} {u : γ → ℝ≥0∞} (h : Mom ν a p p' u c)
    (h' : ∀ b, Mom ν a (k b) (k' b) w (u b)) : Mom ν a (p >>= k) (p' >>= k') w c := fun T => by
  rw [lazyT_bind, lazyT_bind]
  exact (moment_bind ha _ _ _ _ _).trans ((moment_mono a _ _ (w' := fun r : γ × Tab V => u r.1) fun r => h' r.1 r.2).trans (h T))
theorem Mom.map (ha : 1 < a) {p p' : Prog Z V γ} {f : γ → β} (h : Mom ν a p p' (fun b => w (f b)) c) :
    Mom ν a (f <$> p) (f <$> p') w c := fun T => by
  rw [lazyT_map, lazyT_map]; exact (moment_map ha ..).trans (h T)
theorem Mom.sample (ha : 1 < a) {P P' : PMF β} (h : Hop.moment a P P' w ≤ c) : Mom ν a (Common.sample P) (Common.sample P') w c := fun T => by
  rw [lazyT_sample, lazyT_sample]; exact (moment_map ha ..).trans h
theorem Mom.mono {p p' : Prog Z V β} {w' : β → ℝ≥0∞} {c' : ℝ≥0∞} (h : Mom ν a p p' w c) (l : ∀ b, w' b ≤ w b) (l' : c ≤ c') :
    Mom ν a p p' w' c' := fun T => (moment_mono a _ _ fun r : β × Tab V => l r.1).trans ((h T).trans l')
theorem moment_xp {P P' : PMF β} {x y : ℝ} (h : Hop.moment a P P' 1 ≤ xp x) (l : x + y ≤ 0) :
    Hop.moment a P P' (fun _ => xp y) ≤ 1 := by
  rw [moment_const]; exact (mul_le_mul_left h _).trans (xp_add x y ▸ xp_le_one l)

def lawOn (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (x : Q) (s : σ × Tab V) : PMF (R x × σ × Tab V) :=
  (lazyT ν (h x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
theorem on_val (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) :
    ENNReal.ofReal ((Game.on ν f h l).chance A) = Common.avg (lazyT ν f fun _ => none) fun y =>
      val (lawOn ν h) (fun b s => lazy ν (l b s.1) s.2 true) (A y.1.1) (y.1.2, y.2) := by
  rw [chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), play, lazy_bind, bind_true]
  exact congrArg _ (funext fun y => lazy_run ..)
theorem renyi_on (T : Tools) (ha : 1 < a) {f f' : Prog Z V (I × σ)} {h h' : (x : Q) → σ → Prog Z V (R x × σ)}
    (l : α → σ → Prog Z V Bool) (F : σ → ℝ) (Inv : σ → Prop) (Λ₀ Λ : ℝ) (first : Mom ν a f f' 1 (xp Λ₀))
    (start : Lands ν (fun y => Inv y.2 ∧ 0 ≤ F y.2) f') (keep : ∀ x s, Inv s → Lands ν (fun r => Inv r.2) (h' x s))
    (step : ∀ x s, Inv s → Mom ν a (h x s) (h' x s) (fun r => xp (F s - F r.2)) 1) (cap : ∀ t, Inv t → F t ≤ Λ)
    (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ Real.exp ((Λ₀ + Λ) / a) * (Game.on ν f' h' l).chance A ^ (1 - 1 / a) := by
  have a0 : 0 < a := by linarith
  have i1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have a1 : a - 1 ≠ 0 := by linarith
  have n := chance_nonneg (Game.on ν f' h' l) A
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_rpow_of_nonneg n (by rw [one_div]; linarith), on_val, on_val]
  refine (avg_le_moment ha _ _ ENNReal.ofReal_ne_top (first _) _
    (fun y => xp (Λ / (a - 1)) * val (lawOn ν h') (fun b s => lazy ν (l b s.1) s.2 true) (A y.1.1) (y.1.2, y.2))
    fun y hy => ?_).trans (le_of_eq ?_)
  · obtain ⟨i, z⟩ := start _ y hy
    have := ((T.renyi a ha).2.2.2.2 Q α (σ × Tab V) R (lawOn ν h) (lawOn ν h') (fun s => F s.1)
      (fun s => Inv s.1) (fun x s i r hr => ?_) (fun x s i => (moment_map ha ..).trans (step x _ i _))
      (fun b s => lazy ν (l b s.1) s.2 true) (A y.1.1) (y.1.2, y.2)
      (fun _ _ => PMF.coe_le_one _ _) i).2 Λ fun t i => by linarith [cap _ i]
    · rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), xp_rpow, show Λ / (a - 1) * (1 - a⁻¹) = Λ / a by field_simp]
      simpa only [one_div] using this
    · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact keep x _ i _ u hu
  · rw [avg_eq_mean, mean_mul, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), xp_rpow, xp_rpow, ← mul_assoc,
      ← xp_add, show Λ₀ * a⁻¹ + Λ / (a - 1) * (1 - a⁻¹) = (Λ₀ + Λ) / a by field_simp, one_div]
    rfl
end Rime.Core
