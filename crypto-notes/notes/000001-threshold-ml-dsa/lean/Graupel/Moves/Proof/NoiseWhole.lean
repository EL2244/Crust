import Graupel.Adaptive.Whole.Proof.SumVeilWhole
import Graupel.Moves.Proof.NoiseHidden
/-! # The four steps joined, for any number of machines and at most 128 honest parties in each sum -/
noncomputable section
namespace Graupel.Reshare.Moves.Many
open Classical Real Finset Function Common Common.Gauss Graupel.Adaptive Graupel.Falls
open Graupel.Falls.Veil (Has)
open scoped ENNReal
variable {N M G : ℕ} [NeZero G] {α : Type} {d : NoiseDraw} {x : Value N} {ok : Value N → Prop} {B : ℝ≥0∞}

theorem second_mono {n : ℕ} (hn : 2 ≤ n) {κ κ' : ℝ} (h1 : 1 ≤ κ) (h : κ ≤ κ') : second n κ ≤ second n κ' := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : 0 ≤ (n : ℝ) - 1 := by linarith
  have : 0 ≤ κ - 1 := by linarith
  unfold second
  gcongr
theorem draws {p : Prog (Ask N) Ask.Reply α} {n : ℕ} (hok : ∀ x, ok x → x.Fits) (hn : 2 ≤ n)
    (c : Spends ok (fun x => second n (band x.σ #x.H ^ 2) ^ #x.H) p B) :
    renyi n (result (realBox ok) p) (result (chainBox ok false) p) ≤ B := by
  have ha : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have b2 (x : Value N) (f : x.Fits) (m) : 1 ≤ band x.σ m ^ 2 := one_le_pow₀ (one_le_band f.1 m)
  have s1 (x : Value N) (f : x.Fits) := one_le_second (b2 x f #x.H) hn
  rw [result_real, result, result]
  refine (renyi_map ha ..).trans ((apart_late (apart_renyi ha) hok (φ := fun x => .ofReal (second n (band x.σ #x.H ^ 2)) ^ (#x.H - 1))
    (fun x f => one_le_pow₀ (ENNReal.one_le_ofReal.2 (s1 x f))) (fun x f => ?_) (fun i x R f g => ?_) p B [] (by simp) c).trans
    (by simp))
  · obtain ⟨m, hm⟩ : ∃ m, #x.H = m + 1 := ⟨#x.H - 1, by have := card_pos.2 f.2; omega⟩
    have t := total_band f.1 x.c m x.H hm
    have up : ENNReal.ofReal (band x.σ (m + 1)) ≤ .ofReal (band x.σ (m + 1) ^ 2) :=
      ENNReal.ofReal_le_ofReal (by nlinarith [one_le_band f.1 (m + 1)])
    simp only [Bool.false_eq_true, if_false, add_zero, hm, Nat.add_sub_cancel]
    refine (mul_le_mul_left (renyi_le_second (b2 x f _) (t.1.mono up) (t.2.mono up) hn) _).trans ?_
    rw [← pow_succ', ENNReal.ofReal_pow (zero_le_one.trans (one_le_second (b2 x f _) hn))]
  · have t := post_band f.1 x.c x.H R i g.1 g.2 le_rfl
    obtain ⟨m, hm⟩ : ∃ m, #x.H = m + 2 := ⟨#x.H - 2, by have := g.2; omega⟩
    refine (mul_le_mul_left (renyi_le_second (b2 x f _) t.1 t.2 hn) _).trans ?_
    simp only [Value.less, card_erase_of_mem g.1, hm, show m + 2 - 1 = m + 1 from rfl, Nat.add_sub_cancel, pow_succ' _ m]
    exact mul_le_mul_right (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (second_mono hn (b2 x f _) (pow_le_pow_left₀
      (zero_le_one.trans (one_le_band f.1 _)) (band_mono f.1 (by omega)) 2))) _) _
theorem shift {p : Prog (Ask N) Ask.Reply α} {a : ℝ} (hok : ∀ x, ok x → x.Fits) (ha : 1 < a)
    (c : Spends ok (fun x => exp (a * (a - 1) * x.e ^ 2 / (2 * x.σ ^ 2) + #x.H * (2 * a * |x.e| * slope (x.σ / √2)))) p B) :
    renyi a (result (chainBox ok false) p) (result (chainBox ok true) p) ≤ B := by
  have pos (x : Value N) (f : x.Fits) : 0 < x.σ := sigma_pos f.1
  have s2 : 0 < √2 := by positivity
  have hw (x : Value N) (f : x.Fits) : 1 ≤ x.σ / √2 := (one_le_div s2).2 f.1
  have wd (x : Value N) (f : x.Fits) : x.σ / √2 ≤ x.σ * left x.σ 0 1 / left x.σ 0 2 := by
    have := pos x f
    rw [left_zero (pos x f), left_zero (pos x f)]
    simp only [Nat.cast_one, sqrt_one, mul_one, Nat.cast_ofNat]
    exact le_of_eq (by field_simp)
  rw [result, result]
  refine (renyi_map ha ..).trans ((apart_late (apart_renyi ha) hok (φ := fun x => .ofReal (exp (cost x.σ 0 (x.σ / √2) a (0 - x.e) #x.H)))
    (fun x f => ENNReal.one_le_ofReal.2 (one_le_exp (cost_nonneg le_rfl (pos x f) (hw x f) ha _ (card_pos.2 f.2))))
    (fun x f => ?_) (fun i x R f g => ?_) p B [] (by simp) c).trans (by simp))
  · refine (first_shift le_rfl (pos x f) (hw x f) (wd x f) ha _ 0 x.e (card_pos.2 f.2)).trans_eq ?_
    simp only [zero_sub, abs_neg, neg_sq, zero_pow two_ne_zero, sub_zero]
  · have := link_shift x.c le_rfl (pos x f) (hw x f) (wd x f) ha 0 x.e x.H R i g.2
    simpa only [Value.less, card_erase_of_mem g.1, Bool.false_eq_true, if_false, if_true] using this

/-- The same widths and error among M parties, to read the price of a sum. -/
def among (M : ℕ) (x : Value N) : Value M := ⟨x.σ, 0, univ, x.e, x.υ, x.ν, x.m⟩
theorem has_among (h : Has G d x) (i : Fin M) : Has G d (among M x) :=
  h.imp (fun h => ⟨h.1, h.2.1, ⟨i, mem_univ i⟩, h.2.2.2⟩) fun h => ⟨h.1, ⟨i, mem_univ i⟩, h.2.2⟩

theorem whole_core {p : Prog (Ask N) Ask.Reply α} {fin : α → ℝ≥0∞} (hG : 8 ≤ G)
    (hok : ∀ x, ok x → ∃ d, Has G d x) (few : ∀ x, ok x → #x.H ≤ 128) (hc : Veil.Caps ok p) (hf : ∀ b, fin b ≤ 1) :
    ∃ θ : ℝ, 1 - 1 / 4096 ≤ θ ∧ mean (result (wired (realBox ok)) p) fin ≤ (.ofReal (exp 0.02) * mean (simulated ok p) fin) ^ θ := by
  have hq : Veil.Caps ok (cut p) := fun d => ⟨(hc d).1.cut, (hc d).2.cut⟩
  have z (d : NoiseDraw) : (0 : ℝ) ≤ 0 := le_rfl
  have fits (x) (h : ok x) : x.Fits := (hok x h).elim fun _ h => h.plain.elim fun _ h => h.elim fun _ h => h.fits
  have own (x) (h : ok x) : ∃ d, Has G d (among #x.H x) := (hok x h).imp fun _ k => has_among k ⟨0, card_pos.2 (fits x h).2⟩
  have smooth (x) (h : ok x) : x.Smooth (1 + 1 / 2 ^ 59) := (own x h).elim fun _ k => (k.both hG (few x h)).1
  have n1 : (1 : ℝ) < (65536 : ℕ) := by norm_num
  have r1 := draws (n := 65536) fits (by norm_num)
    (hq.spends (A := fun d => 65535 * α₁ d) (fun d => by unfold α₁; split_ifs <;> positivity) z fun x h =>
      (own x h).imp fun d k => k.plain.elim fun _ k => k.elim fun _ k => ⟨k.1, k.2.1, by simpa [among] using k.draws (few x h)⟩)
  have r2 := shift (a := 4682) fits (by norm_num)
    (hq.spends (A := fun d => 4681 * α₂ true d) (B := fun d => 4681 * β₂ true d)
      (fun d => by
        have := rounding_nonneg true d; have := split_pos true d; have := steep_pos d; have := least_pos d
        unfold α₂; positivity)
      (fun d => by have := split_pos true d; have := steep_pos d; have := least_pos d; unfold β₂; positivity)
      fun x h => (own x h).imp fun d k => k.plain.elim fun _ k => k.elim fun _ k => ⟨k.1, k.2.1, exp_le_exp.2 (k.shift (few x h) true)⟩)
  have r3 := apart_hidden (M := 128) (F := second 65536) (apart_renyi n1) (fun _ _ _ h a b => renyi_le_second h a b (by norm_num))
    (fun _ h => one_le_second h (by norm_num)) (fun x h => ⟨fits x h, smooth x h, few x h⟩) (hq.spends (A := fun _ => 65535 * (7.6 / 2 ^ 89)) (fun d => by positivity) z fun x h =>
      (hok x h).imp fun d k => k.plain.elim fun _ h => h.elim fun _ h => ⟨h.1, h.2.1, by simpa [among] using ((has_among k ⟨0, by decide⟩).both hG le_rfl).2⟩)
  have m1 := mean_step n1 (c := 0.0001) (r1.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by
    simp only [allowed, α₁, sums, lockPlaces, reduceCtorEq, if_false, if_true]; norm_num)))) hf
  have m2 := mean_step (a := 4682) (c := 0.0192) (by norm_num) (r2.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by
    have := allowed_shift true
    simp only [if_true] at this
    linarith)))) hf
  have m3 := mean_step n1 (c := 0.0003) (r3.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by
    norm_num [allowed, sums, lockPlaces])))) hf
  rw [result_wired, ← boxBlind_holds N α ok p fun x h => ⟨(smooth x h).1, (smooth x h).2.1, (fits x h).2⟩, result_wired]
  generalize mean (result (hiddenBox ok) _) fin = y at *
  have t2 := m2.trans (ENNReal.rpow_le_rpow ((mul_le_mul_right m3 _).trans
    (absorb (c' := 0.0192 * 1.0001) (by norm_num) (by norm_num) y)) (by norm_num))
  rw [← ENNReal.rpow_mul] at t2
  have t1 := m1.trans (ENNReal.rpow_le_rpow ((mul_le_mul_right t2 _).trans
    (absorb (c' := 0.000101) (by norm_num) (by norm_num) y)) (by norm_num))
  rw [← ENNReal.rpow_mul] at t1
  exact ⟨_, by norm_num, t1.trans (ENNReal.rpow_le_rpow
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by norm_num))) y) (by norm_num))⟩
end Graupel.Reshare.Moves.Many
