import MoulinHelped.Live.Tail
import MoulinHelped.Model.Correct
import Moulin.Live.Proof.GapFigure
/-! # How often the gap of an honest attempt is too wide, with the summed dither of the rounding parties -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Common Finset Real Moulin Moulin.Live Moulin.Proof MoulinMajority.IdealSigner
open scoped ENNReal

/-- **The figure.** Take a committee of class c32 with 1 to 63 corrupt parties, a key in range and the low part t₀ of any t. The
middle game draws the dithers of f + 1 rounding parties again, and E stands for those of the other f, with a proxy of at most
(1,850 P)². With the slack of 2 f + 2 roundings, the reach of the gap under some of the pick's 16 challenges gets to 261,118 with
chance at most 2^-25. -/
def GapFigure : Prop := ∀ (G : Setup) (t : Task G) (s : Pair) (T : Vec 6 Fq) (E : PMF (Vec 6 ℤ)) (S : ℝ) (j : Fin 4),
  t.row = Moulin.Proof.Class.c32.row → t.roundingRow.d2 = narrowChain t.f t.row.d2 → 1 ≤ t.f → t.f ≤ 63 → InRange s →
  ProxiedSecond E S → S ^ 2 ≤ (1850 * Moulin.P) ^ 2 →
  gapChancePicked 20 (conv ((t.blurred).map (·.2)) E) (t.f + 1) 261118 (s.2 - Correct.low T) j ≤ 1 / 2 ^ 25

theorem key_part_le {s : Pair} (h : InRange s) (T : Vec 6 Fq) (k) : |((s.2 - Correct.low T) k : ℝ)| ≤ 4100 := by
  have h1 : (s.2 k).natAbs ≤ 4 := (Finset.le_sup (f := fun i => (s.2 i).natAbs) (mem_univ k)).trans h.2
  have h2 : |(s.2 - Correct.low T) k| ≤ 4100 := by
    simp only [Pi.sub_apply, Correct.low_form, modpm]
    rw [abs_le]; split_ifs <;> omega
  exact_mod_cast h2
theorem proxied_conv {D E : PMF (Vec 6 ℤ)} {a b : ℝ} (hD : ProxiedSecond D a) (hE : ProxiedSecond E b) :
    ProxiedSecond (conv D E) (√(a ^ 2 + b ^ 2)) := fun k l => by
  unfold conv
  simp only [mean_bind', mean_pure', Pi.add_apply, Int.cast_add, mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le, mean_mul,
    mean_mul_const]
  refine (mul_le_mul' (hD k l) (hE k l)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, Real.sq_sqrt (by positivity)]
  congr 2
  ring

theorem mean_normal_snd (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (k : Fin (6 * 256)) (l : ℝ) :
    mean (IdealSigner.normal a b) (fun x => .ofReal (exp (l * x.2 k))) ≤ .ofReal (exp (b ^ 2 * l ^ 2 / 2)) := by
  unfold IdealSigner.normal
  simp only [mean_bind', mean_pure', mean_const]
  rw [Gauss.mean_each_coord (fun _ => gauss b) k (fun z => .ofReal (exp (l * z)))]
  rcases hb.lt_or_eq with h | h
  · exact Subgaussian.proxy_gauss h l
  · subst h
    have : gauss 0 = PMF.pure 0 := by
      unfold gauss
      simp
      rfl
    rw [this, mean_pure]
    simp
theorem blurred_snd {G : Setup} (t : Task G) : ProxiedSecond ((t.blurred).map (·.2))
    (√(dev t.row.d2 ^ 2 + √((t.f + 1) * dev t.roundingRow.d2 ^ 2 - dev t.row.d2 ^ 2) ^ 2)) := fun k l => by
  have ha : 0 ≤ dev t.row.d2 := by unfold dev Sampler.spread; positivity
  unfold Task.blurred Task.excess
  simp only [mean_map, mean_map', mean_bind', mean_bind, mean_pure', mean_pure, Prod.snd_add, Pi.add_apply, Int.cast_add, mul_add,
    exp_add, ENNReal.ofReal_mul (exp_pos _).le, mean_mul, mean_mul_const]
  refine (mul_le_mul' (mean_normal_snd _ ha k l) (mean_normal_snd _ (Real.sqrt_nonneg _) k l)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, Real.sq_sqrt (x := dev t.row.d2 ^ 2 + _) (by positivity)]
  congr 2
  ring
theorem gapFigure : GapFigure := fun G t s T E S j hrow hround hf1 hf63 hs hE hS => by
  have hP : (Moulin.P : ℝ) = 16476570255361 := by norm_num [Moulin.P, q]
  have hn := narrowChains t.f (Finset.mem_Icc.2 ⟨hf1, hf63⟩) _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hc : chainSq (Moulin.Proof.Class.c32.row).d2 = 5104205954745656676432343402469 := by unfold chainSq; decide +kernel
  rw [hc] at hn
  have h1 : (5104205954745656676432343402469 : ℝ) ≤ (t.f + 1) * chainSq (narrowChain t.f (Moulin.Proof.Class.c32.row).d2) := by
    exact_mod_cast hn.1
  have h2 : (1000 : ℝ) * ((t.f + 1) * chainSq (narrowChain t.f (Moulin.Proof.Class.c32.row).d2)) ≤
    1004 * 5104205954745656676432343402469 := by exact_mod_cast hn.2
  refine (Moulin.Live.gapFigure _ _ _ _ j ?_ (by have : (t.f : ℝ) ≤ 63 := (by exact_mod_cast hf63); linarith)
    (proxied_conv (blurred_snd t) hE) (key_part_le hs T)).1
  rw [hP] at hS
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hround, hrow, dev_sq, dev_sq, hc,
    Real.sq_sqrt (by push_cast; nlinarith), hP]
  push_cast; nlinarith
end MoulinHelped.Live
