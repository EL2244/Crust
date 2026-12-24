import MoulinHelped.Model.Claims
import MoulinHelped.Model.Steps
import Moulin.Live.Proof.Figure
/-! # How often a response is too long, with the dithers of all rounding parties

A batch of helped Moulin has 2 f + 1 rounding parties, and each adds a dither from a narrow chain. Any f + 1 of these chains have
about the variance of the row's chain, so all of them have at most 2.008 times it. The figures take a uniform block and independent
dithers, for the small row, which `Setup.Ok` fixes, and f from 1 to 63. They are not joined to the game here. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Common Finset Real Moulin Moulin.Live Moulin.Proof MoulinMajority.IdealSigner
open scoped ENNReal

/-- The sum of the squares of a chain's weights. -/
def chainSq (d : ℕ × ℕ) : ℕ := ((Sampler.weights d.1 d.2).map (· ^ 2)).sum
/-- **The narrow chains.** For f from 1 to 63, f + 1 narrow chains have at least the variance of the row's chain, and at most 1.004
times it, in both parts. -/
def NarrowChains : Prop := ∀ f ∈ Icc 1 63, ∀ d ∈ [(Moulin.Proof.Class.c32.row).d1, (Moulin.Proof.Class.c32.row).d2],
  chainSq d ≤ (f + 1) * chainSq (narrowChain f d) ∧ 1000 * ((f + 1) * chainSq (narrowChain f d)) ≤ 1004 * chainSq d
/-- The proof draws the dithers of f + 1 rounding parties again, as one value from `Task.blurred`. Its first part has this proxy. -/
def BlurredProxy : Prop := ∀ (G : Setup) (t : Task G), t.row = Moulin.Proof.Class.c32.row →
  Proxied ((t.blurred).map (·.1)) (√((t.f + 1) * dev t.roundingRow.d1 ^ 2) ⊔ dev t.row.d1)
/-- **The figure.** With 2 f + 1 dithers from the parties' own sampler and the slack of their roundings, the first part of an
attempt reaches γ₁ - β with chance at most 2^-27. -/
def Figure : Prop := ∀ f ∈ Icc 1 63, ∀ j : Fin 4,
  longChanceWith 5 (Moulin.Live.summed (2 * f + 1) (narrowChain f Moulin.Proof.Class.c32.row.d1)) (f + 198) 524092 j ≤ .ofReal (1 / 2 ^ 27)
/-- The same where f + 1 of the dithers are drawn again, and the other f come from the sampler. -/
def FigureRedrawn : Prop := ∀ (G : Setup) (t : Task G) (j : Fin 4), t.row = Moulin.Proof.Class.c32.row → 1 ≤ t.f → t.f ≤ 63 →
  longChanceWith 5 (do let x ← (t.blurred).map (·.1); let y ← Moulin.Live.summed t.f t.roundingRow.d1; pure (x + y)) (t.f + 198) 524092 j ≤
    .ofReal (1 / 2 ^ 27)

theorem narrowChains : NarrowChains := by
  unfold NarrowChains chainSq
  decide +kernel

theorem dev_sq (d : ℕ × ℕ) : dev d ^ 2 = (132 / 10) ^ 2 * chainSq d := by
  unfold dev Sampler.spread chainSq
  rw [mul_pow, Real.sq_sqrt (List.sum_nonneg fun x hx => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx; positivity)]
  congr 1
  · norm_num
  · rw [Nat.cast_list_sum, List.map_map]
    congr 1
    exact List.map_congr_left fun k _ => by simp

theorem proxied_gauss_nonneg {s : ℝ} (hs : 0 ≤ s) : Proxied (each (5 * 256) fun _ => gauss s) s := by
  rcases hs.lt_or_eq with h | h
  · exact proxied_gauss h
  · subst h
    intro k l
    rw [Gauss.mean_each_coord (fun _ => gauss 0) k (fun z => .ofReal (exp (l * z)))]
    have : gauss 0 = PMF.pure 0 := by
      unfold gauss
      simp
      rfl
    rw [this, mean_pure]
    simp

/-- Two independent parts with proxies add their proxies. -/
theorem proxied_add {D E : PMF (Vec 5 ℤ)} {a b : ℝ} (hD : Proxied D a) (hE : Proxied E b) :
    Proxied (do let x ← D; let y ← E; pure (x + y)) (√(a ^ 2 + b ^ 2)) := fun k l => by
  simp only [mean_bind', mean_pure', Pi.add_apply, Int.cast_add, mul_add, exp_add]
  calc mean D (fun x => mean E fun y => .ofReal (exp (l * x k) * exp (l * y k)))
      = mean D (fun x => .ofReal (exp (l * x k)) * mean E fun y => .ofReal (exp (l * y k))) := by
        refine mean_congr _ fun x _ => ?_
        rw [← mean_mul]
        exact mean_congr _ fun y _ => ENNReal.ofReal_mul (exp_pos _).le
    _ ≤ mean D (fun x => .ofReal (exp (l * x k)) * .ofReal (exp (b ^ 2 * l ^ 2 / 2))) :=
        mean_mono _ fun x _ => by gcongr; exact hE k l
    _ = mean D (fun x => .ofReal (exp (l * x k))) * .ofReal (exp (b ^ 2 * l ^ 2 / 2)) := mean_mul_const _ _ _
    _ ≤ .ofReal (exp (a ^ 2 * l ^ 2 / 2)) * .ofReal (exp (b ^ 2 * l ^ 2 / 2)) := by gcongr; exact hD k l
    _ = .ofReal (exp (√(a ^ 2 + b ^ 2) ^ 2 * l ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, Real.sq_sqrt (by positivity)]
        congr 2
        ring

theorem proxied_mono {D : PMF (Vec 5 ℤ)} {a b : ℝ} (h : Proxied D a) (hab : |a| ≤ |b|) : Proxied D b := fun k l =>
  (h k l).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by
    have : a ^ 2 ≤ b ^ 2 := sq_le_sq.2 hab
    have : 0 ≤ l ^ 2 := sq_nonneg l
    nlinarith)))

theorem mean_normal_fst (a b : ℝ) (g : Vec 5 ℤ → ℝ≥0∞) : mean (IdealSigner.normal a b) (fun x => g x.1) = mean (each (5 * 256) fun _ => gauss a) g := by
  unfold IdealSigner.normal
  simp only [mean_bind', mean_pure', mean_const]

theorem blurredProxy : BlurredProxy := fun G t _ k l => by
  set a := dev t.row.d1
  set X := (t.f + 1 : ℝ) * dev t.roundingRow.d1 ^ 2
  set e := √(X - a ^ 2)
  have ha : 0 ≤ a := by unfold a dev Sampler.spread; positivity
  have hD : Proxied (each (5 * 256) fun _ => gauss a) a := proxied_gauss_nonneg ha
  have hE : Proxied (each (5 * 256) fun _ => gauss e) e := proxied_gauss_nonneg (Real.sqrt_nonneg _)
  have key : mean ((t.blurred).map (·.1)) (fun d => .ofReal (exp (l * d k))) ≤ .ofReal (exp (a ^ 2 * l ^ 2 / 2)) * .ofReal (exp (e ^ 2 * l ^ 2 / 2)) := by
    unfold Task.blurred Task.excess
    simp only [mean_map, mean_map', mean_bind', mean_bind, mean_pure', mean_pure, Prod.fst_add, Pi.add_apply, Int.cast_add, mul_add, exp_add]
    calc mean (IdealSigner.normal a (dev t.row.d2)) (fun x => mean (IdealSigner.normal e √((↑t.f + 1) * dev t.roundingRow.d2 ^ 2 - dev t.row.d2 ^ 2)) fun y => .ofReal (exp (l * x.1 k) * exp (l * y.1 k)))
        = mean (IdealSigner.normal a (dev t.row.d2)) (fun x => .ofReal (exp (l * x.1 k)) * mean (IdealSigner.normal e √((↑t.f + 1) * dev t.roundingRow.d2 ^ 2 - dev t.row.d2 ^ 2)) fun y => .ofReal (exp (l * y.1 k))) := by
          refine mean_congr _ fun x _ => ?_
          rw [← mean_mul]
          exact mean_congr _ fun y _ => ENNReal.ofReal_mul (exp_pos _).le
      _ = mean (each (5 * 256) fun _ => gauss a) (fun u => .ofReal (exp (l * u k))) * mean (each (5 * 256) fun _ => gauss e) (fun v => .ofReal (exp (l * v k))) := by
          rw [mean_mul_const, mean_normal_fst a _ (fun u => .ofReal (exp (l * u k))), mean_normal_fst e _ (fun v => .ofReal (exp (l * v k)))]
      _ ≤ .ofReal (exp (a ^ 2 * l ^ 2 / 2)) * .ofReal (exp (e ^ 2 * l ^ 2 / 2)) := by gcongr; exacts [hD k l, hE k l]
  refine key.trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  have he : e ^ 2 = max (X - a ^ 2) 0 := by
    unfold e
    rcases le_or_gt 0 (X - a ^ 2) with h | h
    · rw [Real.sq_sqrt h, max_eq_left h]
    · rw [Real.sqrt_eq_zero'.2 h.le, max_eq_right h.le]; ring
  have hX : 0 ≤ X := by positivity
  have hS : a ^ 2 + e ^ 2 ≤ (√X ⊔ a) ^ 2 := by
    rw [he]
    rcases le_or_gt a (√X) with h | h
    · rw [sup_eq_left.2 h, Real.sq_sqrt hX]
      have : a ^ 2 ≤ X := by nlinarith [Real.sq_sqrt hX, Real.sqrt_nonneg X]
      rw [max_eq_left (by linarith)]; linarith
    · rw [sup_eq_right.2 h.le]
      have : X ≤ a ^ 2 := by nlinarith [Real.sq_sqrt hX, Real.sqrt_nonneg X]
      rw [max_eq_right (by linarith)]; linarith
  nlinarith [sq_nonneg l]
theorem row_sq : (chainSq Moulin.Proof.Class.c32.row.d1 : ℝ) = 203628792493850032499573406542345 := by
  have : chainSq Moulin.Proof.Class.c32.row.d1 = 203628792493850032499573406542345 := by decide +kernel
  exact_mod_cast this
/-- The variance of f + 1 narrow chains. -/
theorem narrow_le {f : ℕ} (h : f ∈ Icc 1 63) : ((f : ℝ) + 1) * dev (narrowChain f Moulin.Proof.Class.c32.row.d1) ^ 2 ≤
    1004 / 1000 * ((132 / 10) ^ 2 * 203628792493850032499573406542345) := by
  have : (1000 : ℝ) * ((f + 1) * chainSq (narrowChain f Moulin.Proof.Class.c32.row.d1)) ≤ 1004 * chainSq Moulin.Proof.Class.c32.row.d1 := by
    exact_mod_cast (narrowChains f h _ (List.mem_cons_self ..)).2
  rw [row_sq] at this; rw [dev_sq]; linarith
theorem dev_nonneg (d : ℕ × ℕ) : 0 ≤ dev d := by unfold dev Sampler.spread; positivity
theorem sampled_sq (n : ℕ) (d : ℕ × ℕ) : (√(n * (1 + 2 ^ (-104.04 : ℝ))) * Dither.deviation d) ^ 2 ≤ (1 + 1 / 2 ^ 20) * (n * dev d ^ 2) := by
  rw [mul_pow, Real.sq_sqrt (by positivity), show Dither.deviation d = dev d from rfl]
  nlinarith [mul_le_mul_of_nonneg_left factor_le (mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sq_nonneg (dev d)))]
theorem le_bound {S : ℝ} (h : S ^ 2 ≤ (1 + 1 / 2 ^ 20) * (2008 / 1000 * ((132 / 10) ^ 2 * 203628792493850032499573406542345))) :
    S ≤ 16210 * Moulin.P := by
  have hP : (Moulin.P : ℝ) = 16476570255361 := by norm_num [Moulin.P, Common.q]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by rw [hP]; norm_num) (h.trans ?_)
  rw [hP]; norm_num

theorem figure : Figure := fun f h j => by
  have h63 : (f : ℝ) ≤ 63 := by exact_mod_cast (mem_Icc.1 h).2
  refine figureWith _ _ _ j (mul_nonneg (sqrt_nonneg _) (dev_nonneg _)) (le_bound ((sampled_sq _ _).trans ?_)) (by linarith) (sampledProxy _ _)
  have := narrow_le h
  have := sq_nonneg (dev (narrowChain f Moulin.Proof.Class.c32.row.d1))
  push_cast; nlinarith

theorem figureRedrawn : FigureRedrawn := fun G t j hrow h1 h63 => by
  have h63' : (t.f : ℝ) ≤ 63 := by exact_mod_cast h63
  have hr : t.roundingRow.d1 = narrowChain t.f Moulin.Proof.Class.c32.row.d1 := by rw [← hrow]; rfl
  refine figureWith _ _ _ j (sqrt_nonneg _) (le_bound ?_) (by linarith) (proxied_add (blurredProxy G t hrow) (sampledProxy _ _))
  have n := narrow_le (mem_Icc.2 ⟨h1, h63⟩)
  rw [← hr] at n
  have s := sampled_sq t.f t.roundingRow.d1
  have z := sq_nonneg (dev t.roundingRow.d1)
  have b : (√((t.f + 1) * dev t.roundingRow.d1 ^ 2) ⊔ dev t.row.d1) ^ 2 ≤
      1004 / 1000 * ((132 / 10) ^ 2 * 203628792493850032499573406542345) := by
    rcases le_total (dev t.row.d1) √((t.f + 1) * dev t.roundingRow.d1 ^ 2) with h | h
    · rw [sup_eq_left.2 h, Real.sq_sqrt (by positivity)]; exact n
    · rw [sup_eq_right.2 h, hrow, dev_sq, row_sq]; norm_num
  rw [Real.sq_sqrt (by positivity)]
  nlinarith
end MoulinHelped.Live
