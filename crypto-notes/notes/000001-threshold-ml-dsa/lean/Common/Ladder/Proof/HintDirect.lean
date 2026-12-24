import Common.Ladder.Proof.Posterior
import Common.Ladder.Proof.Wide
import Common.Ladder.Proof.Loss
import Common.Tools.ChallengeSpectrum
import Common.Tools.Calls
/-! # Hint-MLWE from ML-DSA-65's MLWE -/
noncomputable section
namespace Common.Ladder
open Classical Finset Matrix Common.Lattice Common.Gauss
open scoped ENNReal

theorem loss_le (m : ℕ) : ENNReal.ofReal (loss fun _ : Fin m => 3) ^ 3 ≤ .ofReal (Real.exp (9 * m / 2 ^ 255)) := by
  have d0 := delta_nonneg 3
  have d1 : delta 3 ≤ 1 / 2 ^ 255 := delta_three_le.trans <| by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have d2 : delta 3 ≤ 1 / 3 := d1.trans (by norm_num)
  have e : (1 + delta 3) / (1 - delta 3) ≤ Real.exp (3 / 2 ^ 255) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ (by linarith)]
    have : 3 * delta 3 ≤ 3 / 2 ^ 255 := by linarith
    nlinarith
  rw [← ENNReal.ofReal_pow (loss_pos fun _ => by norm_num).le, loss, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) e _).trans_eq ?_)
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
theorem fits {N n M : ℕ} {π σ B a : ℝ} (o : Fin N → Out) (hB : 0 < B) (h : Spare π σ B a M)
    (hP : (B • 1 - (stack 1 o)ᵀ * stack 1 o).PosSemidef) : Fits (precision n π σ o) a (1 / π ^ 2 + B / σ ^ 2) := by
  obtain ⟨p0, s0, a2, ab, -⟩ := h
  have a0 : 0 < a := by linarith
  have β0 : 0 < 1 / π ^ 2 + B / σ ^ 2 := by positivity
  have ab2 : a ^ 2 < leftWidth π σ B ^ 2 := pow_lt_pow_left₀ ab a0.le two_ne_zero
  refine ⟨precision_pd o p0.ne', β0, fun x => ?_, a0, ?_⟩
  · rw [form_precision, add_mul]
    exact add_le_add_right ((mul_le_mul_of_nonneg_left (bound_all o hP x) (by positivity)).trans_eq (by ring)) _
  · rw [leftWidth, Real.sq_sqrt (by positivity)] at ab2
    rw [one_div (a ^ 2)]; exact (lt_inv_comm₀ (by positivity) β0).1 ab2
theorem part_split {N n M : ℕ} {π σ B a : ℝ} (o : Fin N → Out) (z : Fin N → Vec n ℤ) (hB : 0 < B) (h : Spare π σ B a M)
    (hP : (B • 1 - (stack 1 o)ᵀ * stack 1 o).PosSemidef) (hL : lattice (precision n π σ o) (centre n π σ o z) ≠ ⊤) :
    RatioLe (.ofReal (Real.exp (9 * (n * 256 : ℕ) / 2 ^ 255))) (gaussMat (precision n π σ o) (centre n π σ o z))
      ((softCentre n π σ o a M z).bind fun u => each _ fun i => gauss a (u i)) := by
  have F := fits (n := n) o hB h hP
  obtain ⟨p0, s0, a2, ab, hg⟩ := h
  have a0 : 0 < a := by linarith
  have β0 : 0 < 1 / π ^ 2 + B / σ ^ 2 := by positivity
  have hb : leftWidth π σ B ^ 2 = (1 / π ^ 2 + B / σ ^ 2)⁻¹ := Real.sq_sqrt (by positivity)
  have ab2 : a ^ 2 < leftWidth π σ B ^ 2 := pow_lt_pow_left₀ ab a0.le two_ne_zero
  rw [hb] at ab2 hg
  generalize 1 / π ^ 2 + B / σ ^ 2 = β at *
  have gap : 0 < β⁻¹ - a ^ 2 := sub_pos.2 ab2
  have M0 : (M : ℝ) ≠ 0 := fun e => by
    rw [e] at hg
    have : 0 < 1 / a ^ 2 + 1 / (β⁻¹ - a ^ 2) := by positivity
    linarith
  refine (soft_split F a2 M0 (le_of_eq_of_le ?_ hg) _ hL).mono (loss_le _)
  have l : 0 < 1 - a ^ 2 * β := by have := mul_lt_mul_of_pos_right ab2 β0; rw [inv_mul_cancel₀ β0.ne'] at this; linarith
  have e1 : 1 / a ^ 2 - β = (1 - a ^ 2 * β) / a ^ 2 := by field_simp
  have e2 : β⁻¹ - a ^ 2 = (1 - a ^ 2 * β) / β := by field_simp
  rw [e1, e2]
  field_simp
  ring
theorem win_sample {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : PMF α) (f : α → Prog Q R Prop) (s : σ) :
    win h (sample p >>= f) s = mean p fun a => win h (f a) s := win_sample_bind h p f s
theorem pr_congr {Q α : Type} {R : Q → Type} (E : Env Q R) (pre : Prog Q R α) {f f' : α → Prog Q R Prop}
    (h : ∀ a s, win E.answer (f a) s = win E.answer (f' a) s) : E.Pr (pre >>= f) = E.Pr (pre >>= f') :=
  le_antisymm (pr_mono E fun _ => win_bind_mono _ _ _ fun _ _ => (h _ _).le)
    (pr_mono E fun _ => win_bind_mono _ _ _ fun _ _ => (h _ _).ge)

namespace Hinting
variable (H : Hinting) {W : World} (D : W.Distinguisher (Vec 6 Fq × (Fin H.N → Hint)))
theorem post_le (hF : H.Fit) {h : Fin H.N → Hint} (hn : H.Narrow h) :
    RatioLe (.ofReal (Real.exp (1 / 2 ^ 240))) (H.post h) ((H.centres h).bind (gaussAt H.a₁ H.a₂)) := by
  obtain ⟨t1, t2, -⟩ := H.posterior hF.2.1.1.ne' hF.2.2.1.ne' hF.2.1.2.1.ne' hF.2.2.2.1.ne' h
  have r1 := part_split _ _ hF.1 hF.2.1 hn t1
  have r2 := part_split _ _ hF.1 hF.2.2 hn t2
  unfold post post₁ post₂ centres
  generalize softCentre 5 H.π₁ H.σ₁ (fun i => (h i).1) H.a₁ H.M (fun i => (h i).2.1) = c1,
    softCentre 6 H.π₂ H.σ₂ (fun i => (h i).1) H.a₂ H.M (fun i => (h i).2.2) = c2 at *
  have e : (do pure (← c1, ← c2) : PMF _).bind (gaussAt H.a₁ H.a₂) = (do
      pure (← c1.bind fun u => each _ fun i => gauss H.a₁ (u i), ← c2.bind fun u => each _ fun i => gauss H.a₂ (u i))) :=
    ext_mean fun g => by
      simp only [mean_bind, mean_bind', mean_pure', gaussAt, mean_indep₂]
      exact congrArg _ (funext fun u => mean_comm ..)
  intro s
  rw [e, both_apply, both_apply]
  refine (mul_le_mul' (r1 _) (r2 _)).trans ?_
  rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by norm_num))) _
/-- What `D` is shown: nothing unless the hints pass `keep`, and else a vector drawn from `K` with the hints. -/
def shows (keep : (Fin H.N → Hint) → Prop) (K : (Fin H.N → Hint) → PMF (Vec 6 Fq)) :
    PMF (Option (Vec 6 Fq × (Fin H.N → Hint))) := H.seen.bind fun h => if keep h then (K h).map fun t => some (t, h) else pure none
def run (keep : (Fin H.N → Hint) → Prop) (K : Rho × Mat → (Fin H.N → Hint) → PMF (Vec 6 Fq)) : ℝ :=
  under W.env W.matrix (fun a => H.shows keep (K a)) fun a x => x.elim (pure False) (D a)
theorem win_shows (keep K a s) : win W.env.answer (sample (H.shows keep K) >>= fun x => x.elim (pure False) (D a)) s =
    mean H.seen fun h => if keep h then mean (K h) fun t => win W.env.answer (D a (t, h)) s else 0 := by
  rw [win_sample, shows, mean_bind]
  refine congrArg _ (funext fun h => ?_)
  split_ifs
  · rw [mean_map]; rfl
  · rw [mean_pure']; exact (win_pure ..).trans (if_neg id)
theorem real_eq (hF : H.Fit) : H.real D = H.run D (fun _ => True) fun a h => (H.post h).map (image a.2) :=
  pr_congr _ _ fun a s => by
    rw [win_shows]
    simp only [win_sample, if_true, mean_map]
    exact resample _ _ H.post (fun s h => (H.posterior hF.2.1.1.ne' hF.2.2.1.ne' hF.2.1.2.1.ne' hF.2.2.2.1.ne' h).2.2 s)
      fun x h => win W.env.answer (D a (image a.2 x, h)) s
theorem ideal_eq : H.ideal D = H.run D (fun _ => True) fun _ _ => unif _ :=
  pr_congr _ _ fun a s => by
    rw [win_shows]
    simp only [win_sample, if_true, seen, mean_bind]
    exact congrArg _ (funext fun x => mean_comm ..)
theorem win_toStock (a t s) : win W.env.answer (H.toStock D a t) s = mean H.seen fun h => if H.Narrow h then
    mean ((H.centres h).bind (restAt H.a₁ H.a₂)) fun v => win W.env.answer (D a (t + image a.2 v, h)) s else 0 := by
  simp only [toStock, win_sample, seen, mean_bind]
  refine congrArg _ (funext fun x => congrArg _ (funext fun h => ?_))
  split_ifs
  · simp only [win_sample]
  · exact (win_pure ..).trans (if_neg id)
theorem mean_ite {α : Type} (p : PMF α) (c : Prop) (g : α → ℝ≥0∞) :
    mean p (fun x => if c then g x else 0) = if c then mean p g else 0 := by split_ifs <;> simp
/-- The secret that the reduction's real run amounts to. -/
def sim (h : Fin H.N → Hint) : PMF Pair := (H.centres h).bind fun u => conv Stock.key (restAt H.a₁ H.a₂ u)
theorem onReal_eq : onReal W Stock.key (H.toStock D) = H.run D H.Narrow fun a h => (H.sim h).map (image a.2) :=
  pr_congr _ _ fun a s => by
    rw [win_shows, win_sample]
    simp only [win_toStock]
    rw [mean_comm]
    refine congrArg _ (funext fun h => ?_)
    rw [mean_ite]
    simp only [sim, conv, mean_map, mean_bind, mean_bind', mean_pure', image_add']
    rw [mean_comm]
theorem onUniform_eq : onUniform W (H.toStock D) = H.run D H.Narrow fun _ _ => unif _ :=
  pr_congr _ _ fun a s => by
    rw [win_shows, win_sample]
    simp only [win_toStock]
    rw [mean_comm]
    refine congrArg _ (funext fun h => ?_)
    rw [mean_ite, mean_comm]
    refine if_congr Iff.rfl ((congrArg _ (funext fun v => ?_)).trans (mean_const _ _)) rfl
    exact mean_unif_equiv (Equiv.addRight (image a.2 v)) fun t => win W.env.answer (D a (t, h)) s
theorem wide_le {x : ℝ} (hB : 0 < H.B) (h0 : 0 ≤ x) (h1 : 49 * x < 1) : (H.seen.toOuterMeasure {h | ¬ H.Narrow h}).toReal ≤
    128 * Real.exp (-x * H.B) / (1 - 49 * x) ^ H.N + H.N / 2 ^ 256 := by
  have : 0 < 1 - 49 * x := by linarith
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ (spectrum H.N H.B x hB h0 h1))
  rw [← mean_ind, seen, mean_bind]
  refine mean_le _ fun s _ => le_of_eq ?_
  rw [← each_unif, show (fun _ : Fin H.N => unif Out) = fun _ => PMF.map Prod.fst (do
      let o ← unif Out; let r ← H.noise
      pure (o, scale (sampleInBall o) s.1 + r.1, scale (sampleInBall o) s.2 + r.2) : PMF Hint) from
    funext fun _ => ext_mean fun g => by simp only [mean_map, mean_bind', mean_pure', mean_const], each_map, mean_map]
  rfl
theorem cut (K) : H.run D H.Narrow K ≤ H.run D (fun _ => True) K ∧
    H.run D (fun _ => True) K ≤ H.run D H.Narrow K + (H.seen.toOuterMeasure {h | ¬ H.Narrow h}).toReal := by
  constructor
  · refine pr_mono _ fun _ => win_bind_mono _ _ _ fun r _ => ?_
    rw [win_shows, win_shows]
    exact mean_mono _ fun h _ => by split_ifs; exacts [le_rfl, zero_le]
  · exact sub_le_iff_le_add'.1 (abs_le.1 ((swap _ _ _ _ W.env W.matrix _ _ _).1 _ (fun a =>
      statDist_bind_of_bad _ _ fun h _ hh => by rw [if_pos trivial, if_pos (not_not.1 hh)]) ENNReal.toReal_nonneg)).2
variable {H}
theorem shows_ratio {k : ℝ≥0∞} (k1 : 1 ≤ k) {K K' : (Fin H.N → Hint) → PMF Pair} (h : ∀ y, H.Narrow y → RatioLe k (K y) (K' y))
    (f : Pair → Vec 6 Fq) : RatioLe k (H.shows H.Narrow fun y => (K y).map f) (H.shows H.Narrow fun y => (K' y).map f) :=
  .bind_right _ fun y _ => by
    split_ifs with hy
    exacts [((h y hy).map _).map _, .of_eq rfl k1]
theorem shows_dist {ε : ℝ} (e : 0 ≤ ε) {K K' : (Fin H.N → Hint) → PMF Pair} (h : ∀ y, H.Narrow y → statDist (K y) (K' y) ≤ ε)
    (f : Pair → Vec 6 Fq) : statDist (H.shows H.Narrow fun y => (K y).map f) (H.shows H.Narrow fun y => (K' y).map f) ≤ ε :=
  statDist_bind_right _ fun y _ => by
    split_ifs with hy
    exacts [(statDist_map ..).trans ((statDist_map ..).trans (h y hy)), (statDist_self _).trans_le e]
theorem shows_renyi {α : ℝ} (hα : 1 < α) {r : ℝ≥0∞} (r1 : 1 ≤ r) {K K' : (Fin H.N → Hint) → PMF Pair}
    (h : ∀ y, renyi α (K y) (K' y) ≤ r) (f : Pair → Vec 6 Fq) :
    renyi α (H.shows H.Narrow fun y => (K y).map f) (H.shows H.Narrow fun y => (K' y).map f) ≤ r :=
  renyi_bind_right hα _ fun y _ => by
    split_ifs with hy
    exacts [(renyi_map hα ..).trans ((renyi_map hα ..).trans (h y)), (renyi_self hα _).trans_le r1]
end Hinting

theorem hintDirect : HintDirect := fun W H x D hF h0 h1 => by
  intro wide e
  have w := H.wide_le hF.1 h0 h1
  have a1 : 2 ≤ H.a₁ := by linarith [hF.2.1.2.2.1]
  have a2 : 2 ≤ H.a₂ := by linarith [hF.2.2.2.2.1]
  have s1 := (slack_pos H.a₁).le
  have s2 := (slack_pos H.a₂).le
  have he : e = onReal W Stock.key (H.toStock D) - onUniform W (H.toStock D) := rfl
  have hh : W.hintMlwe H.N H.secret H.noise D = H.real D - H.ideal D := rfl
  rw [H.onReal_eq, H.onUniform_eq] at he
  rw [hh, H.real_eq D hF, H.ideal_eq]
  have cr := H.cut D fun a h => (H.post h).map (image a.2)
  have ci := H.cut D fun _ _ => unif _
  let mid (h : Fin H.N → Hint) := (H.centres h).bind (gaussAt H.a₁ H.a₂)
  have S := fun K K' : (Fin H.N → Hint) → PMF Pair => swap _ _ _ _ W.env W.matrix
    (fun a => H.shows H.Narrow fun y => (K y).map (image a.2)) (fun a => H.shows H.Narrow fun y => (K' y).map (image a.2))
    fun a x => x.elim (pure False) (D a)
  have one : ∀ {y : ℝ}, 0 ≤ y → 1 ≤ ENNReal.ofReal (Real.exp y) := fun hy => ENNReal.one_le_ofReal.2 (Real.one_le_exp hy)
  have k0 : Real.exp (1 / 2 ^ 240) ≤ 1 + 1 / 2 ^ 239 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2 ^ 240) (by positivity) (by norm_num)
    exact this.trans (by norm_num)
  have d1 := (S H.post mid).1 _ (fun a => Hinting.shows_dist (by positivity) (fun y hy =>
    ((H.post_le hF hy).mono (ENNReal.ofReal_le_ofReal k0)).statDist_le (by positivity)) _) (by positivity)
  have d2 := (S mid H.sim).1 (640 * slack H.a₁ + 768 * slack H.a₂) (fun a => Hinting.shows_dist (by positivity) (fun y _ =>
    statDist_bind_right _ fun u _ => statDist_gaussAt a1 a2 u) _) (by positivity)
  have r1 := (S H.post mid).2.1 _ (Real.exp_pos _).le fun a =>
    Hinting.shows_ratio (one (by positivity)) (fun y hy => H.post_le hF hy) _
  have r2 := (S mid H.sim).2.1 _ (Real.exp_pos _).le fun a => Hinting.shows_ratio (one (by positivity))
    (fun y _ => .bind_right _ fun u _ => ratioLe_gaussAt a1 a2 u) _
  have r3 := fun (α : ℝ) (hα : 1 < α) => (S mid H.sim).2.2 α _ hα (Real.exp_pos _).le fun a =>
    Hinting.shows_renyi hα (one (by positivity)) (fun y => renyi_bind_right hα _ fun u _ => renyi_gaussAt a1 a2 u hα) _
  have n0 : 0 ≤ H.run D H.Narrow fun a h => (H.sim h).map (image a.2) := pr_nonneg _ _
  unfold Hinting.run at *
  generalize under W.env W.matrix (fun a => H.shows H.Narrow fun y => (H.sim y).map (image a.2)) _ = xs,
    under W.env W.matrix (fun a => H.shows H.Narrow fun y => (mid y).map (image a.2)) _ = xm,
    under W.env W.matrix (fun a => H.shows H.Narrow fun y => (H.post y).map (image a.2)) _ = xp,
    under W.env W.matrix (fun a => H.shows (fun _ => True) fun y => (H.post y).map (image a.2)) _ = xr,
    under W.env W.matrix (fun a => H.shows H.Narrow fun _ => unif _) _ = xu,
    under W.env W.matrix (fun a => H.shows (fun _ => True) fun _ => unif _) _ = xi at *
  have up : xs ≤ e + xi := by linarith [ci.1]
  have hw : xr ≤ wide + xp := by simp only [wide]; linarith [cr.2]
  refine ⟨?_, ?_, fun α hα => ?_, fun o n hD a t => ?_⟩
  · rw [abs_le] at d1 d2 ⊢
    simp only [wide]
    constructor <;> linarith [cr.1, cr.2, ci.1, ci.2, d1.1, d1.2, d2.1, d2.2]
  · rw [add_assoc (1 / 2 ^ 240 : ℝ), Real.exp_add, mul_assoc]
    refine hw.trans (add_le_add_right (r1.trans (mul_le_mul_of_nonneg_left (r2.trans ?_) (Real.exp_pos _).le)) _)
    exact mul_le_mul_of_nonneg_left up (Real.exp_pos _).le
  · rw [Real.exp_add, mul_assoc]
    refine hw.trans (add_le_add_right (r1.trans (mul_le_mul_of_nonneg_left ((r3 α hα).trans ?_) (Real.exp_pos _).le)) _)
    rw [← Real.exp_mul, show α ^ 2 * (640 * slack H.a₁ ^ 2 + 768 * slack H.a₂ ^ 2) * (1 / α) =
      α * (640 * slack H.a₁ ^ 2 + 768 * slack H.a₂ ^ 2) by field_simp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow n0 up (sub_nonneg.2 (by
      rw [one_div]; exact inv_le_one_of_one_le₀ hα.le))) (Real.exp_pos _).le
  · exact fun _ _ => Prog.Calls.ite (fun _ _ => hD _ _) trivial
end Common.Ladder
