import MoulinTracked.Proof.Game.Defs
import MoulinTracked.Proof.Game.Gate
open MoulinTracked.Proof.Closing MoulinTracked.Rejection Shared Moulin.Rejection
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTracked.Proof.Game
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs Moulin.Proof.Outcomes Moulin.Proof.Outcomes.Blocks Common
open Moulin.Rejection (RealPair real dot Test Shown History)
variable {A Ω Pub Sec : Type} {k n m H : ℕ} [Countable A]

section hist
variable (hH : 2816 * m ≤ H) (κ : ℝ) {Θ : Type} [MeasurableSpace Θ]
def hist : ∀ t, HsD Θ (Fin k) (Fin H) t → History Θ k t
  | 0 => fun ω : Θ => (ω, Fin.elim0)
  | t + 1 => fun h : HsD Θ (Fin k) (Fin H) t × ObsD (Fin k) (Fin H) =>
      ((hist t h.1).1, Fin.snoc (hist t h.1).2 (conv hH κ h.2))
theorem measurable_next (t : ℕ) :
    Measurable fun p : History Θ k t × Shown k => ((p.1.1, Fin.snoc p.1.2 p.2) : History Θ k (t + 1)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun i => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
theorem measurable_hist : ∀ t, Measurable (hist (Θ := Θ) (k := k) hH κ t)
  | 0 => measurable_id.prodMk measurable_const
  | t + 1 => (measurable_next t).comp (f := fun h : HsD Θ (Fin k) (Fin H) t × ObsD (Fin k) (Fin H) =>
      (hist hH κ t h.1, conv hH κ h.2))
      (((measurable_hist t).comp measurable_fst).prodMk ((measurable_conv hH κ).comp measurable_snd))
theorem past_hist (t : ℕ) (h : HsD Θ (Fin k) (Fin H) (t + 1)) : (hist hH κ (t + 1) h).past = hist hH κ t h.1 :=
  Prod.ext rfl (Fin.init_snoc (α := fun _ => Shown k) (conv hH κ h.2) (hist hH κ t h.1).2)
end hist

variable [MeasurableSpace Ω] [MeasurableSpace Pub]
section moves
variable (hH : 2816 * m ≤ H) (κ : ℝ) (Z : Rejection.Environment Ω Pub A n m k)
def moves (t : ℕ) (h : View Ω Pub n k t) : Ad.Move (Fin n) (Fin m) A := Z.σ t h
theorem measurable_moves (t : ℕ) : Measurable (moves Z t) := measurable_to_countable' fun v => Z.measurable t v
def ch (t : ℕ) (h : HsD (Ω × (Fin n → Pub)) (Fin k) (Fin H) t) : Ad.Move (Fin n) (Fin m) A :=
  moves Z t (hist hH κ t h)
theorem measurable_ch (t : ℕ) : Measurable (ch hH κ Z t) := (measurable_moves Z t).comp (measurable_hist hH κ t)
theorem used_eq : ∀ t h, usedD (ch hH κ Z) t h = Rejection.used Z.σ t (hist hH κ t h)
  | 0, _ => rfl
  | t + 1, h => by
    rw [usedD, Rejection.used, past_hist, used_eq t]
    unfold ch moves
    cases Z.σ t (hist hH κ t h.1) <;> rfl
theorem legal : LegalD (ch hH κ Z) := fun t h B j a e => by rw [used_eq]; exact Z.once t _ B j a e
end moves

theorem weight_eq {Ξ : Type} [Fintype Ξ] (w : Fin n → Ξ → ℝ) (hs : ∀ i, ∑ ξ, w i ξ = 1) (hw : ∀ i ξ ξ', w i ξ = w i ξ')
    (ξ : Fin n → Ξ) : ENNReal.ofReal (∏ i, w i (ξ i)) = (Fintype.card (Fin n → Ξ) : ℝ≥0∞)⁻¹ := by
  have h1 : ∑ ξ : Fin n → Ξ, ∏ i, w i (ξ i) = 1 := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    simp [hs]
  rw [sum_congr rfl fun ξ' _ => prod_congr rfl fun i _ => hw i (ξ' i) (ξ i), sum_const, card_univ, nsmul_eq_mul] at h1
  have : Nonempty (Fin n → Ξ) := ⟨ξ⟩
  rw [eq_inv_of_mul_eq_one_right h1, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]

variable [Fintype Pub] [Fintype Sec]
variable {N : Source Pub Sec m} {W : PSrc Pub Sec (Fin H)} {ρ : ℝ} {mixed : Pub → Sec → Fin H → ℤ}
namespace Tie
variable (t : Tie N W ρ mixed) (Z : Rejection.Environment Ω Pub A n m k)
structure Match (T : Fin n → _root_.Moulin.Rejection.Test A k) (O : Fin n → ActsD (tries t.fits) A (Fin k)) : Prop where
  v : ∀ i j a, (O i).v j a = place j ((ρ / √N.variance) • (T i).ν a)
  p : ∀ i j a d α s, (O i).p j a d ((W.S α).x s) = (T i).p a d (N.nonce α s j)
  nonneg : ∀ i j a d x, 0 ≤ (O i).p j a d x
  le_one : ∀ i j a x, ∑ d, (O i).p j a d x ≤ 1
def reply (N : Source Pub Sec m) (T : Fin n → _root_.Moulin.Rejection.Test A k) (α : Fin n → Pub) (β : Fin n → Sec)
    (v : Ad.Move (Fin n) (Fin m) A) : Measure (Shown k) :=
  Option.elim v (Measure.dirac (0, 0)) fun v => attempt N (T v.1) v.2.2 (N.nonce (α v.1) (β v.1) v.2.1)
variable {T : Fin n → _root_.Moulin.Rejection.Test A k} {O : Fin n → ActsD (tries t.fits) A (Fin k)}
theorem reply_eq (M : t.Match T O) (α : Fin n → Pub) (β : Fin n → Sec) (v : Ad.Move (Fin n) (Fin m) A) :
    (respondB ρ O (fun i => (W.S (α i)).x (β i)) v).map (conv t.fits (ρ / √N.variance)) = reply N T α β v := by
  rcases hm : (v : Option (Fin n × Fin m × A)) with _ | ⟨i, j, a⟩
  · refine (Measure.map_dirac' (measurable_conv _ _) _).trans ?_
    simp only [conv, fold_zero, Option.elim, reply]
  · exact t.step_eq (T i) (O i) j a (α i) (β i) (M.v i j a) fun d => M.p i j a d (α i) (β i)
theorem history_eq (M : t.Match T O) (α : Fin n → Pub) (β : Fin n → Sec) : ∀ r, Rejection.history N T Z α β r =
    (Mldsa.Renyi.law (Z.coins.map fun a => (a, α)) (fun r => stepK (respondB ρ O fun i => (W.S (α i)).x (β i))
      (ch t.fits (ρ / √N.variance) Z r) (measurable_ch _ _ Z r)) r).map (hist t.fits (ρ / √N.variance) r)
  | 0 => (Measure.map_map (measurable_hist t.fits (ρ / √N.variance) 0) (meas_pair α)).symm
  | r + 1 => by
    have := Z.prob
    have : IsProbabilityMeasure (Z.coins.map fun a => (a, α)) :=
      (Measure.isProbabilityMeasure_map_iff (meas_pair α).aemeasurable).2 inferInstance
    have hu (v) : respondB ρ O (fun i => (W.S (α i)).x (β i)) v Set.univ = 1 := respondB_univ M.nonneg M.le_one _ v
    have hK (r) : IsFiniteKernel (stepK (respondB ρ O fun i => (W.S (α i)).x (β i))
        (ch t.fits (ρ / √N.variance) Z r) (measurable_ch _ _ Z r)) :=
      stepK_finite _ (fun v => (hu v).le) _ _
    have hR : IsFiniteKernel (stepK (reply N T α β) (moves Z r) (measurable_moves Z r)) := stepK_finite _ (fun v => by
      rw [← t.reply_eq M, Measure.map_apply (measurable_conv _ _) .univ, Set.preimage_univ, hu]) _ _
    have := Mldsa.Renyi.finite_law (Z.coins.map fun a => (a, α))
      (fun r => stepK (respondB ρ O fun i => (W.S (α i)).x (β i)) (ch t.fits (ρ / √N.variance) Z r)
        (measurable_ch _ _ Z r)) r
    let F (h : View Ω Pub n k r) : Measure (View Ω Pub n k (r + 1)) :=
      (reply N T α β (moves Z r h)).map fun o => (h.1, Fin.snoc h.2 o)
    have mh (h : View Ω Pub n k r) : Measurable fun o : Shown k => ((h.1, Fin.snoc h.2 o) : View Ω Pub n k (r + 1)) :=
      (measurable_next r).comp measurable_prodMk_left
    have mF (S) (hS : MeasurableSet S) : Measurable fun h => F h S := by
      simp only [F, Measure.map_apply (mh _) hS]
      exact Kernel.measurable_kernel_prodMk_left (κ := stepK (reply N T α β) (moves Z r) (measurable_moves Z r))
        (measurable_next r hS)
    change (Rejection.history N T Z α β r).bind F = _
    ext S hS
    rewrite [Measure.bind_apply hS (Measure.measurable_of_measurable_coe F mF).aemeasurable, history_eq M α β r,
      lintegral_map (mF S hS) (measurable_hist _ _ r), Measure.map_apply (measurable_hist _ _ (r + 1)) hS]
    refine Eq.trans ?_ (Measure.compProd_apply (measurable_hist _ _ (r + 1) hS)).symm
    refine lintegral_congr fun h => ?_
    simp only [F]
    rewrite [Measure.map_apply (mh _) hS, ← t.reply_eq M, Measure.map_apply (measurable_conv _ _) (mh _ hS)]
    rfl
theorem chance_eq (M : t.Match T O) (r : ℕ) {S : Set (View Ω Pub n k r)} (hS : MeasurableSet S) :
    Rejection.chance N T Z r S = procP W ρ O Z.coins (ch t.fits (ρ / √N.variance) Z) (measurable_ch _ _ Z) r
      (hist t.fits (ρ / √N.variance) r ⁻¹' S) := by
  have e1 (α : Fin n → Pub) := weight_eq (fun _ => W.u) (fun _ => W.sum_u) (fun _ => t.u) α
  have e2 (α : Fin n → Pub) (β : Fin n → Sec) :=
    weight_eq (fun i => (W.S (α i)).w) (fun i => (W.S (α i)).sum_w) (fun i => t.w (α i)) β
  unfold Rejection.chance procP procF
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    e1, e2, t.history_eq Z M, Measure.map_apply (measurable_hist _ _ r) hS]
  simp only [← mul_sum]
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_assoc]
end Tie

def Old (hH : 2816 * m ≤ H) (ρ κ B₀ : ℝ) (D : ℝ≥0∞)
    (P : ∀ {k n : ℕ} {A : Type} [Countable A], (Fin n → ActsD (tries hH) A (Fin k)) → Prop) : Prop :=
  ∀ k ≥ 1, ∀ (A : Type) [Countable A] (n : ℕ) (O : Fin n → ActsD (tries hH) A (Fin k)) (B : Fin n → ℝ),
    (∀ i, 0 < B i ∧ B i ≤ B₀ ∧
      GateD ρ (1.0000005 * B i) (9 * B i) (16.8 * B i) (369 / 500) (989 / 1000) (1 / 2 ^ 41) (O i) ∧
      ∀ j a g, ENNReal.ofReal |(O i).v j a g| ≤ ENNReal.ofReal κ * D) → P O
def Below (W : PSrc Pub Sec (Fin H)) (ρ : ℝ) {Y : Layout (Fin H) (Fin m)} (O : Fin n → ActsD Y A (Fin k))
    (bound : (n Q : ℕ) → ℝ≥0∞ → ℝ≥0∞) (cap : (n Q : ℕ) → Prop) : Prop :=
  ∀ (A₀ : Type) [MeasurableSpace A₀] (μ : Measure A₀) [IsProbabilityMeasure μ]
    (ch : ∀ t, HsD (A₀ × (Fin n → Pub)) (Fin k) (Fin H) t → Ad.Move (Fin n) (Fin m) A)
    (hch : ∀ t, Measurable (ch t)), LegalD ch → ∀ (T M : ℕ), cap n M → (∀ h, (usedD ch T h).card ≤ M) →
      ∀ E, MeasurableSet E →
      procP W ρ O μ ch hch T E ≤ bound n M (procP W ρ (fun B => (O B).sim) μ ch hch T E)

theorem bounded_of (t : Tie N W ρ mixed) {B₀ : ℝ} {D : ℝ≥0∞} {bound : (n Q : ℕ) → ℝ≥0∞ → ℝ≥0∞} {cap : (n Q : ℕ) → Prop}
    (h : Old t.fits ρ (ρ / √N.variance) B₀ D fun O => Below W ρ O bound cap) : Rejection.Bounded N B₀ D bound cap := by
  intro k hk A Ω _ _ n T B hB Z r Q hc hQ S hS
  have := Z.prob
  have G (i) := t.gate (hB i).2.2.1
  have H1 : t.Match T fun i => acts t.fits ρ (ρ / √N.variance) (T i) (B i) := ⟨fun _ _ _ => rfl, fun i j a d α s => by
    rw [← (t.whole_src α s).2]; exact if_pos (t.whole_src α s).1, fun i => (G i).nonneg, fun i => (G i).le_one⟩
  have H2 : t.Match (fun i => (T i).ideal) fun i => (acts t.fits ρ (ρ / √N.variance) (T i) (B i)).sim := ⟨fun _ j _ => by
      funext g; simp [ActsD.sim, Test.ideal, place], fun _ _ _ _ _ _ => rfl, fun i j a d _ => (G i).g_nonneg j a d,
    fun i j a _ => ((G i).g_le j a).trans (by norm_num)⟩
  rw [t.chance_eq Z H1 r hS, t.chance_eq Z H2 r hS]
  exact h k hk A n _ B (fun i => ⟨(hB i).1, (hB i).2.1, G i, fun j a g => abs_place t.κ_pos.le j _ ((hB i).2.2.2 a) g⟩)
    Ω Z.coins _ _ (legal _ _ Z) r Q hc (fun h => by rw [used_eq]; exact hQ _) _ (measurable_hist _ _ r hS)

theorem Bounded.mono {B₀ : ℝ} {D : ℝ≥0∞} {f g : ℕ → ℕ → ℝ≥0∞ → ℝ≥0∞} {c c' : ℕ → ℕ → Prop} (h : Rejection.Bounded N B₀ D f c)
    (hc : ∀ n Q, c' n Q → c n Q) (hf : ∀ n Q ε, c' n Q → f n Q ε ≤ g n Q ε) : Rejection.Bounded N B₀ D g c' :=
  fun k hk A Ω _ _ n T B hB Z r Q q hQ S hS => (h k hk A Ω n T B hB Z r Q (hc n Q q) hQ S hS).trans (hf _ _ _ q)

theorem general_of (t : Tie N W ρ mixed) {B₀ : ℝ} {D : ℝ≥0∞} {a : ℕ} {s u e : ℝ} {a' : ℝ} {s' u' e' : ℝ≥0∞}
    (h : Old t.fits ρ (ρ / √N.variance) B₀ D fun O => Concl W ρ O a (1 + s) (1 + u) e)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (ha : (a : ℝ) = a') (h1 : ENNReal.ofReal s ≤ s') (h2 : ENNReal.ofReal u ≤ u')
    (h3 : ENNReal.ofReal e ≤ e') : Rejection.General N B₀ D a' s' u' e' := by
  subst ha
  refine bounded_of t fun k hk A _ n O B hB A₀ _ μ _ ch hch hL T M _ hM E hE => ?_
  refine (h k hk A n O B hB A₀ μ ch hch hL T M hM E hE).trans ?_
  rw [Fintype.card_fin, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one hs, ENNReal.ofReal_add zero_le_one hu,
    ENNReal.ofReal_one]
  gcongr

theorem exp_le_pow {x : ℝ} {r : ℕ} (h0 : 0 ≤ x) (hr : 0 < r) (h1 : x ≤ r) : Real.exp x ≤ (1 + x / r + (x / r) ^ 2) ^ r := by
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h := Real.abs_exp_sub_one_sub_id_le (x := x / r) (by
    rw [abs_of_nonneg (by positivity)]; exact (div_le_one r0).2 h1)
  calc Real.exp x = Real.exp (x / r) ^ r := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ r0.ne']
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [(abs_le.1 h).2]) _

theorem numbers_of {B₀ : ℝ} {D : ℝ≥0∞} {a s u e x C E : ℝ} {c : ℕ} {C' E' : ℝ≥0∞}
    (h : Rejection.General N B₀ D a (.ofReal s) (.ofReal u) (.ofReal e)) (hm : 0 < m) (ha : 0 < a) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (he : 0 ≤ e) (hx : c * (s / m + u) ≤ a * x) (hC : Real.exp x ≤ C) (hE : c * (e / m) ≤ E)
    (h1 : ENNReal.ofReal C ≤ C') (h2 : ENNReal.ofReal E ≤ E') : Rejection.Numbers N B₀ D c a C' E' := by
  intro k hk A Ω _ _ n T B hB Z r Q hc _ S hS
  refine (h k hk A Ω n T B hB Z r (n * m) trivial (fun g => (card_le_univ _).trans (by simp)) S hS).trans ?_
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : (n : ℝ) * m ≤ c := by exact_mod_cast hc
  refine add_le_add (mul_le_mul_left (le_trans ?_ h1) _) (le_trans ?_ h2)
  · have p1 : (1 + s) ^ n * (1 + u) ^ (n * m) ≤ Real.exp (x * a) := by
      calc _ ≤ Real.exp s ^ n * Real.exp u ^ (n * m) := by
            gcongr <;> linarith [Real.add_one_le_exp s, Real.add_one_le_exp u]
        _ = Real.exp (n * m * (s / m + u)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; field_simp
        _ ≤ _ := Real.exp_le_exp.2 (by
            have := mul_le_mul_of_nonneg_right hn (show 0 ≤ s / m + u by positivity)
            linarith)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hs, ← ENNReal.ofReal_add zero_le_one hu,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans (Real.rpow_le_rpow (by positivity) p1 (by positivity)) ?_)
    rwa [← Real.exp_mul, mul_assoc, mul_one_div_cancel ha.ne', mul_one]
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hE)
    have := mul_le_mul_of_nonneg_right hn (show 0 ≤ e / m by positivity)
    rwa [mul_assoc, mul_div_cancel₀ _ m0.ne'] at this

theorem ofReal_le_div {x : ℝ} {p q : ℕ} (hq : 0 < q) (h : x ≤ p / q) : ENNReal.ofReal x ≤ (p : ℝ≥0∞) / q := by
  rw [← ENNReal.ofReal_natCast p, ← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_div_of_pos (by exact_mod_cast hq)]
  exact ENNReal.ofReal_le_ofReal h
theorem ofReal_le_two {x : ℝ} {p r : ℕ} (h : x ≤ p / 2 ^ r) : ENNReal.ofReal x ≤ (p : ℝ≥0∞) / 2 ^ r := by
  have := ofReal_le_div (x := x) (p := p) (q := 2 ^ r) (by positivity) (by push_cast; exact h)
  push_cast at this; exact this
end MoulinTracked.Proof.Game
