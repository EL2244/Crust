import Flurry.Proof.GridDraws
import Flurry.Proof.GridMatrix
/-! # The walk on the grid stays near the exact sampler, hint by hint -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Classical Function Finset
open scoped ENNReal MatrixOrder
open Common
namespace Flurry.Bridged
open Common.Gauss Ladder

/-- Two values differ by at most `ε`. -/
def Near (ε : ℝ) (a b : ℝ≥0∞) : Prop := a ≤ b + .ofReal ε ∧ b ≤ a + .ofReal ε
section
variable {ε ε' : ℝ} {a b c : ℝ≥0∞} {β : Type}
theorem Near.refl (ε : ℝ) (a : ℝ≥0∞) : Near ε a a := ⟨le_self_add, le_self_add⟩
theorem Near.mono (h : Near ε a b) (l : ε ≤ ε') : Near ε' a b :=
  ⟨h.1.trans (add_le_add_right (ENNReal.ofReal_le_ofReal l) _), h.2.trans (add_le_add_right (ENNReal.ofReal_le_ofReal l) _)⟩
theorem Near.trans (h : Near ε a b) (h' : Near ε' b c) (p : 0 ≤ ε) (p' : 0 ≤ ε') : Near (ε + ε') a c := by
  unfold Near; rw [ENNReal.ofReal_add p p']
  exact ⟨h.1.trans ((add_le_add_left h'.1 _).trans_eq (by ring)), h'.2.trans ((add_le_add_left h.2 _).trans_eq (by ring))⟩
theorem Near.mean (p : PMF β) {f g : β → ℝ≥0∞} (h : ∀ x ∈ p.support, Near ε (f x) (g x)) : Near ε (mean p f) (mean p g) :=
  ⟨(mean_mono p fun x hx => (h x hx).1).trans_eq (mean_add_const ..), (mean_mono p fun x hx => (h x hx).2).trans_eq (mean_add_const ..)⟩
theorem Near.lintegral [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ] {f g : β → ℝ≥0∞} (h : ∀ x, Near ε (f x) (g x)) :
    Near ε (∫⁻ x, f x ∂μ) (∫⁻ x, g x ∂μ) :=
  ⟨(lintegral_mono fun x => (h x).1).trans_eq (by rw [lintegral_add_right _ measurable_const]; simp),
    (lintegral_mono fun x => (h x).2).trans_eq (by rw [lintegral_add_right _ measurable_const]; simp)⟩
theorem Near.toReal (h : Near ε a b) (p : 0 ≤ ε) (ha : a ≤ 1) (hb : b ≤ 1) : |a.toReal - b.toReal| ≤ ε := by
  have t {a b : ℝ≥0∞} (h : a ≤ b + .ofReal ε) (hb : b ≤ 1) : a.toReal ≤ b.toReal + ε := by
    have := ne_top_of_le_ne_top ENNReal.one_ne_top hb
    have k := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨this, ENNReal.ofReal_ne_top⟩) h
    rwa [ENNReal.toReal_add this ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal p] at k
  exact abs_sub_le_iff.2 ⟨by linarith [t h.1 hb], by linarith [t h.2 ha]⟩
end
theorem near_around {σ : Place → ℝ} {s ε : ℝ} (hs : 2 ≤ s) (h : ∀ i, s ≤ σ i) {u u' : Place → ℝ} {G : Pair → ℝ≥0∞}
    (hG : ∀ z, G z ≤ 1) (l : 5 / s * ∑ i, |u i - u' i| ≤ ε) : Near ε (mean (around σ u) G) (mean (around σ u') G) :=
  Near.mono ⟨around_near hs h u u' hG, by simpa only [abs_sub_comm (u' _)] using around_near hs h u' u hG⟩ l
theorem near_draw {Γ : Grid} (ok : Γ.Ok) (χ : PMF Pair) {G : Pair → ℝ≥0∞} (hG : ∀ z, G z ≤ 1) :
    Near (1 / 2 ^ Γ.p) (mean χ G) (mean (Γ.draw χ) G) := by
  have k (p q : PMF Pair) : mean p G ≤ mean q G + .ofReal (statDist p q) := by
    rw [ofReal_statDist]; exact mean_le_add_excess p q hG
  exact Near.mono ⟨k _ _, statDist_comm _ χ ▸ k _ _⟩ (ok.2.2.2 χ)
theorem by_root {ι : Type} [Fintype ι] [DecidableEq ι] (V μ : E ι) (A S : Matrix ι ι ℝ) {F : E ι × E ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F (u, V - app A u) ∂N μ S =
      ∫⁻ g, F (μ + app (CFC.sqrt S) g, V - app A (μ + app (CFC.sqrt S) g)) ∂stdGaussian (E ι) ∧
    Measurable fun g : E ι => F (μ + app (CFC.sqrt S) g, V - app A (μ + app (CFC.sqrt S) g)) :=
  have m : Measurable fun u : E ι => F (u, V - app A u) :=
    hF.comp (measurable_id.prodMk (measurable_const.sub (continuous_app _).measurable))
  ⟨lintegral_N μ S m, m.comp (measurable_const.add (continuous_app _).measurable)⟩

variable (M : Machine) (Γ : Grid)
/-- The probability that a player accepts beside the walk. -/
def walked : Pl → Tab → Walk → ℝ≥0∞
  | .ret a, _, _ => if a then 1 else 0
  | .draw p k, T, s => mean p fun x => walked (k x) T s
  | .ask (.inl y) k, T, s => match T y with
    | some o => walked (k o) T s
    | none => mean (unif Out) fun o => walked (k o) (update T y (some o)) s
  | .ask (.inr x) k, T, s => mean (M.walk Γ x s) fun r => walked (k r.1) T r.2
theorem walked_le_one (p : Pl) : ∀ T s, walked M Γ p T s ≤ 1 := by
  induction p with
  | ret a => intro T s; rw [walked]; split_ifs <;> simp
  | draw p k ih => exact fun T s => mean_le _ fun x _ => ih x T s
  | ask x k ih =>
    intro T s
    rcases x with y | x
    · rw [walked]
      cases hT : T y with
      | some o => exact ih o T s
      | none => exact mean_le _ fun o _ => ih o _ s
    · exact mean_le _ fun r _ => ih _ _ _
def walker : (x : Bytes ⊕ Ask) → Walk → P (Two (fun _ => Out) (fun _ : Ask => Option Pair) x × Walk)
  | .inl y, s => (·, s) <$> call y
  | .inr x, s => sample (M.walk Γ x s)
theorem win_walk (p : Pl) (T : Tab) (s : Walk) : Ladder.win H (beside (M.walk Γ) p s) T = walked M Γ p T s := by
  have e : beside (M.walk Γ) p s = Prod.fst <$> p.serve (walker M Γ) s := by
    unfold beside; congr 2; funext x s; cases x <;> rfl
  rw [e, win_fst]; clear e
  induction p generalizing T s with
  | ret a =>
    simp only [Prog.serve, wins, lawWith, PMF.pure_map, PMF.pure_apply, walked]
    by_cases ha : a <;> simp [ha]
  | draw q k ih =>
    simp only [Prog.serve, wins, lawWith, PMF.map_bind, PMF.bind_apply, walked]
    exact tsum_congr fun x => congrArg _ (ih x T s)
  | ask x k ih =>
    rcases x with y | x
    · have e : (Prog.ask (Sum.inl y) k).serve (walker M Γ) s = Prog.ask y fun o => (k o).serve (walker M Γ) s := rfl
      rw [e]
      simp only [wins, lawWith, PMF.map_bind]
      cases hT : T y with
      | some o => simp only [walked, hT, H_some hT, PMF.pure_bind]; exact ih o T s
      | none =>
        simp only [walked, hT, H_none hT, PMF.bind_map, PMF.bind_apply, Function.comp_def]
        exact tsum_congr fun o => congrArg _ (ih o _ s)
    · have e : (Prog.ask (Sum.inr x) k).serve (walker M Γ) s =
          Prog.draw (M.walk Γ x s) fun r => (k r.1).serve (walker M Γ) r.2 := rfl
      rw [e]
      simp only [wins, lawWith, PMF.map_bind, PMF.bind_apply, walked]
      exact tsum_congr fun r => congrArg _ (ih r.1 T r.2)

/-- The distance after `v` more hints, from an error `z` of the copy. -/
def drift (S δ : ℝ) (v : ℕ) (z : ℝ) : ℝ := v * (135 * S * (z + 55 * v * δ) + 7042 * δ)
theorem norm_le {η : Place → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i, |η i| ≤ δ) : √(∑ i, η i ^ 2) ≤ 54 * δ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (sum_le_sum fun i _ => sq_le_sq' (abs_le.1 (h i)).1 (abs_le.1 (h i)).2).trans ?_⟩
  rw [sum_const, card_univ, card_place, nsmul_eq_mul]; push_cast; nlinarith [sq_nonneg δ]
theorem pos_of_div_pos {x : ℝ} {p : ℕ} (h : 0 < x / 2 ^ p) : 0 < x := (div_pos_iff_of_pos_right (by positivity)).1 h
theorem cut_stores (p r : ℕ) (hp : 0 < p) : (Grid.cut p r).Stores r :=
  ⟨hp, fun _ _ u i => cut_near p (u i), fun _ _ _ V i => cut_near r (V i), fun χ => (statDist_self χ).trans_le (by positivity)⟩
theorem above_ok (Γ : Grid) (r : ℕ) (μ : ℝ) (st : Γ.Stores r) (h : 54 / 2 ^ r ≤ √μ / 2 ^ Γ.p) : (Γ.above μ).Ok := by
  refine ⟨st.1, st.2.1, fun l xs b V _ y => ?_, st.2.2.2⟩
  simp only [Grid.above]
  generalize Γ.p = p at h
  split_ifs with hb
  · have n := norm_le (η := (Γ.keep l xs b V - V).ofLp) (δ := 1 / 2 ^ r) (by positivity) fun i => st.2.2.1 l xs b V i
    have f := form_nonneg hb y
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at f
    have r0 : (0 : ℝ) < 54 / 2 ^ r := by positivity
    have μ0 : 0 ≤ μ := (Real.sqrt_pos.1 (pos_of_div_pos (r0.trans_le h))).le
    have m : √μ * √(∑ i, y i ^ 2) ≤ √(y ⬝ᵥ b *ᵥ y) := by
      rw [← Real.sqrt_mul μ0]
      exact Real.sqrt_le_sqrt (by simpa only [dotProduct, sq] using sub_nonneg.1 f)
    calc _ ≤ √(∑ i, y i ^ 2) * (√μ / 2 ^ p) := (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
          (mul_le_mul_of_nonneg_left (n.trans (by rwa [mul_one_div])) (Real.sqrt_nonneg _))
      _ = 1 / 2 ^ p * (√μ * √(∑ i, y i ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left m (by positivity)
  · rw [sub_self, WithLp.ofLp_zero, dotProduct_zero]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
variable {M Γ} {S : ℝ}
theorem noise_sum (F : M.Fits) (U : M.Under S) {x : Ask} : ∑ i, M.noise x i ≤ (54 * S * √x.k) ^ 2 := by
  have k0 : (0 : ℝ) ≤ x.k := Nat.cast_nonneg _
  have one (i : Place) : M.noise x i ≤ x.k * S ^ 2 := by
    rcases i with i | i <;> simp only [Machine.noise, perBlock, Sum.elim_inl, Sum.elim_inr] <;>
      exact mul_le_mul_of_nonneg_left (by nlinarith [F.1 x.T, U.1 x.T]) k0
  refine (sum_le_sum fun i _ => one i).trans ?_
  rw [sum_const, card_univ, card_place, nsmul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt k0]; push_cast
  nlinarith [mul_nonneg k0 (sq_nonneg S)]
theorem walk_near (F : M.Fits) (U : M.Under S) (ok : Γ.Ok) (p : Pl) : ∀ (v : ℕ) T (s : Walk) (V : Copy) (z : ℝ), s.b.PosDef → 0 ≤ z →
    Tight s.b (V - s.V).ofLp z → Law.Calls Sum.isRight p v →
    Near (drift S (1 / 2 ^ Γ.p) v z) (bridged M p T s.b V) (walked M Γ p T s) := by
  set δ : ℝ := 1 / 2 ^ Γ.p
  have δ0 : 0 ≤ δ := by positivity
  have S0 : 0 ≤ S := by linarith [(F.1 0).1, (U.1 0).1]
  induction p with
  | ret a => exact fun v T s V z _ _ _ _ => .refl _ _
  | draw q k ih => exact fun v T s V z hb hz t hv => .mean _ fun x hx => ih x v T s V z hb hz t (hv x hx)
  | ask x k ih =>
    intro v T s V z hb hz t hv
    rcases x with y | x
    · simp only [bridged, walked]
      cases hT : T y with
      | some o => exact ih o v T s V z hb hz t (hv.2 o)
      | none => exact .mean _ fun o _ => ih o v _ s V z hb hz t (hv.2 o)
    · obtain ⟨m, rfl⟩ : ∃ m, v = m + 1 := Nat.exists_eq_add_of_le' hv.1
      have hm : ∀ r, Law.Calls Sum.isRight (k r) m := hv.2
      rw [bridged_hint, walked, Machine.walk]
      by_cases hx : M.Takes x s.b
      · have vp := noise_pos M F.1 hx.1
        have hS := cov_psd hb (times₂ x.c) vp hx.2.posSemidef
        have k1 := root_pos hx.1
        have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        simp only [if_pos hx, mean_bind', mean_pure']
        have r := by_root V (app (times₂ x.c * s.b⁻¹) V) ((times₂ x.c)ᵀ * diagonal (M.noise x)⁻¹)
          (diagonal (M.noise x) - times₂ x.c * s.b⁻¹ * (times₂ x.c)ᵀ) (measurable_next M k T s.b hx.1)
        refine (Near.trans (ε := drift S δ (m + 1) z - δ) ?_ (near_draw ok _ fun _ => mean_le _ fun _ _ => walked_le_one ..)
          (by unfold drift; push_cast; nlinarith [mul_nonneg (mul_nonneg S0 δ0) m0, mul_nonneg S0 δ0, mul_nonneg S0 hz, mul_nonneg δ0 m0,
            mul_nonneg (mul_nonneg S0 hz) m0, mul_nonneg (mul_nonneg (mul_nonneg S0 δ0) m0) m0]) δ0).mono (by linarith)
        rw [r.1, lintegral_std r.2, mean_cells]
        refine .lintegral _ fun e => ?_
        set R := CFC.sqrt (diagonal (M.noise x) - times₂ x.c * s.b⁻¹ * (times₂ x.c)ᵀ)
        set g := floors Γ.p e
        set u : Copy := app (times₂ x.c * s.b⁻¹) V + app R (WithLp.toLp 2 (joined e)) with hu
        set u' := x.point s.b (s.V, onCopy R (WithLp.toLp 2 (joined (gridPoint Γ.p g)))) with hu'
        have d : (u - u').ofLp = (times₂ x.c * s.b⁻¹) *ᵥ (V - s.V).ofLp + R *ᵥ (joined e - joined (gridPoint Γ.p g)) := by
          simp only [hu, hu', Ask.point, onCopy, app, WithLp.ofLp_sub, WithLp.ofLp_add, mulVec_sub]; abel
        have hη := norm_le (η := joined e - joined (gridPoint Γ.p g)) δ0 fun i => abs_sub_comm (joined e i) _ ▸ grid_near Γ.p e i
        have e1 := point_error hb hS (noise_sum F U) (by positivity) hz t hη
        have e2 := Tight.step hb vp hS hz t hη
        rw [← d] at e1 e2
        have first : Near (135 * S * (z + 54 * δ) + 7040 * δ) (next M k T s.b x (u, V - app ((times₂ x.c)ᵀ * diagonal (M.noise x)⁻¹) u))
            (mean (x.round (Γ.near (g :: s.drawn) (x :: s.asked) u')) fun w =>
              bridged M (k (some w)) T (M.less x s.b) (V - app ((times₂ x.c)ᵀ * diagonal (M.noise x)⁻¹) u)) := by
          refine near_around (s := 2 * √x.k) (by linarith) (fun _ => le_rfl) (fun _ => bridged_le_one M _ _ _ _) ?_
          have a : ∑ i, |u i - Γ.near (g :: s.drawn) (x :: s.asked) u' i| ≤ 54 * S * √x.k * (z + 54 * δ) + 2816 * δ := by
            refine (sum_le_sum fun i _ => (abs_sub_le (u i) (u' i) _).trans
              (add_le_add_right (abs_sub_comm (u' i) _ ▸ ok.2.1 _ _ u' i) _)).trans ?_
            rw [sum_add_distrib, sum_const, card_univ, card_place, nsmul_eq_mul]
            exact add_le_add e1 (by push_cast; rfl)
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith [mul_nonneg δ0 (sub_nonneg.2 k1)]
        refine ((first.trans (.mean _ fun w _ => ih (some w) m T ⟨M.less x s.b, _, g :: s.drawn, x :: s.asked⟩ _ (z + 54 * δ + δ) hx.2
          (by positivity) ?_ (hm _)) (by positivity) (by unfold drift; positivity)).trans
          (near_draw ok _ fun _ => walked_le_one ..) (by unfold drift; positivity) δ0).mono ?_
        · refine (congrArg (Tight _ · _) ?_).mpr (e2.sub (ok.2.2.1 (g :: s.drawn) (x :: s.asked) _
            (s.V - onCopy ((times₂ x.c)ᵀ * diagonal (M.noise x)⁻¹) u') hx.2))
          simp only [onCopy, app, WithLp.ofLp_sub, mulVec_sub]; abel
        · unfold drift; push_cast
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
          nlinarith [mul_nonneg (mul_nonneg S0 δ0) this, mul_nonneg S0 δ0]
      · simp only [if_neg hx, mean_pure']
        refine (ih none m T s V z hb hz t (hm _)).mono ?_
        unfold drift; push_cast
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        nlinarith [mul_nonneg (mul_nonneg S0 δ0) this, mul_nonneg S0 hz, mul_nonneg S0 δ0]
end Flurry.Bridged
