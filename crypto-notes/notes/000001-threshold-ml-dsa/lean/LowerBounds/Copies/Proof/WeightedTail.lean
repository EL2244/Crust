import LowerBounds.Copies.Statement.Weighted
import LowerBounds.Copies.Proof.Recovery
/-! # The weighted mean recovers the key

The product of `exp (θ a err - κ a)` over the responses has mean at most 1 along the run of the network. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common LowerBounds.Leak Function Finset
open scoped ENNReal NNReal
attribute [local irreducible] LowerBounds.Leak.Ball
variable {Ω K ι St In Out : Type} {ℓ : ℕ}

theorem mean_fiber {α β : Type} (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) (H : α → ℝ≥0∞) :
    Common.mean p (fun r => g (f r) * H r) = ∑' b, g b * Common.mean p fun r => if f r = b then H r else 0 := by
  simp only [Common.mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [tsum_eq_single (f r) fun b hb => by simp [Ne.symm hb]]
  simp [mul_left_comm]

/-- The exponent of one response at coefficient `i`. -/
def expo (τ : ℕ) (s : Vec ℓ ℤ) (i : Fin (ℓ * 256)) (θ κ : ℝ) (p : ℝ≥0 × Poly × Vec ℓ ℤ) : ℝ :=
  θ * (p.1 * ((scale (conj p.2.1) p.2.2 i : ℤ) - τ * (s i : ℝ))) - κ * p.1

namespace Capped
variable (S : Capped Ω K ι St In Out ℓ) {w : Out → ℝ≥0} {τ η B : ℕ} {v : ℝ≥0}

theorem weighted_step (h : S.Weighted w τ v η B) {s : Vec ℓ ℤ} (hs : size s ≤ η) (i : Fin (ℓ * 256)) {θ m κ : ℝ}
    (hθ : |θ| * (τ * B + τ ^ 2 * η) ≤ m) (hm : m < 2) (hκ : θ ^ 2 / (2 - m) * (τ * v + 2 * τ ^ 2 * η ^ 2) ≤ κ)
    (t : ℕ) (st : St) (inp : In) :
    Common.mean (S.code.act t st inp) (fun r => r.2.2.elim 1 fun y => Common.mean S.chal fun c =>
      .ofReal (Real.exp (expo τ s i θ κ (w r.2.1, c, y + scale c s)))) ≤ 1 := by
  set d := S.code.act t st inp
  set C := θ ^ 2 / (2 - m) with hC
  have hC0 : 0 ≤ C := div_nonneg (sq_nonneg _) (by linarith)
  set E : Fin 256 → ℝ := fun e => Ec S.chal τ fun c => (c e : ℝ) ^ 2
  have hE : ∀ e, 0 ≤ E e := fun e => Ec_nonneg fun _ _ => sq_nonneg _
  have hE1 : ∑ e, E e ≤ τ := by
    rw [← Ec_sum, Ec_congr (g := fun _ => τ * 1) fun c hc => by rw [sum_sq_of_ball hc, mul_one], Ec_mul]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) Ec_one_le
  let k : Fin 256 → Fin (ℓ * 256) := fun e => finProdFinEquiv (i.divNat, place (ix i.modNat + ix e))
  let g : ℝ≥0 → ℝ≥0∞ := fun a => .ofReal (Real.exp (-(κ * a)) * a)
  let G : St × Out × Option (Vec ℓ ℤ) → ℝ≥0∞ := fun r =>
    r.2.2.elim 1 fun _ => .ofReal (Real.exp (-(κ * w r.2.1)) * (1 + C * (2 * τ ^ 2 * η ^ 2) * w r.2.1))
  let Y : Fin 256 → St × Out × Option (Vec ℓ ℤ) → ℝ≥0∞ := fun e r =>
    r.2.2.elim 0 fun y => .ofReal (w r.2.1 * (y (k e) : ℝ) ^ 2)
  have hY : ∀ e, Common.mean d (fun r => g (w r.2.1) * Y e r) ≤
      v * Common.mean d fun r => g (w r.2.1) * ind (r.2.2.isSome) := fun e => by
    rw [mean_fiber d (fun r => w r.2.1), mean_fiber d (fun r => w r.2.1), ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    rw [mul_left_comm]
    refine mul_le_mul_right (le_trans (le_of_eq ?_) ((h.square t st inp (k e) a).trans (le_of_eq ?_))) _
    · congr 1; funext r; split_ifs with hr
      · simp only [Y, hr]
      · rfl
    · rw [prob_eq]; congr 2; funext r; by_cases hr : w r.2.1 = a <;> simp [ind, hr]
  calc _ ≤ Common.mean d fun r => G r + ∑ e, .ofReal (C * E e) * (g (w r.2.1) * Y e r) := by
        refine mean_mono fun r hr => ?_
        rcases r with ⟨st', o, _ | y⟩
        · simp [G]
        have ha : (w o : ℝ) ≤ 1 := h.weight o
        have ha0 : (0 : ℝ) ≤ w o := (w o).2
        have hy : (w o : ℝ) * size y ≤ B := by exact_mod_cast h.nonce t st inp _ hr y rfl
        have h1 := step_challenge (τ := τ) h.fair.1 y s (B := size y) hs i (θ := θ * w o) (m := m) (by
          rw [abs_mul, abs_of_nonneg ha0, mul_assoc]
          refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hθ
          have : (0 : ℝ) ≤ τ ^ 2 * η := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) τ)]) hm
        have h2 : (Common.mean S.chal fun c => ENNReal.ofReal (Real.exp (expo τ s i θ κ (w o, c, y + scale c s)))) ≤
            .ofReal (Real.exp (-(κ * w o))) * Common.mean S.chal fun c => .ofReal (Real.exp
              (if c ∈ Ball τ ∧ size y ≤ size y then θ * w o * err τ y s i c else 0)) := by
          rw [← mean_mul]
          refine mean_mono fun c hc => le_of_eq ?_
          rw [if_pos ⟨h.fair.2 c hc, le_rfl⟩, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, expo, err]
          congr 2; ring
        refine h2.trans ((mul_le_mul_right h1 _).trans ?_)
        have hx := (Real.exp_pos (-(κ * w o))).le
        simp only [G, g, Y, Option.elim]
        simp only [← ENNReal.ofReal_mul (mul_nonneg hx ha0), ← ENNReal.ofReal_mul (mul_nonneg hC0 (hE _))]
        rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => by have := hE e; positivity, ← ENNReal.ofReal_mul hx,
          ← ENNReal.ofReal_add (by positivity) (sum_nonneg fun e _ => by have := hE e; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_add, mul_sum]
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ hx) (sum_le_sum fun e _ => le_of_eq ?_)
        · have h3 : (θ * w o) ^ 2 / (2 - m) = C * (w o * w o) := by rw [hC]; ring
          have h4 : 0 ≤ C * (2 * τ ^ 2 * η ^ 2) * w o := by positivity
          rw [h3]; nlinarith
        · have h5 : (coef y i.divNat (ix i.modNat + ix e) : ℝ) ^ 2 = (y (k e) : ℝ) ^ 2 := by exact_mod_cast coef_sq y _ _
          rw [h5, hC]; ring
    _ ≤ Common.mean d fun r => G r + .ofReal (C * τ * v) * (g (w r.2.1) * ind (r.2.2.isSome)) := by
        simp only [mean_add, mean_sum, mean_mul]
        refine add_le_add_right ((sum_le_sum fun e _ => mul_le_mul_right (hY e) _).trans ?_) _
        simp only [← mul_assoc, ← sum_mul]
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg hC0 (hE e), ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (sum_nonneg fun e _ => mul_nonneg hC0 (hE e)), ← mul_sum]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE1 hC0) v.2)
    _ ≤ 1 := by
        rw [← mean_const d 1]
        refine mean_mono fun r _ => ?_
        rcases r with ⟨st', o, _ | y⟩
        · simp [G, ind]
        have ha0 : (0 : ℝ) ≤ w o := (w o).2
        have hx := (Real.exp_pos (-(κ * w o))).le
        simp only [G, g, Option.elim, ind, Option.isSome_some, if_true, mul_one]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : Real.exp (-(κ * w o)) * (κ * w o + 1) ≤ 1 := by
          refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hx).trans (le_of_eq ?_)
          rw [← Real.exp_add]; simp
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ ha0) hx]

theorem weighed_after (x : Config ι St (Seen Out ℓ)) (st : St) (o : Out) (a : Option (Poly × Vec ℓ ℤ)) :
    weighed w (S.after x (st, o, a)).2 = weighed w x.2 ++ (a.map fun p => (w o, p)).toList := by
  cases a <;> simp [weighed, after, List.filterMap_append]

theorem weighted_run {s : Vec ℓ ℤ} (A : List (Seen Out ℓ) → In) (φ : ℝ≥0 × Poly × Vec ℓ ℤ → ℝ)
    (hφ : ∀ t st inp, Common.mean (S.code.act t st inp) (fun r => r.2.2.elim 1 fun y => Common.mean S.chal fun c =>
      .ofReal (Real.exp (φ (w r.2.1, c, y + scale c s)))) ≤ 1) : ∀ m x,
    Common.mean ((S.net s).run A m x) (fun x' => .ofReal (Real.exp ((weighed w x'.2).map φ).sum)) ≤
      .ofReal (Real.exp ((weighed w x.2).map φ).sum)
  | 0, x => by rw [Net.run, mean_pure]
  | m + 1, x => by
    rw [run_succ, mean_bind]
    refine le_trans (mean_mono fun r _ => ?_) ((mean_mul _ _ _).le.trans (mul_le_of_le_one_right' (hφ _ _ _)))
    rcases r with ⟨st, o, _ | y⟩
    · simpa [weighed_after] using weighted_run A φ hφ m (S.after x (st, o, none))
    · simp only [Option.elim, mean_bind, ← mean_mul]
      refine mean_mono fun c _ => (weighted_run A φ hφ m _).trans (le_of_eq ?_)
      simp [weighed_after, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem sum_expo (τ : ℕ) (s : Vec ℓ ℤ) (i : Fin (ℓ * 256)) (θ κ : ℝ) (L : List (ℝ≥0 × Poly × Vec ℓ ℤ)) :
    (L.map (expo τ s i θ κ)).sum = θ * ((L.map fun p => (p.1 : ℝ) * (scale (conj p.2.1) p.2.2 i : ℤ)).sum -
      τ * (s i : ℝ) * total L) - κ * total L := by
  induction L with
  | nil => simp [total]
  | cons p L ih => simp only [total, List.map_cons, List.sum_cons, NNReal.coe_add, expo] at ih ⊢; rw [ih]; ring

/-- One side of the tail at one coefficient. -/
theorem weighted_side (h : S.Weighted w τ v η B) {s : Vec ℓ ℤ} (hs : size s ≤ η) (A : List (Seen Out ℓ) → In) (Q n : ℕ)
    (b : ι → St) (i : Fin (ℓ * 256)) {σ : ℝ} (hσ : |σ| = 1) :
    ((S.net s).run A n (b, [])).toOuterMeasure {x | Q ≤ total (weighed w x.2) ∧ τ * total (weighed w x.2) / 2 ≤
      σ * (((weighed w x.2).map fun p => (p.1 : ℝ) * (scale (conj p.2.1) p.2.2 i : ℤ)).sum -
        τ * (s i : ℝ) * total (weighed w x.2))} ≤
      .ofReal (Real.exp (-(τ * Q) / (8 * v + 16 * τ * η ^ 2 + 2 * τ * (B + τ * η)))) := by
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast h.pos.1
  have hv' : (0 : ℝ) < v := h.pos.2
  set W : ℝ := v + 2 * τ * η ^ 2 with hW
  set U : ℝ := τ * B + τ ^ 2 * η with hU
  have hW0 : 0 < W := by positivity
  have hU0 : 0 ≤ U := by positivity
  have hD : (8 * v + 16 * τ * η ^ 2 + 2 * τ * (B + τ * η) : ℝ) = 8 * W + 2 * U := by rw [hW, hU]; ring
  have hD0 : 0 < 8 * W + 2 * U := by positivity
  have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have h1 := S.weighted_run A (expo τ s i (4 / (8 * W + 2 * U) * σ) (τ / (8 * W + 2 * U)))
    (S.weighted_step h hs i (m := 4 * U / (8 * W + 2 * U))
      (by rw [abs_mul, hσ, abs_of_pos (by positivity), ← hU]; exact le_of_eq (by ring))
      (by rw [div_lt_iff₀ hD0]; linarith) (by
        have e : (τ * v + 2 * τ ^ 2 * η ^ 2 : ℝ) = τ * W := by rw [hW]; ring
        have e2 : 2 - 4 * U / (8 * W + 2 * U) = 16 * W / (8 * W + 2 * U) := by field_simp; ring
        rw [e, e2, mul_pow, hσ2]
        exact le_of_eq (by field_simp; ring))) n (b, [])
  rw [hD]
  refine (prob_le_mean _ _ (fun x => .ofReal (Real.exp (-(τ * Q) / (8 * W + 2 * U))) * .ofReal (Real.exp
    ((weighed w x.2).map (expo τ s i (4 / (8 * W + 2 * U) * σ) (τ / (8 * W + 2 * U)))).sum)) fun x _ hx => ?_).trans ?_
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one, sum_expo]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    have h2 : (Q : ℝ) ≤ total (weighed w x.2) := by exact_mod_cast hx.1
    have h3 := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ 4 / (8 * W + 2 * U) by positivity)
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ τ / (8 * W + 2 * U) by positivity)
    have e1 : 4 / (8 * W + 2 * U) * (τ * total (weighed w x.2) / 2) =
        2 * (τ / (8 * W + 2 * U) * total (weighed w x.2)) := by ring
    have e2 : -(τ * Q : ℝ) / (8 * W + 2 * U) = -(τ / (8 * W + 2 * U) * Q) := by ring
    rw [e2, mul_assoc (4 / _) σ]
    linarith
  · rw [mean_mul]
    exact mul_le_of_le_one_right' (h1.trans (by simp [weighed]))
end Capped

theorem weightedRecovery : WeightedRecovery := by
  intro Ω K ι St In Out ℓ τ Q n η B v S w A h hQ
  rw [Capped.play, prob_bind, ← mean_const S.start (.ofReal _)]
  refine mean_mono fun ω _ => ?_
  rw [PMF.toOuterMeasure_map_apply]
  refine (prob_union _ _ _ _ _ (Real.exp_pos _).le ?_
    (fun i => S.weighted_side h (h.key ω) (A (S.record ω)) Q n (S.first ω) i (σ := 1) abs_one)
    (fun i => S.weighted_side h (h.key ω) (A (S.record ω)) Q n (S.first ω) i (σ := -1) (by simp))).trans
    (le_of_eq (by simp [bound]))
  rintro x - ⟨hx, hne⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  refine ⟨i, by_contra fun hc => hi ?_⟩
  have h1 : (0 : ℝ) < total (weighed w x.2) := lt_of_lt_of_le (by exact_mod_cast hQ) (NNReal.coe_le_coe.2 hx)
  have hpos : (0 : ℝ) < τ * total (weighed w x.2) := mul_pos (by exact_mod_cast h.pos.1) h1
  have hx' : (Q : ℝ≥0) ≤ total (weighed w x.2) := hx
  simp only [Set.mem_ofPred_eq, hx', true_and, not_or, not_le] at hc
  rw [weightedMean, round_eq_iff, Set.mem_Ico, le_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> linarith [hc.1, hc.2]
end LowerBounds.Copies
