import Common.KeyOnly.Proof.Stages
/-! # Independent units with a charge on some replies

An environment interleaves calls to independent units. A bound for one unit against every strategy gives a bound for all units.
Three forms are needed: a Rényi moment with a charge `M` on marked replies, a ratio, and the chance that a unit ends in a set of
states. Each form has a rule that proves the bound for one unit from weights on *visible* states. -/
noncomputable section
namespace JointTest.Units
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical
open scoped ENNReal

section One
variable {Q σ σ' Z α : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → σ' → PMF (R x × σ'))
  (good charged : (x : Q) → R x → Prop) (a : ℝ) (M : ℝ≥0∞)
/-- The moment of order `a` on good replies that a strategy with no draw reaches, less the charge `M` for each marked reply. -/
def value : Prog Q R Unit → (σ → ℝ≥0∞) → (σ' → ℝ≥0∞) → ℝ≥0∞
  | .ret _, μ, μ' => (∑' t, μ t) ^ a / (∑' t, μ' t) ^ (a - 1)
  | .draw .., _, _ => 0
  | .ask x k, μ, μ' => ∑' r, if good x r then (if charged x r then M⁻¹ else 1) * value (k r) (step h μ x r) (step h' μ' x r) else 0
/-- Each transcript is at most `K` times as likely under the first host. -/
def Under (K : ℝ≥0∞) : Prog Q R Unit → (σ → ℝ≥0∞) → (σ' → ℝ≥0∞) → Prop
  | .ret _, μ, μ' => ∑' t, μ t ≤ K * ∑' t, μ' t
  | .draw .., _, _ => True
  | .ask x k, μ, μ' => ∀ r, Under K (k r) (step h μ x r) (step h' μ' x r)
/-- On each path at most `n` replies are marked. -/
def Charges : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, n => ∀ b ∈ p.support, Charges (k b) n
  | .ask x k, n => ∀ r, if charged x r then 1 ≤ n ∧ Charges (k r) (n - 1) else Charges (k r) n
theorem step_mono {μ ν : σ → ℝ≥0∞} (l : ν ≤ μ) (x : Q) (r : R x) : step h ν x r ≤ step h μ x r :=
  fun _ => ENNReal.tsum_le_tsum fun u => mul_le_mul_left (l u) _
theorem step_zero (x : Q) (r : R x) : step h 0 x r = 0 := funext fun _ => by simp [step]
theorem step_eq_zero {μ ν : σ → ℝ≥0∞} (l : ν ≤ μ) {x : Q} {r : R x} (e : step h μ x r = 0) : step h ν x r = 0 :=
  le_antisymm ((step_mono h l x r).trans e.le) fun _ => zero_le
theorem value_zero (a0 : 0 < a) (u : Prog Q R Unit) (μ' : σ' → ℝ≥0∞) : value h h' good charged a M u 0 μ' = 0 := by
  induction u generalizing μ' with
  | ret b => simp [value, ENNReal.zero_rpow_of_pos a0]
  | draw p k ih => rfl
  | ask x k ih => simp [value, step_zero, ih]
theorem under_zero (K : ℝ≥0∞) (u : Prog Q R Unit) (μ' : σ' → ℝ≥0∞) : Under h h' K u 0 μ' := by
  induction u generalizing μ' with
  | ret b => simp [Under]
  | draw p k ih => trivial
  | ask x k ih => intro r; rw [step_zero]; exact ih r _
/-- A mean over one step, from weights on the states before it. -/
theorem weigh_step (μ : σ → ℝ≥0∞) (x : Q) (φ : R x × σ → ℝ≥0∞) :
    ∑' s, μ s * mean (h x s) φ = ∑' r, ∑' t, step h μ x r t * φ (r, t) := by
  simp only [mean, step, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc]
theorem weigh_draw {β : Type} (μ : σ → ℝ≥0∞) (p : PMF β) (φ : β → σ → ℝ≥0∞) :
    ∑' s, μ s * mean p (φ · s) = mean p fun b => ∑' s, μ s * φ b s := by
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_left_comm]
theorem le_weigh {μ : σ → ℝ≥0∞} {s : σ} (l : point s ≤ μ) (φ : σ → ℝ≥0∞) : φ s ≤ ∑' t, μ t * φ t :=
  (tsum_point s φ).ge.trans (ENNReal.tsum_le_tsum fun t => mul_le_mul_left (l t) _)
/-- The best value over all strategies. -/
def best (μ : σ → ℝ≥0∞) (μ' : σ' → ℝ≥0∞) : ℝ≥0∞ := ⨆ u : {u : Prog Q R Unit // NoDraw u}, value h h' good charged a M u μ μ'
theorem ret_le_best (μ : σ → ℝ≥0∞) (μ' : σ' → ℝ≥0∞) :
    (∑' t, μ t) ^ a / (∑' t, μ' t) ^ (a - 1) ≤ best h h' good charged a M μ μ' :=
  le_iSup (fun u : {u : Prog Q R Unit // NoDraw u} => value h h' good charged a M u μ μ') ⟨.ret (), trivial⟩
theorem step_le_best (μ : σ → ℝ≥0∞) (μ' : σ' → ℝ≥0∞) (x : Q) : ∑' r, (if good x r then (if charged x r then M⁻¹ else 1) *
    best h h' good charged a M (step h μ x r) (step h' μ' x r) else 0) ≤ best h h' good charged a M μ μ' := by
  have : ∀ r, (if good x r then (if charged x r then M⁻¹ else 1) *
      best h h' good charged a M (step h μ x r) (step h' μ' x r) else 0) = ⨆ u : {u : Prog Q R Unit // NoDraw u},
        if good x r then (if charged x r then M⁻¹ else 1) * value h h' good charged a M u (step h μ x r) (step h' μ' x r) else 0 :=
    fun r => by
      by_cases g : good x r
      · simp only [if_pos g, best, ENNReal.mul_iSup]
      · simp [g]
  simp only [this]
  exact tsum_iSup_le fun g => le_iSup (fun u : {u : Prog Q R Unit // NoDraw u} => value h h' good charged a M u μ μ')
    ⟨.ask x fun r => g r, fun r => (g r).2⟩
/-- An event needs good replies alone, or some reply that is not good. -/
theorem chance_split (X : Set α) (p : Prog Q R α) (s : σ) :
    chance h (fun _ _ => True) X p s ≤ chance h good X p s + faulty h good p s := by
  induction p generalizing s with
  | ret b => exact le_self_add
  | draw p k ih => exact (mean_mono p fun b _ => ih b s).trans (mean_add ..).le
  | ask x k ih =>
    refine (mean_mono (h x s) (g' := fun y => (if good x y.1 then chance h good X (k y.1) y.2 else 0) +
      if good x y.1 then faulty h good (k y.1) y.2 else 1) fun y _ => ?_).trans (mean_add ..).le
    rw [if_pos trivial]
    split_ifs
    · exact ih ..
    · rw [← chance_plain, zero_add]; exact measure_le_one ..
variable {h h' good charged a M} (Ok : Z → Prop) (next : Z → (x : Q) → R x → Z) (μ : Z → σ → ℝ≥0∞) (μ' : Z → σ' → ℝ≥0∞)
  (Φ : Z → ℝ≥0∞)
/-- The rule for `value`. The weights `μ z` bound the first host's from above and `μ' z` the second's from below. -/
theorem value_le (ha : 1 < a) (keep : ∀ z x r, Ok z → good x r → Ok (next z x r) ∨ step h (μ z) x r = 0)
    (up : ∀ z x r, Ok z → good x r → step h (μ z) x r ≤ μ (next z x r))
    (down : ∀ z x r, Ok z → good x r → μ' (next z x r) ≤ step h' (μ' z) x r)
    (last : ∀ z, Ok z → (∑' t, μ z t) ^ a / (∑' t, μ' z t) ^ (a - 1) ≤ Φ z)
    (fall : ∀ z x, Ok z → ∑' r, (if good x r ∧ Ok (next z x r) then (if charged x r then M⁻¹ else 1) * Φ (next z x r) else 0) ≤ Φ z)
    (u : Prog Q R Unit) {z : Z} (hz : Ok z) {ν : σ → ℝ≥0∞} {ν' : σ' → ℝ≥0∞} (l : ν ≤ μ z) (l' : μ' z ≤ ν') :
    value h h' good charged a M u ν ν' ≤ Φ z := by
  induction u generalizing z ν ν' with
  | ret b =>
    refine le_trans ?_ (last z hz)
    exact ENNReal.div_le_div (ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum l) (by linarith))
      (ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum l') (by linarith))
  | draw p k ih => exact zero_le
  | ask x k ih =>
    refine le_trans (ENNReal.tsum_le_tsum fun r => ?_) (fall z x hz)
    by_cases g : good x r
    · rw [if_pos g]
      rcases keep z x r hz g with o | e
      · rw [if_pos (And.intro g o)]
        exact mul_le_mul_right (ih r o ((step_mono h l x r).trans (up z x r hz g))
          ((down z x r hz g).trans (step_mono h' l' x r))) _
      · rw [step_eq_zero h l e, value_zero _ _ _ _ _ _ (by linarith), mul_zero]; exact zero_le
    · rw [if_neg g]; exact zero_le
/-- The rule for `Under`. -/
theorem under_of {K : ℝ≥0∞} (keep : ∀ z x r, Ok z → Ok (next z x r) ∨ step h (μ z) x r = 0)
    (up : ∀ z x r, Ok z → step h (μ z) x r ≤ μ (next z x r)) (down : ∀ z x r, Ok z → μ' (next z x r) ≤ step h' (μ' z) x r)
    (last : ∀ z, Ok z → ∑' t, μ z t ≤ K * ∑' t, μ' z t)
    (u : Prog Q R Unit) {z : Z} (hz : Ok z) {ν : σ → ℝ≥0∞} {ν' : σ' → ℝ≥0∞} (l : ν ≤ μ z) (l' : μ' z ≤ ν') :
    Under h h' K u ν ν' := by
  induction u generalizing z ν ν' with
  | ret b => exact (ENNReal.tsum_le_tsum l).trans ((last z hz).trans (mul_le_mul_right (ENNReal.tsum_le_tsum l') _))
  | draw p k ih => trivial
  | ask x k ih =>
    intro r
    rcases keep z x r hz with o | e
    · exact ih r o ((step_mono h l x r).trans (up z x r hz)) ((down z x r hz).trans (step_mono h' l' x r))
    · rw [step_eq_zero h l e]; exact under_zero ..
/-- The rule for the chance of a reply that is not good. -/
theorem faulty_le (keep : ∀ z x r, Ok z → good x r → Ok (next z x r) ∨ step h (μ z) x r = 0)
    (up : ∀ z x r, Ok z → good x r → step h (μ z) x r ≤ μ (next z x r))
    (fall : ∀ z x, Ok z → ∑' r, (if good x r then (if Ok (next z x r) then Φ (next z x r) else 0) else ∑' t, step h (μ z) x r t) ≤ Φ z)
    (u : Prog Q R α) {z : Z} (hz : Ok z) {s : σ} (l : point s ≤ μ z) : faulty h good u s ≤ Φ z := by
  refine (le_weigh l _).trans ?_
  clear l
  induction u generalizing z with
  | ret b => simp [faulty]
  | draw p k ih => exact (weigh_draw ..).trans_le (mean_le _ fun b _ => ih b hz)
  | ask x k ih =>
    refine (weigh_step ..).trans_le (le_trans (ENNReal.tsum_le_tsum fun r => ?_) (fall z x hz))
    by_cases g : good x r
    · simp only [if_pos g]
      rcases keep z x r hz g with o | e
      · rw [if_pos o]
        exact (ENNReal.tsum_le_tsum fun t => mul_le_mul_left (up z x r hz g t) _).trans (ih r o)
      · simp [e]
    · simp only [if_neg g, mul_one, le_refl]
/-- The rule for the chance to end in a set of states. -/
theorem ends_le (E : σ → Prop) (keep : ∀ z x r, Ok z → Ok (next z x r) ∨ step h (μ z) x r = 0)
    (up : ∀ z x r, Ok z → step h (μ z) x r ≤ μ (next z x r))
    (last : ∀ z, Ok z → ∑' t, μ z t * ind (E t) ≤ Φ z)
    (fall : ∀ z x, Ok z → ∑' r, (if Ok (next z x r) then Φ (next z x r) else 0) ≤ Φ z)
    (u : Prog Q R α) {z : Z} (hz : Ok z) {s : σ} (l : point s ≤ μ z) :
    mean (lawWith h u s) (fun r => ind (E r.2)) ≤ Φ z := by
  refine (le_weigh l fun s => mean (lawWith h u s) fun r => ind (E r.2)).trans ?_
  clear l
  induction u generalizing z with
  | ret b => simpa only [lawWith, mean_pure] using last z hz
  | draw p k ih =>
    simp only [lawWith, mean_bind]
    exact (weigh_draw ..).trans_le (mean_le _ fun b _ => ih b hz)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    refine (weigh_step ..).trans_le (le_trans (ENNReal.tsum_le_tsum fun r => ?_) (fall z x hz))
    rcases keep z x r hz with o | e
    · rw [if_pos o]
      exact (ENNReal.tsum_le_tsum fun t => mul_le_mul_left (up z x r hz t) _).trans (ih r o)
    · simp [e]
end One

section Family
variable {ι α : Type} {Q σ σ' : ι → Type} {R : (i : ι) → Q i → Type}
  (h : (i : ι) → (x : Q i) → σ i → PMF (R i x × σ i)) (h' : (i : ι) → (x : Q i) → σ' i → PMF (R i x × σ' i))
/-- The last state of one unit, seen from the environment that holds the others. -/
theorem ends_alone (i : ι) (φ : σ i → ℝ≥0∞) (p : Prog (Σ i, Q i) (fun y => R y.1 y.2) α) (s s' : (i : ι) → σ i)
    (same : ∀ j ≠ i, s j = s' j) :
    mean (lawWith (joint h) p s) (fun r => φ (r.2 i)) = mean (lawWith (h i) (alone h i p s') (s i)) fun r => φ r.2 := by
  induction p generalizing s s' with
  | ret a => simp only [alone, lawWith, mean_pure]
  | draw p k ih => simp only [alone, lawWith, mean_bind]; exact mean_congr _ fun b _ => ih b s s' same
  | ask y k ih =>
    obtain ⟨j, y⟩ := y
    rw [lawWith, mean_bind, alone, joint, PMF.monad_map_eq_map, mean_map]
    by_cases e : j = i
    · subst e
      rw [dif_pos rfl, lawWith, mean_bind]
      refine mean_congr _ fun r _ => ?_
      rw [ih r.1 (update s j r.2) s' fun m hm => by rw [update_of_ne hm, same m hm], update_self]
    · rw [dif_neg e, lawWith, mean_bind, same j e]
      refine mean_congr _ fun r _ => ?_
      refine (ih r.1 (update s j r.2) (update s' j r.2) fun m hm => ?_).trans (by rw [update_of_ne (Ne.symm e)])
      by_cases q : m = j
      · subst q; rw [update_self, update_self]
      · rw [update_of_ne q, update_of_ne q, same m hm]
variable [Fintype ι] (good charged : (i : ι) → (x : Q i) → R i x → Prop) (X : Set α) (s₀ : (i : ι) → σ i) (s₀' : (i : ι) → σ' i)
include s₀ s₀'
theorem total_charged {a : ℝ} (ha : 1 < a) {M : ℝ≥0∞} (M0 : M ≠ 0) (M1 : 1 ≤ M) (Mt : M ≠ ⊤)
    (p : Prog (Σ i, Q i) (fun x => R x.1 x.2) α) {n : ℕ} (few : Charges (fun y r => charged y.1 y.2 r) p n)
    (μ : (i : ι) → σ i → ℝ≥0∞) (μ' : (i : ι) → σ' i → ℝ≥0∞) (fin : ∀ i, ∑' t, μ' i t ≠ ⊤)
    (hv : ∀ i, best (h i) (h' i) (good i) (charged i) a M (μ i) (μ' i) ≠ ⊤) :
    total h good X p μ ^ a ≤ (∏ i, best (h i) (h' i) (good i) (charged i) a M (μ i) (μ' i)) * M ^ n *
      total h' (fun _ _ _ => True) X p μ' ^ (a - 1) := by
  have a0 : 0 < a := by linarith
  have a1 : 0 < a - 1 := by linarith
  induction p generalizing μ μ' n with
  | ret b =>
    simp only [total, chance]
    split_ifs
    · simp only [mul_one, tsum_prod_pi s₀, tsum_prod_pi s₀']
      refine le_trans ?_ (mul_le_mul_left (le_mul_of_one_le_right' (one_le_pow₀ M1)) _)
      rw [← ENNReal.prod_rpow_of_nonneg a0.le, ← ENNReal.prod_rpow_of_nonneg a1.le, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod' fun i _ => pow_le_of_div ha (fin i) (hv i) (ret_le_best ..)
    · simp [ENNReal.zero_rpow_of_pos a0]
  | draw p k ih =>
    rw [total_draw, total_draw]
    refine (Inter.holder ha (k := fun b => p b * ((∏ i, best (h i) (h' i) (good i) (charged i) a M (μ i) (μ' i)) * M ^ n))
      (y := fun b => p b * total h' (fun _ _ _ => True) X (k b) μ') fun b => ?_).trans_eq ?_
    · by_cases hb : b ∈ p.support
      · rw [ENNReal.mul_rpow_of_nonneg _ _ a0.le, ENNReal.mul_rpow_of_nonneg _ _ a1.le, mul_mul_mul_comm]
        refine mul_le_mul' (le_of_eq ?_) (ih b (few b hb) μ μ' fin hv)
        rw [← ENNReal.rpow_one (p b), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith)]
        congr 1; ring
      · rw [(PMF.apply_eq_zero_iff p b).2 hb, zero_mul, ENNReal.zero_rpow_of_pos a0]; exact zero_le
    · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    obtain ⟨i, x⟩ := x
    rw [total_ask, total_ask]
    let rest := ∏ j ∈ Finset.univ.erase i, best (h j) (h' j) (good j) (charged j) a M (μ j) (μ' j)
    let w : R i x → ℝ≥0∞ := fun r => best (h i) (h' i) (good i) (charged i) a M (step (h i) (μ i) x r) (step (h' i) (μ' i) x r)
    let c : R i x → ℝ≥0∞ := fun r => if charged i x r then M⁻¹ else 1
    let v : R i x → ℝ≥0∞ := fun r => if good i x r then c r * w r else 0
    have hs : ∑' r, v r ≤ _ := step_le_best (h i) (h' i) (good i) (charged i) a M (μ i) (μ' i) x
    refine (Inter.holder ha (k := fun r => v r * (rest * M ^ n)) (y := fun r => if True then
      total h' (fun _ _ _ => True) X (k r) (update μ' i (step (h' i) (μ' i) x r)) else 0) fun r => ?_).trans ?_
    · rw [if_pos trivial]
      by_cases g : good i x r
      · have up : ∀ j, j ≠ i → best (h j) (h' j) (good j) (charged j) a M (update μ i (step (h i) (μ i) x r) j)
            (update μ' i (step (h' i) (μ' i) x r) j) = best (h j) (h' j) (good j) (charged j) a M (μ j) (μ' j) := fun j e => by
          rw [update_of_ne e, update_of_ne e]
        have vi : v r = c r * w r := if_pos g
        obtain ⟨m, hm, cm⟩ : ∃ m, Charges (fun (y : Σ i, Q i) r => charged y.1 y.2 r) (k r) m ∧ M ^ m = c r * M ^ n := by
          have f := few r
          by_cases q : charged i x r
          · rw [if_pos q] at f
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le f.1
            refine ⟨m, by simpa using f.2, ?_⟩
            rw [show c r = M⁻¹ from if_pos q, pow_add, pow_one, ← mul_assoc, ENNReal.inv_mul_cancel M0 Mt, one_mul]
          · rw [if_neg q] at f
            exact ⟨n, f, by rw [show c r = 1 from if_neg q, one_mul]⟩
        have c0 : c r ≠ 0 := by
          simp only [c]; split_ifs
          · exact ENNReal.inv_ne_zero.2 Mt
          · exact one_ne_zero
        rw [if_pos g]
        refine (ih r hm _ (update μ' i (step (h' i) (μ' i) x r)) (fun j => ?_) fun j => ?_).trans_eq ?_
        · by_cases e : j = i
          · subst e; rw [update_self]; exact ne_top_of_le_ne_top (fin j) (step_mass ..)
          · rw [update_of_ne e]; exact fin j
        · by_cases e : j = i
          · subst e; rw [update_self, update_self]
            have := ne_top_of_le_ne_top (hv j) ((ENNReal.le_tsum r).trans hs)
            rw [vi] at this
            exact fun t => this (by rw [show w r = ⊤ from t, ENNReal.mul_top c0])
          · rw [up j e]; exact hv j
        · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self, update_self, vi, cm,
            Finset.prod_congr rfl fun j hj => up j (Finset.ne_of_mem_erase hj)]
          congr 1
          simp only [w, rest]; ring
      · rw [if_neg g, ENNReal.zero_rpow_of_pos a0]; exact zero_le
    · rw [ENNReal.tsum_mul_right, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc (best ..)]
      gcongr with b
      simp only [if_true, le_refl]
theorem total_under {K : ι → ℝ≥0∞} (p : Prog (Σ i, Q i) (fun x => R x.1 x.2) α) (μ : (i : ι) → σ i → ℝ≥0∞)
    (μ' : (i : ι) → σ' i → ℝ≥0∞) (near : ∀ i u, NoDraw u → Under (h i) (h' i) (K i) u (μ i) (μ' i)) :
    total h (fun _ _ _ => True) X p μ ≤ (∏ i, K i) * total h' (fun _ _ _ => True) X p μ' := by
  induction p generalizing μ μ' with
  | ret b =>
    simp only [total, chance]
    split_ifs
    · simp only [mul_one, tsum_prod_pi s₀, tsum_prod_pi s₀', ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod' fun i _ => near i (.ret ()) trivial
    · simp
  | draw p k ih =>
    rw [total_draw, total_draw, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun b => (mul_le_mul_right (ih b μ μ' near) _).trans_eq (mul_left_comm ..)
  | ask x k ih =>
    obtain ⟨i, x⟩ := x
    rw [total_ask, total_ask, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [if_pos trivial, if_pos trivial]
    refine ih r _ _ fun j u hu => ?_
    by_cases e : j = i
    · subst e; rw [update_self, update_self]; exact near j (.ask x fun _ => u) (fun _ => hu) r
    · rw [update_of_ne e, update_of_ne e]; exact near j u hu
end Family

section Many
variable {Q α ι ρ : Type} {R : Q → Type} [Fintype ι] {U σ σ' : Type} {V : U → Type}
  (route : (x : Q) → ρ → Prog (Σ _ : ι, U) (fun y => V y.2) (R x × ρ)) (h : (y : U) → σ → PMF (V y × σ))
  (h' : (y : U) → σ' → PMF (V y × σ')) (t : ρ) (s : σ) (s' : σ') (E : α × ρ → Prop)
/-- Copies of one unit behind a router, with an event on the result and the router's state. -/
def run {σ : Type} (h : (y : U) → σ → PMF (V y × σ)) (s : σ) : Run R α :=
  ⟨_, routed (σ := fun _ : ι => σ) (V := fun _ => V) route fun _ => h, (t, fun _ => s), fun y => E (y.1, y.2.1)⟩
theorem odds_run (D : Prog Q R α) : (run route t E h s).odds D = (chance (joint (Q := fun _ : ι => U) (σ := fun _ => σ)
    (R := fun _ => V) fun _ => h) (fun _ _ => True) {z | E z} (D.serve route t) fun _ => s).toReal :=
  congrArg ENNReal.toReal ((odds_routed (σ := fun _ => σ) (fun _ => h) route t _ E D).trans (chance_plain ..))
/-- **The charged stage.** -/
theorem charged_stage (good charged : (y : U) → V y → Prop) {a K M ε : ℝ} {n : ℕ} (ha : 1 < a) (hK : 1 ≤ K) (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (near : ∀ u, NoDraw u → value h h' good charged a (.ofReal M) u (point s) (point s') ≤ .ofReal K ^ a)
    (rare : ∀ u : Prog U V Unit, faulty h good u s ≤ .ofReal ε)
    (few : ∀ D : Prog Q R α, Charges (fun y r => charged y.2 r) (D.serve route t) n) :
    Bounded (run route t E h s) (run route t E h' s')
      (chain [⟨K ^ Fintype.card ι * M ^ (n / a), 1 - 1 / a, Fintype.card ι * ε⟩]) := by
  intro D
  have a0 : 0 < a := by linarith
  have K0 : 0 < K := by linarith
  have M0 : 0 < M := by linarith
  simp only [odds_run, chain]
  let H := joint (Q := fun _ : ι => U) (σ := fun _ => σ) (R := fun _ => V) fun _ => h
  let H' := joint (Q := fun _ : ι => U) (σ := fun _ => σ') (R := fun _ => V) fun _ => h'
  have tK : ENNReal.ofReal K ^ a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg a0.le ENNReal.ofReal_ne_top
  have v : best h h' good charged a (.ofReal M) (point s) (point s') ≤ .ofReal K ^ a := iSup_le fun u => near u u.2
  have main := total_charged (ι := ι) (Q := fun _ => U) (R := fun _ => V) (fun _ => h) (fun _ => h') (fun _ => good) (fun _ => charged)
    {z | E z} (fun _ => s) (fun _ => s') ha (ENNReal.ofReal_pos.2 M0).ne' (ENNReal.one_le_ofReal.2 hM) ENNReal.ofReal_ne_top _ (few D)
    (fun _ => point s) (fun _ => point s') (fun _ => by simpa using (tsum_point s' fun _ => 1).trans_ne ENNReal.one_ne_top)
    fun _ => ne_top_of_le_ne_top tK v
  rw [total_point (σ := fun _ => σ), total_point (σ := fun _ => σ')] at main
  replace main := main.trans (mul_le_mul_left (mul_le_mul_left (Finset.prod_le_prod' fun _ _ => v) _) _)
  have cut : faulty H (fun y r => good y.2 r) (D.serve route t) (fun _ => s) ≤ .ofReal (Fintype.card ι * ε) := by
    refine (faulty_sum (σ := fun _ => σ) (fun _ => h) (fun _ => good) _ _).trans ((Finset.sum_le_sum fun i _ =>
      (faulty_alone (σ := fun _ => σ) (fun _ => h) (fun _ => good) i _ _ (fun _ => s) fun _ _ => rfl).trans_le (rare _)).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  set x := chance H (fun y r => good y.2 r) {z | E z} (D.serve route t) fun _ => s
  set y := chance H' (fun _ _ => True) {z | E z} (D.serve route t) fun _ => s'
  have ty : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((chance_plain ..).ge.trans (measure_le_one ..))
  have top := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.prod_ne_top (s := (Finset.univ : Finset ι)) fun _ _ => tK)
    (ENNReal.pow_ne_top (n := n) (ENNReal.ofReal_ne_top (r := M)))) (ENNReal.rpow_ne_top_of_nonneg (show 0 ≤ a - 1 by linarith) ty)
  have tx : x ≠ ⊤ := fun e => ne_top_of_le_ne_top top main (by rw [e, ENNReal.top_rpow_of_pos a0])
  refine (toReal_le_add_ofReal tx (by positivity) ((chance_split H _ _ _ _).trans (add_le_add_right cut x))).trans (add_le_add_left ?_ _)
  have real := ENNReal.toReal_mono top main
  rw [Finset.prod_const, Finset.card_univ] at real
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_pow, ENNReal.toReal_ofReal K0.le,
    ENNReal.toReal_ofReal M0.le] at real
  refine (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg (by positivity) a0).1 (real.trans_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul M0.le,
    ← Real.rpow_mul ENNReal.toReal_nonneg, div_mul_cancel₀ _ a0.ne', Real.rpow_natCast, ← Real.rpow_natCast K, ← Real.rpow_natCast (K ^ a),
    ← Real.rpow_mul K0.le, ← Real.rpow_mul K0.le, mul_comm a, show (1 - 1 / a) * a = a - 1 by field_simp]
/-- **The stage by a ratio.** -/
theorem ratio_stage {K : ℝ} (hK : 1 ≤ K) (near : ∀ u, NoDraw u → Under h h' (.ofReal K) u (point s) (point s')) :
    Bounded (run route t E h s) (run route t E h' s') (chain [⟨K ^ Fintype.card ι, 1, 0⟩]) := by
  intro D
  simp only [odds_run, chain, Real.rpow_one, add_zero]
  have main := total_under (ι := ι) (Q := fun _ => U) (R := fun _ => V) (fun _ => h) (fun _ => h') {z | E z} (fun _ => s) (fun _ => s')
    (D.serve route t) (fun _ => point s) (fun _ => point s') fun _ => near
  rw [total_point (σ := fun _ => σ), total_point (σ := fun _ => σ'), Finset.prod_const, Finset.card_univ] at main
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ne_top_of_le_ne_top
    ENNReal.one_ne_top ((chance_plain ..).ge.trans (measure_le_one ..)))) main).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith)]
/-- **Some unit ends in a set of states.** -/
theorem some_ends (B : σ → Prop) {ε : ℝ≥0∞} (one : ∀ u : Prog U V Unit, mean (lawWith h u s) (fun r => ind (B r.2)) ≤ ε)
    (D : Prog Q R α) : mean (lawWith (run route t E h s).host D (t, fun _ => s)) (fun r => ind (∃ i, B (r.2.2 i))) ≤
      Fintype.card ι * ε := by
  have e := congrArg (mean · fun r => ind (∃ i, B (r.2 i)))
    (Ladder.lawWith_serve (joint (Q := fun _ : ι => U) (σ := fun _ => σ) (R := fun _ => V) fun _ => h) route D t fun _ => s)
  simp only [mean_map] at e
  refine e.ge.trans (((mean_ind_mono _ fun r _ ⟨i, b⟩ => ⟨i, Finset.mem_univ i, b⟩).trans
    (mean_ind_exists_le Finset.univ _ fun i r => B (r.2 i))).trans ((Finset.sum_le_sum fun i _ =>
      (ends_alone (σ := fun _ => σ) (fun _ => h) i (fun z => ind (B z)) _ _ (fun _ => s) fun _ _ => rfl).trans_le (one _)).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
/-- A router that drops a part of each reply is a router over units that drop it. -/
theorem routed_map {V' : U → Type} (f : (y : U) → V' y → V y) (g : (y : U) → σ → PMF (V' y × σ)) :
    routed (σ := fun _ : ι => σ) (V := fun _ => V') (fun x r => (route x r).via fun y => f y.2 <$> call (R := fun y : Σ _ : ι, U => V' y.2) y)
      (fun _ => g) = routed (σ := fun _ : ι => σ) (V := fun _ => V) route fun _ y s => (g y s).map fun r => (f y r.1, r.2) := by
  funext x z
  simp only [routed]
  congr 1
  generalize route x z.1 = p
  generalize z.2 = w
  induction p generalizing w with
  | ret b => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b w)
  | ask y k ih =>
    show PMF.bind _ _ = PMF.bind _ _
    simp only [joint, PMF.monad_map_eq_map, PMF.bind_map]
    exact congrArg _ (funext fun r => ih _ _)
end Many
end JointTest.Units
