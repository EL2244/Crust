import Ml87.Glaze.JointTest.Proof.LoopSim
-- A copy of `Glaze.Joined.Proof.Core.Costs` at the constants of ML-DSA-87.
/-! # Independent units with a charge that depends on the reply -/
noncomputable section
namespace Glaze.Game.Joined.Units
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest.Units JointTest.Proof.Loop
open scoped ENNReal

section One
variable {Q σ σ' α : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → σ' → PMF (R x × σ'))
  (good : (x : Q) → R x → Prop) (c : (x : Q) → R x → ℝ≥0∞) (a : ℝ)
/-- The moment of order `a` on good replies that a strategy with no draw reaches, less the charge of each reply. -/
def worth : Prog Q R Unit → (σ → ℝ≥0∞) → (σ' → ℝ≥0∞) → ℝ≥0∞
  | .ret _, μ, μ' => (∑' t, μ t) ^ a / (∑' t, μ' t) ^ (a - 1)
  | .draw .., _, _ => 0
  | .ask x k, μ, μ' => ∑' r, if good x r then (c x r)⁻¹ * worth (k r) (step h μ x r) (step h' μ' x r) else 0
/-- Each transcript is at most `K` times its charges as likely under the first host. -/
def Below : ℝ≥0∞ → Prog Q R Unit → (σ → ℝ≥0∞) → (σ' → ℝ≥0∞) → Prop
  | K, .ret _, μ, μ' => ∑' t, μ t ≤ K * ∑' t, μ' t
  | _, .draw .., _, _ => True
  | K, .ask x k, μ, μ' => ∀ r, Below (K * c x r) (k r) (step h μ x r) (step h' μ' x r)
/-- On each path the charges multiply to at most `C`. -/
def Costs : Prog Q R α → ℝ≥0∞ → Prop
  | .ret _, C => 1 ≤ C
  | .draw p k, C => ∀ b ∈ p.support, Costs (k b) C
  | .ask x k, C => ∀ r, ∃ C', Costs (k r) C' ∧ c x r * C' ≤ C
theorem worth_zero (a0 : 0 < a) (u : Prog Q R Unit) (μ' : σ' → ℝ≥0∞) : worth h h' good c a u 0 μ' = 0 := by
  induction u generalizing μ' with
  | ret b => simp [worth, ENNReal.zero_rpow_of_pos a0]
  | draw p k ih => rfl
  | ask x k ih => simp [worth, step_zero, ih]
/-- The best value over all strategies. -/
def most (μ : σ → ℝ≥0∞) (μ' : σ' → ℝ≥0∞) : ℝ≥0∞ := ⨆ u : {u : Prog Q R Unit // NoDraw u}, worth h h' good c a u μ μ'
theorem ret_le_most (μ : σ → ℝ≥0∞) (μ' : σ' → ℝ≥0∞) : (∑' t, μ t) ^ a / (∑' t, μ' t) ^ (a - 1) ≤ most h h' good c a μ μ' :=
  le_iSup (fun u : {u : Prog Q R Unit // NoDraw u} => worth h h' good c a u μ μ') ⟨.ret (), trivial⟩
theorem step_le_most (μ : σ → ℝ≥0∞) (μ' : σ' → ℝ≥0∞) (x : Q) :
    ∑' r, (if good x r then (c x r)⁻¹ * most h h' good c a (step h μ x r) (step h' μ' x r) else 0) ≤ most h h' good c a μ μ' := by
  have : ∀ r, (if good x r then (c x r)⁻¹ * most h h' good c a (step h μ x r) (step h' μ' x r) else 0) = ⨆ u : {u : Prog Q R Unit // NoDraw u},
        if good x r then (c x r)⁻¹ * worth h h' good c a u (step h μ x r) (step h' μ' x r) else 0 :=
    fun r => by
      by_cases g : good x r
      · simp only [if_pos g, most, ENNReal.mul_iSup]
      · simp [g]
  simp only [this]
  exact tsum_iSup_le fun g => le_iSup (fun u : {u : Prog Q R Unit // NoDraw u} => worth h h' good c a u μ μ') ⟨.ask x fun r => g r, fun r => (g r).2⟩
variable {h h' c}
/-- Bounds for pairs of weights give the bound for their mixtures. -/
theorem below_mix {ι : Type} {κ : ℝ≥0∞} (a : ι → ℝ≥0∞) (u : Prog Q R Unit) :
    ∀ {K K' : ℝ≥0∞} {ν : ι → σ → ℝ≥0∞} {ν' : ι → σ' → ℝ≥0∞} {μ : σ → ℝ≥0∞} {μ' : σ' → ℝ≥0∞}, (∀ i, a i ≠ 0 → K * κ ≤ K' ∧ Below h h' c K u (ν i) (ν' i)) →
      (∀ t, μ t ≤ ∑' i, a i * ν i t) → (∀ t, ∑' i, a i * ν' i t ≤ κ * μ' t) → Below h h' c K' u μ μ' := by
  induction u with
  | ret _ =>
    intro K K' ν ν' μ μ' e l l'
    by_cases z : ∀ i, a i = 0
    · exact (ENNReal.tsum_le_tsum l).trans (by simp [z])
    obtain ⟨j, hj⟩ := not_forall.1 z
    calc ∑' t, μ t ≤ ∑' t, ∑' i, a i * ν i t := ENNReal.tsum_le_tsum l
      _ = ∑' i, a i * ∑' t, ν i t := by rw [ENNReal.tsum_comm]; simp only [ENNReal.tsum_mul_left]
      _ ≤ ∑' i, a i * (K * ∑' t, ν' i t) := ENNReal.tsum_le_tsum fun i => by
          by_cases c : a i = 0
          · simp [c]
          · exact mul_le_mul_right (e i c).2 _
      _ = K * ∑' t, ∑' i, a i * ν' i t := by
          rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]; simp only [ENNReal.tsum_mul_left, mul_left_comm]
      _ ≤ K * ∑' t, κ * μ' t := mul_le_mul_right (ENNReal.tsum_le_tsum l') _
      _ ≤ _ := by rw [ENNReal.tsum_mul_left, ← mul_assoc]; exact mul_le_mul_left (e j hj).1 _
  | draw => intros; trivial
  | ask x k ih =>
    intro K K' ν ν' μ μ' e l l' r
    refine ih r (K := K * c x r) (fun i d => ⟨(mul_right_comm ..).trans_le (mul_le_mul_left (e i d).1 _), (e i d).2 r⟩) (fun t => ?_) fun t => ?_
    · rw [← step_mix]; exact step_le l x r t
    · rw [← step_mix, ← step_mul]; exact step_le l' x r t
/-- **The rule for `Below`.** A step of the first host, with the matched states drawn after it, is within a ratio of a step of the second. -/
theorem below_sim (Rel : σ → ℝ≥0∞ → PMF σ' → Prop) (one : ∀ s K P, Rel s K P → 1 ≤ K)
    (next : ∀ s K P x, Rel s K P → ∃ (B : Type) (p : PMF B) (f : B → R x × σ) (G : B → PMF σ') (κ K' : ℝ≥0∞),
      h x s = p.map f ∧ (∀ b ∈ p.support, K' * κ ≤ K * c x (f b).1 ∧ Rel (f b).2 K' (G b)) ∧
      RatioLe κ (p.bind fun b => (G b).map ((f b).1, ·)) (P.bind (h' x)))
    (u : Prog Q R Unit) : ∀ s K P, Rel s K P → Below h h' c K u (point s) P := by
  induction u with
  | ret _ =>
    intro s K P d
    have := tsum_point s fun _ => 1
    simp only [mul_one] at this
    show ∑' t, point s t ≤ K * ∑' t, P t
    rw [this, P.tsum_coe, mul_one]; exact one s K P d
  | draw => intros; trivial
  | ask x k ih =>
    intro s K P d r
    obtain ⟨B, p, f, G, κ, K', e, rel, ratio⟩ := next s K P x d
    refine below_mix (κ := κ) (K := K') (fun b => p b * ind ((f b).1 = r)) (k r) (ν := fun b => point (f b).2) (ν' := fun b => G b)
      (fun b hb => ?_) (fun t => ?_) fun t => ?_
    · have m := rel b fun z => hb (by rw [z, zero_mul])
      have q : (f b).1 = r := by_contra fun z => hb (by rw [ind_neg z, mul_zero])
      exact ⟨q ▸ m.1, ih r _ _ _ m.2⟩
    · rw [step, tsum_point s fun u => h x u (r, t), e, PMF.map_apply]
      refine ENNReal.tsum_le_tsum fun b => ?_
      split_ifs with c
      · simp [← c, point]
      · exact zero_le
    · refine le_trans (ENNReal.tsum_le_tsum fun b => ?_) (ratio (r, t))
      rw [mul_assoc]
      refine mul_le_mul_right ?_ _
      by_cases c : (f b).1 = r
      · rw [ind_pos c, one_mul, PMF.map_apply]
        exact le_trans (by simp [c]) (ENNReal.le_tsum t)
      · simp [ind_neg c]
end One

section Family
variable {ι α : Type} {Q σ σ' : ι → Type} {R : (i : ι) → Q i → Type}
  (h : (i : ι) → (x : Q i) → σ i → PMF (R i x × σ i)) (h' : (i : ι) → (x : Q i) → σ' i → PMF (R i x × σ' i))
  [Fintype ι] (good : (i : ι) → (x : Q i) → R i x → Prop) (c : (i : ι) → (x : Q i) → R i x → ℝ≥0∞) (X : Set α) (s₀ : (i : ι) → σ i) (s₀' : (i : ι) → σ' i)
include s₀ s₀'
theorem total_costed {a : ℝ} (ha : 1 < a) (hc : ∀ i x r, 1 ≤ c i x r ∧ c i x r ≠ ⊤)
    (p : Prog (Σ i, Q i) (fun x => R x.1 x.2) α) {C : ℝ≥0∞} (few : Costs (fun y r => c y.1 y.2 r) p C)
    (μ : (i : ι) → σ i → ℝ≥0∞) (μ' : (i : ι) → σ' i → ℝ≥0∞) (fin : ∀ i, ∑' t, μ' i t ≠ ⊤)
    (hv : ∀ i, most (h i) (h' i) (good i) (c i) a (μ i) (μ' i) ≠ ⊤) :
    total h good X p μ ^ a ≤ (∏ i, most (h i) (h' i) (good i) (c i) a (μ i) (μ' i)) * C * total h' (fun _ _ _ => True) X p μ' ^ (a - 1) := by
  have a0 : 0 < a := by linarith
  have a1 : 0 < a - 1 := by linarith
  induction p generalizing μ μ' C with
  | ret b =>
    simp only [total, chance]
    split_ifs
    · simp only [mul_one, tsum_prod_pi s₀, tsum_prod_pi s₀']
      refine le_trans ?_ (mul_le_mul_left (le_mul_of_one_le_right' few) _)
      rw [← ENNReal.prod_rpow_of_nonneg a0.le, ← ENNReal.prod_rpow_of_nonneg a1.le, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod' fun i _ => pow_le_of_div ha (fin i) (hv i) (ret_le_most ..)
    · simp [ENNReal.zero_rpow_of_pos a0]
  | draw p k ih =>
    rw [total_draw, total_draw]
    refine (Inter.holder ha (k := fun b => p b * ((∏ i, most (h i) (h' i) (good i) (c i) a (μ i) (μ' i)) * C))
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
    let rest := ∏ j ∈ Finset.univ.erase i, most (h j) (h' j) (good j) (c j) a (μ j) (μ' j)
    let w : R i x → ℝ≥0∞ := fun r => most (h i) (h' i) (good i) (c i) a (step (h i) (μ i) x r) (step (h' i) (μ' i) x r)
    let v : R i x → ℝ≥0∞ := fun r => if good i x r then (c i x r)⁻¹ * w r else 0
    have hs : ∑' r, v r ≤ _ := step_le_most (h i) (h' i) (good i) (c i) a (μ i) (μ' i) x
    refine (Inter.holder ha (k := fun r => v r * (rest * C)) (y := fun r => if True then
      total h' (fun _ _ _ => True) X (k r) (update μ' i (step (h' i) (μ' i) x r)) else 0) fun r => ?_).trans ?_
    · rw [if_pos trivial]
      by_cases g : good i x r
      · have up : ∀ j, j ≠ i → most (h j) (h' j) (good j) (c j) a (update μ i (step (h i) (μ i) x r) j)
            (update μ' i (step (h' i) (μ' i) x r) j) = most (h j) (h' j) (good j) (c j) a (μ j) (μ' j) := fun j e => by
          rw [update_of_ne e, update_of_ne e]
        have vi : v r = (c i x r)⁻¹ * w r := if_pos g
        obtain ⟨C', hm, cm⟩ := few r
        have c0 : (c i x r)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (hc i x r).2
        have le : C' ≤ (c i x r)⁻¹ * C := by
          refine le_trans (le_of_eq ?_) (mul_le_mul_right cm _)
          rw [← mul_assoc, ENNReal.inv_mul_cancel (zero_lt_one.trans_le (hc i x r).1).ne' (hc i x r).2, one_mul]
        rw [if_pos g]
        refine (ih r hm _ (update μ' i (step (h' i) (μ' i) x r)) (fun j => ?_) fun j => ?_).trans ?_
        · by_cases e : j = i
          · subst e; rw [update_self]; exact ne_top_of_le_ne_top (fin j) (step_mass ..)
          · rw [update_of_ne e]; exact fin j
        · by_cases e : j = i
          · subst e; rw [update_self, update_self]
            have := ne_top_of_le_ne_top (hv j) ((ENNReal.le_tsum r).trans hs)
            rw [vi] at this
            exact fun t => this (by rw [show w r = ⊤ from t, ENNReal.mul_top c0])
          · rw [up j e]; exact hv j
        · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self, update_self, vi,
            Finset.prod_congr rfl fun j hj => up j (Finset.ne_of_mem_erase hj)]
          refine mul_le_mul_left ((mul_le_mul_right le _).trans_eq ?_) _
          simp only [w, rest]; ring
      · rw [if_neg g, ENNReal.zero_rpow_of_pos a0]; exact zero_le
    · rw [ENNReal.tsum_mul_right, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc (most ..)]
      gcongr with b
      simp only [if_true, le_refl]
theorem total_below (p : Prog (Σ i, Q i) (fun x => R x.1 x.2) α) {C : ℝ≥0∞} (few : Costs (fun y r => c y.1 y.2 r) p C) (K : ι → ℝ≥0∞)
    (μ : (i : ι) → σ i → ℝ≥0∞) (μ' : (i : ι) → σ' i → ℝ≥0∞) (near : ∀ i u, NoDraw u → Below (h i) (h' i) (c i) (K i) u (μ i) (μ' i)) :
    total h (fun _ _ _ => True) X p μ ≤ (∏ i, K i) * C * total h' (fun _ _ _ => True) X p μ' := by
  induction p generalizing μ μ' C K with
  | ret b =>
    simp only [total, chance]
    split_ifs
    · refine le_trans ?_ (mul_le_mul_left (le_mul_of_one_le_right' few) _)
      simp only [mul_one, tsum_prod_pi s₀, tsum_prod_pi s₀', ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod' fun i _ => near i (.ret ()) trivial
    · simp
  | draw p k ih =>
    rw [total_draw, total_draw, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun b => ?_
    by_cases hb : b ∈ p.support
    · exact (mul_le_mul_right (ih b (few b hb) K μ μ' near) _).trans_eq (mul_left_comm ..)
    · rw [(PMF.apply_eq_zero_iff p b).2 hb, zero_mul]; exact zero_le
  | ask x k ih =>
    obtain ⟨i, x⟩ := x
    rw [total_ask, total_ask, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [if_pos trivial, if_pos trivial]
    obtain ⟨C', hm, cm⟩ := few r
    refine (ih r hm (update K i (K i * c i x r)) _ _ fun j u hu => ?_).trans (mul_le_mul_left ?_ _)
    · by_cases e : j = i
      · subst e; rw [update_self, update_self, update_self]; exact near j (.ask x fun _ => u) (fun _ => hu) r
      · rw [update_of_ne e, update_of_ne e, update_of_ne e]; exact near j u hu
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ K (Finset.mem_univ i), update_self,
        Finset.prod_congr rfl fun j hj => update_of_ne (Finset.ne_of_mem_erase hj) _ K]
      exact (by ring : _ = K i * _ * (c i x r * C')).trans_le (mul_le_mul_right cm _)
end Family

section Many
variable {Q α ι ρ : Type} {R : Q → Type} [Fintype ι] {U σ σ' : Type} {V : U → Type}
  (route : (x : Q) → ρ → Prog (Σ _ : ι, U) (fun y => V y.2) (R x × ρ)) (h : (y : U) → σ → PMF (V y × σ))
  (h' : (y : U) → σ' → PMF (V y × σ')) (t : ρ) (s : σ) (s' : σ') (E : α × ρ → Prop)
/-- Copies of one unit side by side. -/
abbrev copies (ι : Type) {σ : Type} (h : (y : U) → σ → PMF (V y × σ)) := joint (Q := fun _ : ι => U) (σ := fun _ => σ) (R := fun _ => V) fun _ => h
/-- **The charged stage.** -/
theorem costed_stage (good : (y : U) → V y → Prop) (c : (y : U) → V y → ℝ≥0∞) {a F ε : ℝ} (ha : 1 < a) (hF : 1 ≤ F) (hε : 0 ≤ ε)
    (hc : ∀ y r, 1 ≤ c y r ∧ c y r ≠ ⊤) (near : ∀ u, NoDraw u → worth h h' good c a u (point s) (point s') ≤ 1)
    (rare : ∀ D : Prog Q R α, faulty (copies ι h) (fun y r => good y.2 r) (D.serve route t) (fun _ => s) ≤ .ofReal ε)
    (few : ∀ D : Prog Q R α, Costs (fun (y : Σ _ : ι, U) r => c y.2 r) (D.serve route t) (.ofReal F ^ a)) :
    Bounded (run route t E h s) (run route t E h' s') (chain [⟨F, 1 - 1 / a, ε⟩]) := by
  intro D
  have a0 : 0 < a := by linarith
  have F0 : 0 < F := by linarith
  simp only [odds_run, chain]
  have v : most h h' good c a (point s) (point s') ≤ 1 := iSup_le fun u => near u u.2
  have main := total_costed (ι := ι) (Q := fun _ => U) (R := fun _ => V) (fun _ => h) (fun _ => h') (fun _ => good) (fun _ => c)
    {z | E z} (fun _ => s) (fun _ => s') ha (fun _ => hc) _ (few D)
    (fun _ => point s) (fun _ => point s') (fun _ => by simpa using (tsum_point s' fun _ => 1).trans_ne ENNReal.one_ne_top)
    fun _ => ne_top_of_le_ne_top ENNReal.one_ne_top v
  rw [total_point (σ := fun _ => σ), total_point (σ := fun _ => σ')] at main
  replace main := main.trans (mul_le_mul_left (mul_le_of_le_one_left' (Finset.prod_le_one' fun _ _ => v)) _)
  set x := chance (copies ι h) (fun y r => good y.2 r) {z | E z} (D.serve route t) fun _ => s
  set y := chance (copies ι h') (fun _ _ => True) {z | E z} (D.serve route t) fun _ => s'
  have ty : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((chance_plain ..).ge.trans (measure_le_one ..))
  have top := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg a0.le (ENNReal.ofReal_ne_top (r := F))) (ENNReal.rpow_ne_top_of_nonneg (show 0 ≤ a - 1 by linarith) ty)
  have tx : x ≠ ⊤ := fun e => ne_top_of_le_ne_top top main (by rw [e, ENNReal.top_rpow_of_pos a0])
  refine (toReal_le_add_ofReal tx hε ((chance_split (copies ι h) _ _ _ _).trans (add_le_add_right (rare D) x))).trans (add_le_add_left ?_ _)
  have real := ENNReal.toReal_mono top main
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal F0.le] at real
  refine (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg (by positivity) a0).1 (real.trans_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ENNReal.toReal_nonneg, show (1 - 1 / a) * a = a - 1 by field_simp]
/-- **The stage by a ratio.** -/
theorem below_stage (c : (y : U) → V y → ℝ≥0∞) {F : ℝ} (hF : 1 ≤ F) (near : ∀ u, NoDraw u → Below h h' c 1 u (point s) (point s'))
    (few : ∀ D : Prog Q R α, Costs (fun (y : Σ _ : ι, U) r => c y.2 r) (D.serve route t) (.ofReal F)) :
    Bounded (run route t E h s) (run route t E h' s') (chain [⟨F, 1, 0⟩]) := by
  intro D
  simp only [odds_run, chain, Real.rpow_one, add_zero]
  have main := total_below (ι := ι) (Q := fun _ => U) (R := fun _ => V) (fun _ => h) (fun _ => h') (fun _ => c) {z | E z} (fun _ => s) (fun _ => s')
    (D.serve route t) (few D) (fun _ => 1) (fun _ => point s) (fun _ => point s') fun _ => near
  rw [total_point (σ := fun _ => σ), total_point (σ := fun _ => σ'), Finset.prod_const_one, one_mul] at main
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
    ENNReal.one_ne_top ((chance_plain ..).ge.trans (measure_le_one ..)))) main).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
variable {β : Type} (p : Prog (Σ _ : ι, U) (fun y => V y.2) β) (w : σ → ℝ≥0∞) {ε n : ℝ≥0∞}
theorem sum_alone (cap : ∀ r ∈ (lawWith (copies ι h) p fun _ => s).support, ∑ i, w (r.2 i) ≤ n) :
    ∑ i : ι, ε * mean (lawWith h (alone (σ := fun _ => σ) (fun _ => h) i p fun _ => s) s) (fun r => w r.2) ≤ n * ε := by
  rw [← Finset.mul_sum, mul_comm, Finset.sum_congr rfl fun i _ => (ends_alone (σ := fun _ => σ) (fun _ => h) i w p (fun _ => s) (fun _ => s) fun _ _ => rfl).symm]
  refine mul_le_mul_left (le_trans (le_of_eq ?_) (mean_le _ cap)) _
  simp only [mean, Finset.mul_sum]
  exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
/-- **A reply that is not good**, if each unit gives one in proportion to its last weight. -/
theorem faulty_size (good : (y : U) → V y → Prop) (one : ∀ u : Prog U V Unit, faulty h good u s ≤ ε * mean (lawWith h u s) fun r => w r.2)
    (cap : ∀ r ∈ (lawWith (copies ι h) p fun _ => s).support, ∑ i, w (r.2 i) ≤ n) :
    faulty (copies ι h) (fun y r => good y.2 r) p (fun _ => s) ≤ n * ε :=
  (faulty_sum (σ := fun _ => σ) (fun _ => h) (fun _ => good) _ _).trans ((Finset.sum_le_sum fun i _ =>
    (faulty_alone (σ := fun _ => σ) (fun _ => h) (fun _ => good) i _ _ (fun _ => s) fun _ _ => rfl).trans_le (one _)).trans (sum_alone h s p w cap))
/-- **Some unit ends in a set of states**, likewise. -/
theorem ends_size (B : σ → Prop) (one : ∀ u : Prog U V Unit, mean (lawWith h u s) (fun r => ind (B r.2)) ≤ ε * mean (lawWith h u s) fun r => w r.2)
    (cap : ∀ r ∈ (lawWith (copies ι h) p fun _ => s).support, ∑ i, w (r.2 i) ≤ n) :
    mean (lawWith (copies ι h) p fun _ => s) (fun r => ind (∃ i, B (r.2 i))) ≤ n * ε :=
  ((mean_ind_mono _ fun r _ ⟨i, b⟩ => ⟨i, Finset.mem_univ i, b⟩).trans (mean_ind_exists_le Finset.univ _ fun i r => B (r.2 i))).trans
    ((Finset.sum_le_sum fun i _ => (ends_alone (σ := fun _ => σ) (fun _ => h) i (fun z => ind (B z)) _ _ (fun _ => s) fun _ _ => rfl).trans_le (one _)).trans
      (sum_alone h s p w cap))
end Many
end Glaze.Game.Joined.Units
