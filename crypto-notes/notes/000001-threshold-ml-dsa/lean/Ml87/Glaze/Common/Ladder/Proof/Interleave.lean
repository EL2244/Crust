import Ml87.Glaze.Common.Ladder.Proof.InterleaveBase
-- A copy of `Common.Ladder.Proof.Interleave`, cut to what is used here, with no constant changed.
/-! # Interleaved sessions: the potential of one session, and the induction on the adversary -/
noncomputable section
namespace Common.Ladder.Inter
open Classical Finset Function
open scoped ENNReal

section One
variable {Q σ σ' : Type} {R : Q → Type}
/-- The weights on states after the call `x` has been answered by `r`. -/
def step (h : (x : Q) → σ → PMF (R x × σ)) (μ : σ → ℝ≥0∞) (x : Q) (r : R x) : σ → ℝ≥0∞ :=
  fun t => ∑' u, μ u * h x u (r, t)
theorem step_mass (h : (x : Q) → σ → PMF (R x × σ)) (μ : σ → ℝ≥0∞) (x : Q) (r : R x) :
    ∑' t, step h μ x r t ≤ ∑' u, μ u := by
  simp only [step]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_of_le_one_right' ?_
  rw [← (h x u).tsum_coe]
  exact ENNReal.tsum_comp_le_tsum_of_injective (Prod.mk_right_injective r) _
variable (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → σ' → PMF (R x × σ')) (good : (x : Q) → R x → Prop) (a : ℝ)
/-- The sum over the good continuations that a program with no draw can meet. -/
def val : Prog Q R Unit → (σ → ℝ≥0∞) → (σ' → ℝ≥0∞) → ℝ≥0∞
  | .ret _, μ, μ' => (∑' t, μ t) ^ a / (∑' t, μ' t) ^ (a - 1)
  | .draw .., _, _ => 0
  | .ask x k, μ, μ' => ∑' r, if good x r then val (k r) (step h μ x r) (step h' μ' x r) else 0
instance : Nonempty {u : Prog Q R Unit // NoDraw u} := ⟨⟨.ret (), trivial⟩⟩
/-- The potential: the best value over all strategies for the rest of the session. -/
def pot (μ : σ → ℝ≥0∞) (μ' : σ' → ℝ≥0∞) : ℝ≥0∞ := ⨆ u : {u : Prog Q R Unit // NoDraw u}, val h h' good a u μ μ'
theorem ret_le_pot (μ : σ → ℝ≥0∞) (μ' : σ' → ℝ≥0∞) : (∑' t, μ t) ^ a / (∑' t, μ' t) ^ (a - 1) ≤ pot h h' good a μ μ' :=
  le_iSup (fun u : {u : Prog Q R Unit // NoDraw u} => val h h' good a u μ μ') ⟨.ret (), trivial⟩
theorem step_le_pot (μ : σ → ℝ≥0∞) (μ' : σ' → ℝ≥0∞) (x : Q) :
    ∑' r, (if good x r then pot h h' good a (step h μ x r) (step h' μ' x r) else 0) ≤ pot h h' good a μ μ' := by
  have : ∀ r, (if good x r then pot h h' good a (step h μ x r) (step h' μ' x r) else 0) =
      ⨆ u : {u : Prog Q R Unit // NoDraw u}, if good x r then val h h' good a u (step h μ x r) (step h' μ' x r) else 0 :=
    fun r => by split_ifs <;> simp [pot]
  simp only [this]
  exact tsum_iSup_le fun g =>
    le_iSup (fun u : {u : Prog Q R Unit // NoDraw u} => val h h' good a u μ μ') ⟨.ask x fun r => g r, fun r => (g r).2⟩

/-- The host that lists calls and answers. -/
def lister : (x : Q) → List (Σ x, R x) → Prog Q R (R x × List (Σ x, R x)) :=
  fun x l => (fun r => (r, ⟨x, r⟩ :: l)) <$> call x
theorem serve_ask {α : Type} (x : Q) (k : R x → Prog Q R α) (l : List (Σ x, R x)) :
    (Prog.ask x k).serve lister l = .ask x fun r => (k r).serve lister (⟨x, r⟩ :: l) := rfl
/-- The mass of the transcript `t`, from the weights `μ` and the list `l` so far. -/
def mass (u : Prog Q R Unit) (μ : σ → ℝ≥0∞) (l t : List (Σ x, R x)) : ℝ≥0∞ :=
  ∑' s, μ s * ((lawWith h (u.serve lister l) s).map (·.1.2)) t
theorem mass_ret (μ : σ → ℝ≥0∞) (l t : List (Σ x, R x)) :
    mass h (.ret ()) μ l t = if t = l then ∑' s, μ s else 0 := by
  simp only [mass, Prog.serve, lawWith, PMF.pure_map, PMF.pure_apply]
  split_ifs <;> simp
theorem mass_ask (x : Q) (k : R x → Prog Q R Unit) (μ : σ → ℝ≥0∞) (l t : List (Σ x, R x)) :
    mass h (.ask x k) μ l t = ∑' r, mass h (k r) (step h μ x r) (⟨x, r⟩ :: l) t := by
  simp only [mass, serve_ask, lawWith, PMF.map_bind, PMF.bind_apply, step, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right,
    ENNReal.tsum_prod']
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc]
theorem mass_suffix {u : Prog Q R Unit} (hu : NoDraw u) {μ : σ → ℝ≥0∞} {l t : List (Σ x, R x)} (ht : ¬ l <:+ t) :
    mass h u μ l t = 0 := by
  induction u generalizing μ l with
  | ret a => rw [mass_ret, if_neg fun e : t = l => ht (e ▸ List.suffix_rfl)]
  | draw p k ih => exact hu.elim
  | ask x k ih =>
    rw [mass_ask, ENNReal.tsum_eq_zero]
    exact fun r => ih r (hu r) fun e => ht ((List.suffix_cons _ _).trans e)
theorem val_le (ha : 1 < a) {u : Prog Q R Unit} (hu : NoDraw u) (μ : σ → ℝ≥0∞) (μ' : σ' → ℝ≥0∞) (l : List (Σ x, R x))
    (hl : ∀ e ∈ l, good e.1 e.2) : val h h' good a u μ μ' ≤
      ∑' t, if ∀ e ∈ t, good e.1 e.2 then mass h u μ l t ^ a / mass h' u μ' l t ^ (a - 1) else 0 := by
  have a0 : 0 < a := by linarith
  induction u generalizing μ μ' l with
  | ret b =>
    refine le_trans ?_ (ENNReal.le_tsum l)
    rw [if_pos hl, mass_ret, mass_ret, if_pos rfl, if_pos rfl]; rfl
  | draw p k ih => exact hu.elim
  | ask x k ih =>
    calc val h h' good a (.ask x k) μ μ' ≤ ∑' r, ∑' t, if ∀ e ∈ t, good e.1 e.2 then
          mass h (k r) (step h μ x r) (⟨x, r⟩ :: l) t ^ a / mass h' (k r) (step h' μ' x r) (⟨x, r⟩ :: l) t ^ (a - 1) else 0 := by
          refine ENNReal.tsum_le_tsum fun r => ?_
          split_ifs with g
          · exact ih r (hu r) _ _ _ (List.forall_mem_cons.2 ⟨g, hl⟩)
          · exact zero_le
      _ ≤ _ := by
          rw [ENNReal.tsum_comm]
          refine ENNReal.tsum_le_tsum fun t => ?_
          split_ifs with g
          · by_cases e : ∃ r, (⟨x, r⟩ :: l : List (Σ x, R x)) <:+ t
            · obtain ⟨r, hr⟩ := e
              have other : ∀ r', r' ≠ r → ¬ (⟨x, r'⟩ :: l : List (Σ x, R x)) <:+ t := fun r' ne hr' => by
                have := (List.suffix_of_suffix_length_le hr' hr (by simp)).eq_of_length (by simp)
                simp only [List.cons.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, and_true] at this
                exact ne this
              rw [mass_ask, mass_ask, tsum_eq_single r fun r' ne => mass_suffix h (hu r') (other r' ne),
                tsum_eq_single r fun r' ne => mass_suffix h' (hu r') (other r' ne), tsum_eq_single r fun r' ne => by
                  rw [mass_suffix h (hu r') (other r' ne), ENNReal.zero_rpow_of_pos a0, ENNReal.zero_div]]
            · rw [ENNReal.tsum_eq_zero.2 fun r => by
                rw [mass_suffix h (hu r) fun c => e ⟨r, c⟩, ENNReal.zero_rpow_of_pos a0, ENNReal.zero_div]]
              exact zero_le
          · simp
theorem pot_le (ha : 1 < a) (s : σ) (s' : σ') {r : ℝ≥0∞}
    (hr : ∀ u, NoDraw u → renyiOn {t | ∀ e ∈ t, good e.1 e.2} a (transcript h s u) (transcript h' s' u) ≤ r) :
    pot h h' good a (point s) (point s') ≤ r := by
  refine iSup_le fun u => (val_le h h' good a ha u.2 _ _ [] (by simp)).trans (le_of_eq_of_le ?_ (hr u u.2))
  simp only [mass, tsum_point]
  exact tsum_congr fun t => by simp only [Set.mem_ofPred_eq]; congr!

/-- The probability that the result lies in `X` and all replies are good. -/
def chance {α : Type} (X : Set α) : Prog Q R α → σ → ℝ≥0∞
  | .ret b, _ => if b ∈ X then 1 else 0
  | .draw p k, s => ∑' b, p b * chance X (k b) s
  | .ask x k, s => ∑' y, h x s y * if good x y.1 then chance X (k y.1) y.2 else 0
theorem chance_logged {α : Type} (X : Set α) (p : Prog Q R α) (s : σ) (l : List (Σ x, R x)) :
    (lawWith h (p.serve lister l) s).toOuterMeasure {y | y.1.1 ∈ X ∧ ∀ e ∈ y.1.2, good e.1 e.2} =
      if ∀ e ∈ l, good e.1 e.2 then chance h good X p s else 0 := by
  induction p generalizing s l with
  | ret b =>
    simp only [Prog.serve, lawWith, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, chance]
    by_cases c : b ∈ X <;> by_cases d : ∀ e ∈ l, good e.1 e.2 <;> simp only [c, d, true_and, false_and, if_true, if_false, ite_self]
  | draw p k ih =>
    simp only [Prog.serve, lawWith, PMF.toOuterMeasure_bind_apply, ih, chance]
    split_ifs <;> simp
  | ask x k ih =>
    simp only [serve_ask, lawWith, PMF.toOuterMeasure_bind_apply, ih, chance, List.forall_mem_cons]
    by_cases d : ∀ e ∈ l, good e.1 e.2
    · simp only [if_pos d, and_iff_left d]
    · simp [d]
theorem chance_plain {α : Type} (X : Set α) (p : Prog Q R α) (s : σ) :
    (lawWith h p s).toOuterMeasure {y | y.1 ∈ X} = chance h (fun _ _ => True) X p s := by
  induction p generalizing s with
  | ret b => simp only [lawWith, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, chance]
  | draw p k ih => simp only [lawWith, PMF.toOuterMeasure_bind_apply, ih, chance]
  | ask x k ih => simp only [lawWith, PMF.toOuterMeasure_bind_apply, ih, chance, if_true]
end One

section Many
variable {ι : Type} [Fintype ι] {Q σ σ' : ι → Type} {R : (i : ι) → Q i → Type} {α : Type}
variable (h : (i : ι) → (x : Q i) → σ i → PMF (R i x × σ i)) (h' : (i : ι) → (x : Q i) → σ' i → PMF (R i x × σ' i))
  (good : (i : ι) → (x : Q i) → R i x → Prop) (X : Set α)
/-- The same probability, from a product of weights on the sessions' states. -/
def total (p : Prog (Σ i, Q i) (fun x => R x.1 x.2) α) (μ : (i : ι) → σ i → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' s : (i : ι) → σ i, (∏ i, μ i (s i)) * chance (joint h) (fun x => good x.1 x.2) X p s
theorem total_draw {β : Type} (p : PMF β) (k : β → Prog (Σ i, Q i) (fun x => R x.1 x.2) α) (μ : (i : ι) → σ i → ℝ≥0∞) :
    total h good X (.draw p k) μ = ∑' b, p b * total h good X (k b) μ := by
  simp only [total, chance, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_left_comm]
theorem total_ask (i : ι) (x : Q i) (k : R i x → Prog (Σ i, Q i) (fun x => R x.1 x.2) α) (μ : (i : ι) → σ i → ℝ≥0∞) :
    total h good X (.ask ⟨i, x⟩ k) μ =
      ∑' r, if good i x r then total h good X (k r) (update μ i (step (h i) (μ i) x r)) else 0 := by
  have e : ∀ s, chance (joint h) (fun x => good x.1 x.2) X (.ask ⟨i, x⟩ k) s = ∑' r, ∑' t, h i x (s i) (r, t) *
      if good i x r then chance (joint h) (fun x => good x.1 x.2) X (k r) (update s i t) else 0 := fun s => by
    rw [chance, joint, PMF.monad_map_eq_map, tsum_map_mul, ENNReal.tsum_prod']
  simp only [total, e]
  simp only [← ENNReal.tsum_mul_left (a := ∏ i, μ i _)]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  split_ifs with g
  · simp only [ENNReal.tsum_mul_left]
    exact tsum_update μ i (fun u t => h i x u (r, t)) _
  · simp

theorem total_le {a : ℝ} (ha : 1 < a) (s₀ : (i : ι) → σ i) (s₀' : (i : ι) → σ' i)
    (p : Prog (Σ i, Q i) (fun x => R x.1 x.2) α) (μ : (i : ι) → σ i → ℝ≥0∞) (μ' : (i : ι) → σ' i → ℝ≥0∞)
    (fin : ∀ i, ∑' t, μ' i t ≠ ⊤) (hv : ∀ i, pot (h i) (h' i) (good i) a (μ i) (μ' i) ≠ ⊤) :
    total h good X p μ ^ a ≤
      (∏ i, pot (h i) (h' i) (good i) a (μ i) (μ' i)) * total h' (fun _ _ _ => True) X p μ' ^ (a - 1) := by
  have a0 : 0 < a := by linarith
  have a1 : 0 < a - 1 := by linarith
  induction p generalizing μ μ' with
  | ret b =>
    simp only [total, chance]
    split_ifs
    · simp only [mul_one, tsum_prod_pi s₀, tsum_prod_pi s₀']
      rw [← ENNReal.prod_rpow_of_nonneg a0.le, ← ENNReal.prod_rpow_of_nonneg a1.le, ← prod_mul_distrib]
      exact prod_le_prod' fun i _ => pow_le_of_div ha (fin i) (hv i) (ret_le_pot ..)
    · simp [ENNReal.zero_rpow_of_pos a0]
  | draw p k ih =>
    rw [total_draw, total_draw]
    refine (holder ha (k := fun b => p b * ∏ i, pot (h i) (h' i) (good i) a (μ i) (μ' i))
      (y := fun b => p b * total h' (fun _ _ _ => True) X (k b) μ') fun b => ?_).trans_eq ?_
    · rw [ENNReal.mul_rpow_of_nonneg _ _ a0.le, ENNReal.mul_rpow_of_nonneg _ _ a1.le, mul_mul_mul_comm]
      refine mul_le_mul' (le_of_eq ?_) (ih b μ μ' fin hv)
      rw [← ENNReal.rpow_one (p b), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith)]
      congr 1; ring
    · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    obtain ⟨i, x⟩ := x
    rw [total_ask, total_ask]
    let rest := ∏ j ∈ univ.erase i, pot (h j) (h' j) (good j) a (μ j) (μ' j)
    let v : R i x → ℝ≥0∞ := fun r =>
      if good i x r then pot (h i) (h' i) (good i) a (step (h i) (μ i) x r) (step (h' i) (μ' i) x r) else 0
    have hs : ∑' r, v r ≤ _ := step_le_pot (h i) (h' i) (good i) a (μ i) (μ' i) x
    refine (holder ha (k := fun r => v r * rest) (y := fun r => if True then
      total h' (fun _ _ _ => True) X (k r) (update μ' i (step (h' i) (μ' i) x r)) else 0) fun r => ?_).trans ?_
    · rw [if_pos trivial]
      by_cases g : good i x r
      · have up : ∀ j, j ≠ i → pot (h j) (h' j) (good j) a (update μ i (step (h i) (μ i) x r) j)
            (update μ' i (step (h' i) (μ' i) x r) j) = pot (h j) (h' j) (good j) a (μ j) (μ' j) := fun j e => by
          rw [update_of_ne e, update_of_ne e]
        have vi : v r = pot (h i) (h' i) (good i) a (step (h i) (μ i) x r) (step (h' i) (μ' i) x r) := if_pos g
        rw [if_pos g]
        refine (ih r _ (update μ' i (step (h' i) (μ' i) x r)) (fun j => ?_) fun j => ?_).trans_eq ?_
        · by_cases e : j = i
          · subst e; rw [update_self]; exact ne_top_of_le_ne_top (fin j) (step_mass ..)
          · rw [update_of_ne e]; exact fin j
        · by_cases e : j = i
          · subst e; rw [update_self, update_self, ← vi]; exact ne_top_of_le_ne_top (hv j) ((ENNReal.le_tsum r).trans hs)
          · rw [up j e]; exact hv j
        · rw [← mul_prod_erase _ _ (mem_univ i), update_self, update_self, vi]
          congr 2
          exact prod_congr rfl fun j hj => up j (ne_of_mem_erase hj)
      · rw [if_neg g, ENNReal.zero_rpow_of_pos a0]; exact zero_le
    · rw [ENNReal.tsum_mul_right, ← mul_prod_erase _ _ (mem_univ i)]
      gcongr with b
      simp only [if_true, le_refl]
theorem total_point (p : Prog (Σ i, Q i) (fun x => R x.1 x.2) α) (s : (i : ι) → σ i) :
    total h good X p (fun i => point (s i)) = chance (joint h) (fun x => good x.1 x.2) X p s := by
  simp only [total, prod_point, tsum_point]
theorem chance_le {a : ℝ} (ha : 1 < a) (s : (i : ι) → σ i) (s' : (i : ι) → σ' i) {r : ι → ℝ≥0∞} (hr : ∀ i, r i ≠ ⊤)
    (p : Prog (Σ i, Q i) (fun x => R x.1 x.2) α) (H : ∀ i u, NoDraw u →
      renyiOn {t | ∀ e ∈ t, good i e.1 e.2} a (transcript (h i) (s i) u) (transcript (h' i) (s' i) u) ≤ r i) :
    chance (joint h) (fun x => good x.1 x.2) X p s ^ a ≤ (∏ i, r i) * chance (joint h') (fun _ _ => True) X p s' ^ (a - 1) := by
  have v := fun i => pot_le (h i) (h' i) (good i) a ha (s i) (s' i) (H i)
  have := total_le h h' good X ha s s' p (fun i => point (s i)) (fun i => point (s' i))
    (fun i => by simpa using (tsum_point (s' i) fun _ => 1).trans_ne ENNReal.one_ne_top)
    fun i => ne_top_of_le_ne_top (hr i) (v i)
  rw [total_point, total_point] at this
  exact this.trans (mul_le_mul' (prod_le_prod' fun i _ => v i) le_rfl)
end Many
end Inter

theorem interleaved : Interleaved := by
  intro ι _ Q σ σ' R h h' s s' a r α p X ha hr
  refine ⟨fun good H => ?_, fun H => ?_⟩
  · rw [logged]
    erw [Inter.chance_logged (joint h) (fun x => good x.1 x.2) X p s []]
    rw [if_pos (by simp), Inter.chance_plain]
    exact Inter.chance_le h h' good X ha s s' hr p H
  · rw [Inter.chance_plain, Inter.chance_plain]
    exact Inter.chance_le h h' (fun _ _ _ => True) X ha s s' hr p fun i u hu => by simpa [renyiOn, renyi] using H i u hu
end Common.Ladder
