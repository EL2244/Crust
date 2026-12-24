import Moulin.Proof.Repetition
import Moulin.Proof.Repeat
/-! # One block is close to its simulation, and its accept bits are nearly uncorrelated -/
noncomputable section
namespace Moulin.OneBlock
open Common MeasureTheory ProbabilityTheory Finset Moulin.Rejection
open scoped ENNReal

/-- The uniform mixture of finitely many measures. -/
def mix {B X : Type} [Fintype B] [MeasurableSpace X] (m : B → Measure X) : Measure X :=
  (Fintype.card B : ℝ≥0∞)⁻¹ • ∑ b, m b

lemma mix_apply {B X : Type} [Fintype B] [MeasurableSpace X] (m : B → Measure X) (s : Set X) :
    mix m s = (∑ b, m b s) / Fintype.card B := by
  rw [mix, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]

instance {B X : Type} [Fintype B] [Nonempty B] [MeasurableSpace X] (m : B → Measure X)
    [∀ b, IsProbabilityMeasure (m b)] : IsProbabilityMeasure (mix m) := ⟨by
  rw [mix_apply]
  simp only [measure_univ, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.div_self (by simp) (by simp)⟩

lemma pi_mix {B X : Type} [Fintype B] [Nonempty B] [MeasurableSpace X] (m : B → Measure X)
    [∀ b, IsProbabilityMeasure (m b)] (N : ℕ) :
    Measure.pi (fun _ : Fin N => mix m) = mix fun β : Fin N → B => Measure.pi fun i => m (β i) := by
  refine Measure.pi_eq fun s _ => ?_
  simp only [mix_apply, Measure.pi_pi, ENNReal.div_eq_inv_mul, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
  rw [prod_univ_sum, Fintype.piFinset_univ]

lemma mix_one {B X : Type} [Fintype B] [MeasurableSpace X] (m : (Fin 1 → B) → Measure X) :
    mix m = mix fun b => m fun _ => b := by
  unfold mix
  rw [Fintype.card_congr (Equiv.funUnique (Fin 1) B)]
  congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) B) _ _ fun β =>
    congrArg m (funext fun i => congrArg β (Subsingleton.elim _ _))

variable {A Ω : Type} {k n : ℕ} [MeasurableSpace Ω]

lemma chance_eq (T : Fin n → Test A k) (Z : Environment Ω A k n) (t : ℕ) (S : Set (History Ω k t)) :
    chance T Z t S = mix (fun β => history T Z β t) S := (mix_apply _ _).symm

lemma chance_of (T : Fin n → Test A k) (Z : Environment Ω A k n) (t : ℕ) (S : Set (History Ω k t)) {μ : Measure (History Ω k t)}
    (h : mix (fun β => history T Z β t) = μ) : chance T Z t S = μ S := h ▸ chance_eq T Z t S

lemma chance_one (T : Test A k) (Z : Environment Ω A k 1) (t : ℕ) (S : Set (History Ω k t)) :
    chance (fun _ => T) Z t S = mix (fun b => history (fun _ => T) Z (fun _ => b) t) S :=
  chance_of _ Z t S (mix_one _)

lemma fair_proper {T : Test A k} {B : ℝ} (h : T.Fair B) : Proper T := ⟨h.p_nonneg, h.p_le⟩
lemma ideal_proper {T : Test A k} {B : ℝ} (h : T.Fair B) : Proper T.ideal :=
  ⟨fun a j _ => h.p₀_nonneg a j, fun a _ => (h.p₀_le a).trans (by norm_num)⟩

lemma products [Countable A] {bound : ℕ → ℕ → ℝ≥0∞ → ℝ≥0∞} {cap : ℕ → Prop} (H : Bounded k bound cap) {T : Test A k}
    {B : ℝ} (h0 : 0 < B) (h1 : B ≤ 0.06273) (hT : T.Fair B) (Z : Environment Ω A k 1) (t N : ℕ) (hN : cap (N * 4))
    (E : Set (Fin N → History Ω k t)) (hE : MeasurableSet E) :
    Measure.pi (fun _ => mix fun b => history (fun _ => T) Z (fun _ => b) t) E ≤
      bound N (N * 4) (Measure.pi (fun _ => mix fun b => history (fun _ => T.ideal) Z (fun _ => b) t) E) := by
  obtain ⟨Ω', _, Z', t', φ, hφ, h⟩ := exists_repeat Z t N
  have key : ∀ T' : Test A k, Proper T' → Measure.pi (fun _ => mix fun b => history (fun _ => T') Z (fun _ => b) t) E =
      chance (fun _ => T') Z' t' (φ ⁻¹' E) := fun T' hT' => by
    have := fun b => history_prob hT' Z (fun _ => b) t
    rw [pi_mix, chance_eq, mix_apply, mix_apply]
    congr 1
    exact sum_congr rfl fun β _ => by rw [← h T' hT' β, Measure.map_apply hφ hE]
  rw [key T (fair_proper hT), key _ (ideal_proper hT)]
  exact H A Ω' N (fun _ => T) (fun _ => B) (fun _ => ⟨h0, h1, hT⟩) Z' t' (N * 4) hN
    (fun h => (card_le_univ _).trans (by simp)) _ (hφ hE)

lemma close (H : Numbers k) : Close k := by
  intro A Ω _ _ T B h0 h1 hT Z t S hS
  have := fun b => history_prob (fair_proper hT) Z (fun _ => b) t
  have := fun b => history_prob (ideal_proper hT) Z (fun _ => b) t
  obtain ⟨μ, hμ⟩ : ∃ μ, (mix fun b => history (fun _ => T) Z (fun _ => b) t) = μ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, (mix fun b => history (fun _ => T.ideal) Z (fun _ => b) t) = ν := ⟨_, rfl⟩
  have : IsProbabilityMeasure μ := hμ ▸ inferInstance
  have : IsProbabilityMeasure ν := hν ▸ inferInstance
  rw [chance_of _ Z t S ((mix_one _).trans hμ), chance_of _ Z t S ((mix_one _).trans hν)]
  refine gap_of (repetition_holds _ μ ν (2 ^ 62) (fun ε => 1034 / 1000 * ε ^ (511 / 512 : ℝ) + 1 / 2 ^ 135)
    (fun x y hxy => ?_) (fun E hE => hμ ▸ hν ▸ products H.2 h0 h1 hT Z t (2 ^ 62) (by norm_num) E hE) S hS)
  dsimp only
  gcongr

/-- The environment that uses two attempts of one block, with fixed actions. -/
def pair (a a' : A) {j j' : Fin 4} (hj : j ≠ j') (k : ℕ) : Environment Unit A k 1 where
  coins := Measure.dirac ()
  prob := inferInstance
  σ t _ := if t = 0 then some (0, j, a) else if t = 1 then some (0, j', a') else none
  measurable _ _ := MeasurableSet.const _
  once t h i j₀ a₀ e := by
    rcases t with _ | _ | t
    · simp [used]
    · simp only [zero_add, one_ne_zero, if_false, if_true, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      simp [used, hj.symm]
    · simp at e

lemma pair_apply [Countable A] {T : Test A k} (hT : Proper T) (a a' : A) {j j' : Fin 4} (hj : j ≠ j') (b : Block)
    (s s' : Set (Fin (k + 1))) :
    history (fun _ => T) (pair a a' hj k) (fun _ => b) 2 {h | (h.2 0).1 ∈ s ∧ (h.2 1).1 ∈ s'} =
      T.attempt a (b.nonce j) (Prod.fst ⁻¹' s) * T.attempt a' (b.nonce j') (Prod.fst ⁻¹' s') := by
  have := history_prob hT (pair a a' hj k) (fun _ => b)
  have := hT.attempt a (b.nonce j)
  have := hT.attempt a' (b.nonce j')
  have m : ∀ {t} (i : Fin t) (s : Set (Fin (k + 1))), MeasurableSet {h : History Unit k t | (h.2 i).1 ∈ s} :=
    fun i s => (by fun_prop : Measurable fun h : History Unit k _ => (h.2 i).1) MeasurableSet.of_discrete
  have k0 : stepK T (pair a a' hj k) (fun _ => b) 0 = Kernel.const _ (T.attempt a (b.nonce j)) :=
    Kernel.ext fun h => by rw [stepK_apply]; simp [pair, respond]
  have k1 : stepK T (pair a a' hj k) (fun _ => b) 1 = Kernel.const _ (T.attempt a' (b.nonce j')) :=
    Kernel.ext fun h => by rw [stepK_apply]; simp [pair, respond]
  have e1 : extend ⁻¹' {h : History Unit k 2 | (h.2 0).1 ∈ s ∧ (h.2 1).1 ∈ s'} =
      {h : History Unit k 1 | (h.2 0).1 ∈ s} ×ˢ (Prod.fst ⁻¹' s') := rfl
  have e0 : extend ⁻¹' {h : History Unit k 1 | (h.2 0).1 ∈ s} = Set.univ ×ˢ (Prod.fst ⁻¹' s) := by
    ext p; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  have m2 : MeasurableSet {h : History Unit k 2 | (h.2 0).1 ∈ s ∧ (h.2 1).1 ∈ s'} := (m 0 s).inter (m 1 s')
  rw [history_succ hT, k1, Measure.compProd_const, Measure.map_apply measurable_extend m2, e1,
    Measure.prod_prod, history_succ hT, k0, Measure.compProd_const, Measure.map_apply measurable_extend (m 0 s), e0,
    Measure.prod_prod, measure_univ, one_mul]

lemma attempt_pass {T : Test A k} (hT : Proper T) (a : A) (x : Pair) :
    T.attempt a x (Prod.fst ⁻¹' {o | o ≠ 0}) = ENNReal.ofReal (∑ o, T.p a o x) := by
  classical
  rw [attempt_apply, ENNReal.ofReal_sum_of_nonneg fun j _ => hT.1 a j x]
  simp [Fin.succ_ne_zero]

lemma toReal_mean {B : Type} [Fintype B] (f : B → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ((∑ b, ENNReal.ofReal (f b)) / Fintype.card B).toReal = (∑ b, f b) / Fintype.card B := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => hf b, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (sum_nonneg fun b _ => hf b), ENNReal.toReal_natCast]

lemma mean_const {B : Type} [Fintype B] [Nonempty B] (c : ℝ) : (∑ _ : B, c) / Fintype.card B = c := by
  have : (Fintype.card B : ℝ) ≠ 0 := by simp
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ this]

lemma pair_chance [Countable A] {T : Test A k} (hT : Proper T) (a a' : A) {j j' : Fin 4} (hj : j ≠ j') :
    (chance (fun _ => T) (pair a a' hj k) 2 {h | (h.2 0).1 ∈ {o | o ≠ 0} ∧ (h.2 1).1 ∈ {o | o ≠ 0}}).toReal =
      mean (fun β => passes T a j β * passes T a' j' β) ∧
    (chance (fun _ => T) (pair a a' hj k) 2 {h | (h.2 0).1 ∈ {o | o ≠ 0} ∧ (h.2 1).1 ∈ Set.univ}).toReal =
      mean (passes T a j) := by
  have h0 : ∀ a j b, 0 ≤ passes T a j b := fun a j b => sum_nonneg fun o _ => hT.1 a o _
  constructor
  · rw [chance_one, mix_apply, mean, ← toReal_mean _ fun b => mul_nonneg (h0 a j b) (h0 a' j' b),
      sum_congr rfl fun b _ => ?_]
    rw [pair_apply hT, attempt_pass hT, attempt_pass hT, ENNReal.ofReal_mul (h0 a j b), passes, passes]
  · rw [chance_one, mix_apply, mean, ← toReal_mean _ (h0 a j), sum_congr rfl fun b _ => ?_]
    have := hT.attempt a' (b.nonce j')
    rw [pair_apply hT, attempt_pass hT, Set.preimage_univ, measure_univ, mul_one, passes]

lemma acceptBits (H : Close k) : AcceptBits k := by
  intro A _ T B h0 h1 hT
  have hm : ∀ s s' : Set (Fin (k + 1)), MeasurableSet {h : History Unit k 2 | (h.2 0).1 ∈ s ∧ (h.2 1).1 ∈ s'} :=
    fun s s' => ((by fun_prop : Measurable fun h : History Unit k 2 => (h.2 0).1) MeasurableSet.of_discrete).inter
      ((by fun_prop : Measurable fun h : History Unit k 2 => (h.2 1).1) MeasurableSet.of_discrete)
  have hp : ∀ a j b, passes T.ideal a j b = ∑ o, T.p₀ a o := fun _ _ _ => rfl
  have one : ∀ a a' (j j' : Fin 4), j ≠ j' → |mean (passes T a j) - ∑ o, T.p₀ a o| ≤ gap := fun a a' j j' hj => by
    have := H A Unit T B h0 h1 hT (pair a a' hj k) 2 _ (hm {o | o ≠ 0} Set.univ)
    rwa [(pair_chance (fair_proper hT) a a' hj).2, (pair_chance (ideal_proper hT) a a' hj).2, mean, mean,
      funext (hp a j), mean_const, ← mean] at this
  intro a a' j j' hj
  refine ⟨one a a' j j' hj, ?_⟩
  have two := H A Unit T B h0 h1 hT (pair a a' hj k) 2 _ (hm {o | o ≠ 0} {o | o ≠ 0})
  rw [(pair_chance (fair_proper hT) a a' hj).1, (pair_chance (ideal_proper hT) a a' hj).1] at two
  simp only [hp] at two
  rw [show mean (fun _ => (∑ o, T.p₀ a o) * ∑ o, T.p₀ a' o) = _ from mean_const _] at two
  have h1 := one a a' j j' hj
  have h2 := one a' a j' j hj.symm
  have g0 : 0 ≤ ∑ o, T.p₀ a o := sum_nonneg fun o _ => hT.p₀_nonneg a o
  have g0' : 0 ≤ ∑ o, T.p₀ a' o := sum_nonneg fun o _ => hT.p₀_nonneg a' o
  have g1 := hT.p₀_le a
  have g1' := hT.p₀_le a'
  have hg : gap ≤ 0.1 := by unfold gap; norm_num
  generalize mean (passes T a j) = m at *
  generalize mean (passes T a' j') = m' at *
  generalize mean (fun β => passes T a j β * passes T a' j' β) = w at *
  generalize ∑ o, T.p₀ a o = g at *
  generalize ∑ o, T.p₀ a' o = g' at *
  have e : w - m * m' = (w - g * g') - (m * (m' - g') + g' * (m - g)) := by ring
  have hm1 : |m| ≤ 1 := by rw [abs_le] at h1 ⊢; constructor <;> linarith [h1.1, h1.2]
  have hg1 : |g'| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have b1 : |m * (m' - g')| ≤ gap := by rw [abs_mul]; nlinarith [abs_nonneg m, abs_nonneg (m' - g')]
  have b2 : |g' * (m - g)| ≤ gap := by rw [abs_mul]; nlinarith [abs_nonneg g', abs_nonneg (m - g)]
  rw [e]
  linarith [abs_sub (w - g * g') (m * (m' - g') + g' * (m - g)), abs_add_le (m * (m' - g')) (g' * (m - g))]

lemma realTest (H : AcceptBits 1) (hF : Verdict.Fair) : RealTest := fun ρ hρ s hs a a' j j' hj => by
  have hB : 0 < ρ.B ∧ ρ.B ≤ 0.06273 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl <;> norm_num [Row.small, Row.large]
  have := H _ _ _ hB.1 hB.2 (hF ρ hρ s hs) a a' j j' hj
  rwa [Fin.sum_univ_one] at this
end Moulin.OneBlock
