import LowerBounds.Reject.AnyLaw.Witness.Box
/-! # A local test on the integers meets the three bounds

Each party keeps its state when its response lies in `1, …, m`. A kept response is uniform there under both key parts, so
the simulation is exact. The test runs once as a chance on all states, and once as messages in turn. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Witness
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal

/-- All parties keep exactly the inner responses. -/
def cut (T m : ℕ) (cap : ℤ → ℝ≥0) : Test T Unit Bool ℤ where
  toParties := box T m cap
  acc d x := ∏ i, inner m ((box T m cap).response d (x i))

/-- The parties say in turn whether their responses are inner. The protocol stops at the first refusal. -/
def turns (T m : ℕ) (cap : ℤ → ℝ≥0) : Plain T Unit Bool ℤ Unit Bool where
  toParties := box T m cap
  coins _ := Measure.dirac ()
  next _ tr := if h : tr.length < T ∧ tr = List.replicate tr.length true then some ⟨tr.length, h.1⟩ else none
  send _ d _ p := decide (inner m ((box T m cap).response d p.1) = 1)
  verdict _ tr := decide (tr = List.replicate T true)

variable {T m : ℕ} {cap : ℤ → ℝ≥0}

theorem inner_le (z : ℤ) : inner m z ≤ 1 := by unfold inner; split_ifs <;> simp

theorem prod_inner (r : Fin T → ℤ) : ∏ i, inner m (r i) = if ∀ i, inner m (r i) = 1 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold inner at hi ⊢
    split_ifs at hi ⊢ <;> simp_all

/-- The exact simulation: the density of an inner response, on the tuples `r` of responses that all keep. -/
def sim (m : ℕ) (cap : ℤ → ℝ≥0) (r : Fin T → ℤ) : ℝ≥0 := 1 / (m + 1) * ((∏ i, inner m (r i)) * cap (∑ i, r i))

theorem piece_sim (j : Fin T) (u : Bool) (r : Fin T → ℤ) :
    (box T m cap).piece j () (r j - (box T m cap).shift () u) * ((∏ i, inner m (r i)) * cap (∑ i, r i)) = sim m cap r := by
  rw [sim, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [← mul_assoc]
  rw [piece_inner]
  congr 2; ring

theorem cut_ok (hc : ∀ z, cap z ≤ 1) : (cut T m cap).Ok :=
  ⟨box_ok hc, measurable_of_countable _, fun _ _ => Finset.prod_le_one' fun _ _ => inner_le _⟩

theorem cut_pass (hc : ∀ z, cap z ≤ 1) : (cut T m cap).passHonest = value T m cap := by
  change ∫⁻ d, _ ∂Measure.dirac () = _
  rw [lintegral_dirac, play_honest (cut_ok hc).1]
  exact mean_inner hc

theorem cut_error (j : Fin T) (B : Fin T → Unit → Set (Bool × ℤ)) :
    (cut T m cap).simError j B (fun p => sim m cap (update (fun i => (box T m cap).response () (p.2.1 i)) j p.2.2)) = 0 := by
  have e : ∀ (x : Fin T → Bool × ℤ) u z, (cut T m cap).density j () (fun s => (cut T m cap).both () (update x j s)) u z =
      sim m cap (update (fun i => (box T m cap).response () (x i)) j z) := fun x u z => by
    have h : (fun i => (box T m cap).response () (update x j (u, z - (box T m cap).shift () u) i)) =
        update (fun i => (box T m cap).response () (x i)) j z := by
      ext i
      by_cases hi : i = j
      · subst hi; simp [Parties.response]
      · simp [hi]
    rw [← piece_sim j u, update_self, ← h, NNReal.coe_mul]
    rfl
  simp [Test.simError, e, hell_self]

theorem kept_of_run (x : Fin T → (Bool × ℤ) × Unit) (t k : ℕ) (h : (turns T m cap).run () x t = List.replicate k true)
    (i : Fin T) (hi : i.val < k) : inner m ((box T m cap).response () (x i).1) = 1 := by
  induction t generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => simp [Plain.run, List.replicate_succ] at h
  | succ t ih =>
    rw [Plain.run] at h
    split at h
    · exact ih k h hi
    · rename_i j hj
      cases k with
      | zero => omega
      | succ k =>
        rw [List.replicate_succ, List.cons.injEq] at h
        rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with e | e
        · have : j = i := by
            rw [h.2] at hj
            simp only [turns] at hj
            split_ifs at hj
            exact Fin.ext (by rw [← Option.some.inj hj]; simp [e])
          subst this
          exact of_decide_eq_true h.1
        · exact ih k h.2 e

theorem run_of_kept (x : Fin T → (Bool × ℤ) × Unit) (h : ∀ i, inner m ((box T m cap).response () (x i).1) = 1) (t : ℕ)
    (ht : t ≤ T) : (turns T m cap).run () x t = List.replicate t true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : (turns T m cap).next () (List.replicate t true) = some ⟨t, ht⟩ := by
      simp only [turns, List.length_replicate, and_true]; rw [dif_pos (show t < T from ht)]
    rw [Plain.run, ih (by omega), e, List.replicate_succ]
    exact congrArg (· :: _) (decide_eq_true (h _))

theorem passes_turns (x : Fin T → (Bool × ℤ) × Unit) (tr : List Bool) :
    (turns T m cap).Passes () x tr ↔
      tr = List.replicate T true ∧ ∀ i, inner m ((box T m cap).response () (x i).1) = 1 := by
  constructor
  · rintro ⟨⟨t, ht⟩, -, hv⟩
    have e : tr = List.replicate T true := of_decide_eq_true hv
    exact ⟨e, fun i => kept_of_run x t T (ht.trans e) i i.2⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨T, run_of_kept x h T le_rfl⟩, by simp [turns], by simp [turns]⟩

theorem turns_ok (hc : ∀ z, cap z ≤ 1) : (turns T m cap).Ok :=
  ⟨box_ok hc, fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ())), fun _ _ => (Set.to_countable _).measurableSet,
    fun _ => (Set.to_countable _).measurableSet, fun _ _ _ => (Set.to_countable _).measurableSet⟩

theorem turns_pass (hc : ∀ z, cap z ≤ 1) : (turns T m cap).pass = value T m cap := by
  have hp := fun i => prob_state (box_ok (T := T) (m := m) hc) i ()
  have hm := measurePreserving_pi (fun i => ((box T m cap).stateDist i ()).prod (Measure.dirac ()))
    (fun i => (box T m cap).stateDist i ()) (f := fun _ => Prod.fst) fun i => measurePreserving_fst
  change ∫⁻ d, _ ∂Measure.dirac () = _
  rw [lintegral_dirac, ← mean_inner hc, ← hm.lintegral_comp (measurable_of_countable _),
    ← lintegral_indicator (Set.to_countable _).measurableSet]
  refine lintegral_congr fun x => ?_
  rw [prod_inner]
  by_cases h : ∀ i, inner m ((box T m cap).response () (x i).1) = 1
  · rw [indicator_of_mem (show x ∈ {x | ∃ tr, (turns T m cap).Passes () x tr} from ⟨_, (passes_turns x _).2 ⟨rfl, h⟩⟩),
      if_pos h, one_mul]; rfl
  · rw [indicator_of_notMem (show x ∉ {x | ∃ tr, (turns T m cap).Passes () x tr} from
      fun ⟨tr, hx⟩ => h ((passes_turns x tr).1 hx).2), if_neg h, zero_mul, ENNReal.coe_zero]

theorem turns_error (j : Fin T) :
    (turns T m cap).simError j (fun tr p => if tr = List.replicate T true then
      sim m cap (update (fun i => (box T m cap).response () (p.2.1 i).1) j p.2.2) else 0) = 0 := by
  have e : ∀ (x : Fin T → (Bool × ℤ) × Unit) tr u z, (turns T m cap).density j () ((turns T m cap).chance j () x tr) u z =
      ((if tr = List.replicate T true then sim m cap (update (fun i => (box T m cap).response () (x i).1) j z) else 0 :
        ℝ≥0) : ℝ) := fun x tr u z => by
    set r := update (fun i => (box T m cap).response () (x i).1) j z with hr
    have h : ∀ ω i, (box T m cap).response () (update x j ((u, z - (box T m cap).shift () u), ω) i).1 = r i := fun ω i => by
      by_cases hi : i = j
      · subst hi; simp [hr, Parties.response]
      · simp [hr, hi]
    have hz : z = r j := by simp [hr]
    have hs : (box T m cap).response () (u, z - (box T m cap).shift () u) = z := by simp [Parties.response]
    change ((box T m cap).piece j () (z - (box T m cap).shift () u) : ℝ) * ((Measure.dirac ()).real
      {ω | (turns T m cap).Passes () (update x j ((u, z - (box T m cap).shift () u), ω)) tr} *
        cap (∑ i, update (fun i => (box T m cap).response () (x i).1) j
          ((box T m cap).response () (u, z - (box T m cap).shift () u)) i)) = _
    simp only [passes_turns, h, hs, ← hr]
    rw [← piece_sim j u r, prod_inner, ← hz]
    by_cases h1 : tr = List.replicate T true <;> by_cases h2 : ∀ i, inner m (r i) = 1 <;> simp [h1, h2]
  simp [Plain.simError, e, hell_self]

/-- **Witness.** For any number of parties, any `m`, any error and any check on the sum of the responses, the local test meets
the premises of the three bounds on the model and the proof, as messages in turn and as a test under checked and under
free inputs. Its chance of a pass equals the right side of the bounds for plain tests and for checked inputs. With no
check it is `(m / (m + 1))^T`, the product of the masses of the envelopes. So each bound is met up to its factor in `x`. -/
theorem witness (T m : ℕ) (cap : ℤ → ℝ≥0) (hc : ∀ z, cap z ≤ 1) (ε δ : ℝ) (h0 : 0 < δ) (h : δ ≤ 1 / 2) :
    ((turns T m cap).Ok ∧ (turns T m cap).KeyFree ε ∧
      (turns T m cap).pass = (turns T m cap).kept fun d z => ∏ j, (turns T m cap).low δ j d (z j)) ∧
    ((cut T m cap).Ok ∧ (cut T m cap).KeyFreeChecked ε ∧ (cut T m cap).KeyFree ε ∧
      (cut T m cap).passHonest = (turns T m cap).pass ∧
      (δ ≤ (1 / 2) ^ T → (cut T m cap).passHonest = (cut T m cap).kept ((cut T m cap).lowJoint δ)) ∧
      ∀ j d, ∫⁻ z, (cut T m cap).low δ j d z ∂(cut T m cap).vol = (m / (m + 1) : ℝ≥0)) ∧
    (cut T m fun _ => 1).passHonest = ∏ _ : Fin T, ((m / (m + 1) : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨⟨turns_ok hc, fun j => ⟨_, fun _ => measurable_of_countable _, (turns_error j).le.trans zero_le⟩,
    (turns_pass hc).trans (kept_low h0 h).symm⟩, ⟨cut_ok hc,
    fun j => ⟨_, measurable_of_countable _, (cut_error j _).le.trans zero_le⟩,
    fun j B _ _ => ⟨_, measurable_of_countable _, (cut_error j B).le.trans zero_le⟩,
    (cut_pass hc).trans (turns_pass hc).symm, fun h' => (cut_pass hc).trans (kept_lowJoint h0 h').symm, fun j d => ?_⟩, ?_⟩
  · rw [← mass_inner]
    exact lintegral_congr fun z => low_box h0 h j z
  · rw [cut_pass fun _ => le_rfl, value_one]; simp

/-- **A check that counts.** With two parties and pieces on `0, 1, 2`, a check that keeps only sums of at most 2 lowers the
chance of a pass from 4/9 to 1/9, and by `witness` the right sides follow it. -/
theorem witness_check :
    (turns 2 2 fun _ => 1).pass = (4 / 9 : ℝ≥0) ∧ (turns 2 2 fun s => if s ≤ 2 then 1 else 0).pass = (1 / 9 : ℝ≥0) := by
  refine ⟨by rw [turns_pass fun _ => le_rfl, value_one]; norm_num, ?_⟩
  rw [turns_pass fun s => by split_ifs <;> simp, value]
  have e : (fun z : Fin 2 → ℤ => (∏ j, ((inner 2 (z j) / ((2 : ℕ) + 1) : ℝ≥0) : ℝ≥0∞)) *
      ((if ∑ j, z j ≤ 2 then 1 else 0 : ℝ≥0) : ℝ≥0∞)) =
      ({fun _ => 1} : Set (Fin 2 → ℤ)).indicator fun _ => ((1 / 9 : ℝ≥0) : ℝ≥0∞) := by
    ext z
    rw [← ENNReal.ofNNReal_finsetProd, ← ENNReal.coe_mul, Fin.prod_univ_two, Fin.sum_univ_two]
    by_cases hz : z = fun _ => 1
    · subst hz
      rw [indicator_of_mem (mem_singleton _)]
      norm_num [inner]
    · rw [indicator_of_notMem (show z ∉ ({fun _ => 1} : Set (Fin 2 → ℤ)) from hz), ENNReal.coe_eq_zero]
      have : ¬(z 0 = 1 ∧ z 1 = 1) := fun h => hz (funext (Fin.forall_fin_two.2 h))
      unfold inner
      split_ifs <;> first | omega | simp
  rw [e, lintegral_indicator_const (measurableSet_singleton _), Measure.pi_singleton]
  simp

end LowerBounds.Reject.AnyLaw.Witness
