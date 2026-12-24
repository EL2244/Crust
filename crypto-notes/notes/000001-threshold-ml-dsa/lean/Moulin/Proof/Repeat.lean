import Moulin.Statement.OneBlock
/-! # One strategy played on many blocks in turn gives independent histories -/
noncomputable section
namespace Moulin.OneBlock
open Common MeasureTheory ProbabilityTheory Finset Moulin.Rejection
open scoped ENNReal

lemma step_map {H P L X H' L' : Type} [MeasurableSpace H] [MeasurableSpace P] [MeasurableSpace L] [MeasurableSpace X]
    [MeasurableSpace H'] [MeasurableSpace L'] (μ : Measure H) (π : Measure P) (lam : Measure L)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] [IsProbabilityMeasure lam] (κ : Kernel H X) (κ' : Kernel L X)
    [IsMarkovKernel κ] [IsMarkovKernel κ'] {e : H → P × L} (he : Measurable e) (hμ : μ.map e = π.prod lam)
    (hκ : ∀ h, κ h = κ' (e h).2) {f : H × X → H'} {f' : L × X → L'} {e' : H' → P × L'} (hf : Measurable f)
    (hf' : Measurable f') (he' : Measurable e') (hc : ∀ h x, e' (f (h, x)) = ((e h).1, f' ((e h).2, x))) :
    ((μ ⊗ₘ κ).map f).map e' = π.prod ((lam ⊗ₘ κ').map f') := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hG : Measurable fun q : P × L => ∫⁻ x, g (q.1, f' (q.2, x)) ∂κ' q.2 :=
    Measurable.lintegral_kernel_prod_right' (κ := κ'.prodMkLeft P)
      (f := fun r : (P × L) × X => g (r.1.1, f' (r.1.2, r.2))) (by fun_prop)
  rw [lintegral_map hg he', lintegral_map (by fun_prop) hf, Measure.lintegral_compProd (by fun_prop)]
  simp only [hc, hκ]
  rw [← lintegral_map hG he, hμ, lintegral_prod _ hG.aemeasurable, lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun p => ?_
  rw [lintegral_map (by fun_prop) hf', Measure.lintegral_compProd (by fun_prop)]

lemma measurable_snoc {X : Type} [MeasurableSpace X] {t : ℕ} :
    Measurable fun p : (Fin t → X) × X => (Fin.snoc p.1 p.2 : Fin (t + 1) → X) :=
  Measurable.of_eval fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using measurable_snd
    · simp only [Fin.snoc_castSucc]; fun_prop

lemma pi_snoc {X : Type} [MeasurableSpace X] {t : ℕ} (μ : Fin (t + 1) → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.pi fun i : Fin t => μ i.castSucc).prod (μ (Fin.last t))).map
      (fun p => (Fin.snoc p.1 p.2 : Fin (t + 1) → X)) = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have : (fun p : (Fin t → X) × X => (Fin.snoc p.1 p.2 : Fin (t + 1) → X)) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i : Fin t => s i.castSucc) ×ˢ s (Fin.last t) := by
    ext p; simp [Fin.forall_fin_succ']
  rw [Measure.map_apply measurable_snoc (MeasurableSet.univ_pi hs), this, Measure.prod_prod, Measure.pi_pi,
    Fin.prod_univ_castSucc]

variable {A Ω Ω' : Type} {k n : ℕ}

/-- The probabilities of the outcomes are nonnegative and sum to at most 1. -/
def Proper (T : Test A k) : Prop := (∀ a j x, 0 ≤ T.p a j x) ∧ ∀ a x, ∑ j, T.p a j x ≤ 1

instance : IsProbabilityMeasure noise := by unfold noise normal; infer_instance

lemma attempt_apply (T : Test A k) (a : A) (x : Pair) {s : Set (Fin (k + 1))} [DecidablePred (· ∈ s)] :
    T.attempt a x (Prod.fst ⁻¹' s) = ∑ j : Fin k, (if j.succ ∈ s then ENNReal.ofReal (T.p a j x) else 0) +
      if 0 ∈ s then ENNReal.ofReal (1 - ∑ j, T.p a j x) else 0 := by
  have hs : MeasurableSet (Prod.fst ⁻¹' s : Set (Shown k)) := measurable_fst MeasurableSet.of_discrete
  simp only [Test.attempt, Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [Measure.map_apply (by fun_prop) hs]
    by_cases h : j.succ ∈ s
    · have : (fun ε : RealPair => (j.succ, real x + T.ν a + ε)) ⁻¹' (Prod.fst ⁻¹' s) = Set.univ := by ext; simp [h]
      simp [this, h]
    · have : (fun ε : RealPair => (j.succ, real x + T.ν a + ε)) ⁻¹' (Prod.fst ⁻¹' s) = ∅ := by ext; simp [h]
      simp [this, h]
  · rw [Measure.dirac_apply' _ hs]
    by_cases h : (0 : Fin (k + 1)) ∈ s <;> simp [h]

lemma Proper.attempt {T : Test A k} (hT : Proper T) (a : A) (x : Pair) : IsProbabilityMeasure (T.attempt a x) := by
  classical
  constructor
  have := attempt_apply T a x (s := Set.univ)
  simp only [Set.preimage_univ, Set.mem_univ, if_true] at this
  rw [this, ← ENNReal.ofReal_sum_of_nonneg fun j _ => hT.1 a j x,
    ← ENNReal.ofReal_add (sum_nonneg fun j _ => hT.1 a j x) (sub_nonneg.2 (hT.2 a x))]
  simp

/-- The response to a move. -/
def respond (T : Test A k) (β : Fin n → Block) (m : Move n A) : Measure (Shown k) :=
  m.elim (Measure.dirac (0, 0)) fun m => T.attempt m.2.2 ((β m.1).nonce m.2.1)

variable [Countable A] [MeasurableSpace Ω] [MeasurableSpace Ω']

lemma measurable_move (Z : Environment Ω A k n) (t : ℕ) {Y : Type} [MeasurableSpace Y] (g : Move n A → Y) :
    Measurable fun h => g (Z.σ t h) := by
  let : MeasurableSpace (Move n A) := ⊤
  exact measurable_from_top.comp (measurable_to_countable' fun m => Z.measurable t m)

/-- One step of the game as a kernel. -/
def stepK (T : Test A k) (Z : Environment Ω A k n) (β : Fin n → Block) (t : ℕ) : Kernel (History Ω k t) (Shown k) :=
  ⟨fun h => respond T β (Z.σ t h), measurable_move Z t _⟩

lemma stepK_apply (T : Test A k) (Z : Environment Ω A k n) (β : Fin n → Block) (t : ℕ) (h : History Ω k t) :
    stepK T Z β t h = respond T β (Z.σ t h) := rfl

omit [Countable A] in
lemma respond_map {n' : ℕ} (T : Test A k) (β : Fin n → Block) (g : Fin n' → Fin n) (m : Move n' A) :
    respond T β (m.map fun m => (g m.1, m.2)) = respond T (fun i => β (g i)) m := by
  cases m <;> simp only [respond, Option.map, Option.elim]

lemma stepK_markov {T : Test A k} (hT : Proper T) (Z : Environment Ω A k n) (β : Fin n → Block) (t : ℕ) :
    IsMarkovKernel (stepK T Z β t) := ⟨fun h => by
  show IsProbabilityMeasure (respond T β (Z.σ t h))
  rcases Z.σ t h with _ | m
  · exact Measure.dirac.isProbabilityMeasure
  · exact hT.attempt _ _⟩

/-- A history with one more step. -/
def extend {t : ℕ} (p : History Ω k t × Shown k) : History Ω k (t + 1) := (p.1.1, Fin.snoc p.1.2 p.2)

lemma measurable_extend {t : ℕ} : Measurable (extend : History Ω k t × Shown k → _) :=
  (measurable_fst.comp measurable_fst).prodMk
    (measurable_snoc.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

lemma history_succ' {T : Test A k} (hT : Proper T) (Z : Environment Ω A k n) (β : Fin n → Block) (t : ℕ)
    [SFinite (history (fun _ => T) Z β t)] :
    history (fun _ => T) Z β (t + 1) = (history (fun _ => T) Z β t ⊗ₘ stepK T Z β t).map extend := by
  have := stepK_markov hT Z β t
  rw [Measure.compProd_eq_comp_prod, Measure.map_comp _ _ measurable_extend, history]
  congr 1
  funext h
  rw [Kernel.map_apply _ measurable_extend, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map measurable_extend measurable_prodMk_left]
  rfl

lemma history_prob {T : Test A k} (hT : Proper T) (Z : Environment Ω A k n) (β : Fin n → Block) :
    ∀ t, IsProbabilityMeasure (history (fun _ => T) Z β t)
  | 0 => by
    have := Z.prob
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  | t + 1 => by
    have := history_prob hT Z β t
    have := stepK_markov hT Z β t
    rw [history_succ' hT]
    exact (Measure.isProbabilityMeasure_map_iff measurable_extend.aemeasurable).2 inferInstance

lemma history_succ {T : Test A k} (hT : Proper T) (Z : Environment Ω A k n) (β : Fin n → Block) (t : ℕ) :
    history (fun _ => T) Z β (t + 1) = (history (fun _ => T) Z β t ⊗ₘ stepK T Z β t).map extend := by
  have := history_prob hT Z β t
  exact history_succ' hT Z β t

/-! ## One environment after another -/
def total {t : ℕ} (x : Fin t → Shown k) (i : ℕ) : Shown k := if h : i < t then x ⟨i, h⟩ else (0, 0)
def early {t s : ℕ} (h : History (Ω' × Ω) k (t + s)) : History Ω' k t := (h.1.1, fun i => h.2 (Fin.castAdd s i))
def late {t s : ℕ} (h : History (Ω' × Ω) k (t + s)) : History Ω k s := (h.1.2, fun i => h.2 (Fin.natAdd t i))

def thenσ (Z' : Environment Ω' A k n) (t' : ℕ) (Z : Environment Ω A k 1) (t : ℕ) (h : History (Ω' × Ω) k t) :
    Move (n + 1) A :=
  if t < t' then (Z'.σ t (h.1.1, h.2)).map fun m => (m.1.castSucc, m.2)
  else (Z.σ (t - t') (h.1.2, fun i => total h.2 (t' + i))).map fun m => (Fin.last n, m.2)

omit [Countable A] in
lemma thenσ_late (Z' : Environment Ω' A k n) (t' : ℕ) (Z : Environment Ω A k 1) (s : ℕ)
    (h : History (Ω' × Ω) k (t' + s)) :
    thenσ Z' t' Z (t' + s) h = (Z.σ s (late h)).map fun m => (Fin.last n, m.2) := by
  have key : ∀ u, u = s → Z.σ u (h.1.2, fun i : Fin u => total h.2 (t' + i)) = Z.σ s (late h) := by
    rintro u rfl
    congr 2
    funext i
    simp [total, Fin.natAdd]
  rw [thenσ, if_neg (by omega), key _ (by omega)]

omit [Countable A] in
lemma used_early (Z' : Environment Ω' A k n) (t' : ℕ) (Z : Environment Ω A k 1) : ∀ t ≤ t', ∀ h i j,
    (i, j) ∈ used (thenσ Z' t' Z) t h → ∃ i', i = Fin.castSucc i' ∧ (i', j) ∈ used Z'.σ t (h.1.1, h.2)
  | 0, _, _, _, _, hm => by simp [used] at hm
  | t + 1, ht, h, i, j, hm => by
    have ih := used_early Z' t' Z t (by omega) h.past i j
    have e : thenσ Z' t' Z t h.past = (Z'.σ t (History.past (h.1.1, h.2))).map fun m => (m.1.castSucc, m.2) :=
      if_pos (by omega)
    rw [used, e] at hm
    rw [used]
    rcases hσ : Z'.σ t (History.past (h.1.1, h.2)) with _ | m <;> rw [hσ] at hm
    · exact ih hm
    · rcases mem_insert.1 hm with hm | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
        exact ⟨_, rfl, mem_insert_self _ _⟩
      · obtain ⟨i', e, hi⟩ := ih hm
        exact ⟨i', e, mem_insert_of_mem hi⟩

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] in
lemma late_past {t s : ℕ} (h : History (Ω' × Ω) k (t + (s + 1))) :
    (late h).past = late (History.past (t := t + s) h) := rfl

omit [Countable A] in
lemma used_late (Z' : Environment Ω' A k n) (t' : ℕ) (Z : Environment Ω A k 1) : ∀ s h j,
    (Fin.last n, j) ∈ used (thenσ Z' t' Z) (t' + s) h → (0, j) ∈ used Z.σ s (late h)
  | 0, h, j, hm => by
    obtain ⟨i', e, _⟩ := used_early Z' t' Z t' le_rfl h _ j hm
    exact absurd e.symm (Fin.castSucc_ne_last i')
  | s + 1, h, j, hm => by
    have ih := used_late Z' t' Z s (History.past (t := t' + s) h) j
    rw [show used (thenσ Z' t' Z) (t' + (s + 1)) h = used (thenσ Z' t' Z) (t' + s + 1) h from rfl, used,
      thenσ_late] at hm
    rw [used, late_past]
    rcases hσ : Z.σ s (late (History.past (t := t' + s) h)) with _ | m <;> rw [hσ] at hm
    · exact ih hm
    · rcases mem_insert.1 hm with hm | hm
      · obtain ⟨-, rfl⟩ := Prod.mk.inj hm
        exact mem_insert.2 (.inl (Prod.ext (Subsingleton.elim _ _) rfl))
      · exact mem_insert_of_mem (ih hm)

/-- Play `Z'` for `t'` steps on the first blocks, and then `Z` on the last block. -/
def andThen (Z' : Environment Ω' A k n) (t' : ℕ) (Z : Environment Ω A k 1) : Environment (Ω' × Ω) A k (n + 1) where
  coins := Z'.coins.prod Z.coins
  prob := by have := Z'.prob; have := Z.prob; infer_instance
  σ := thenσ Z' t' Z
  measurable t m := by
    let : MeasurableSpace (Move (n + 1) A) := ⊤
    have : Measurable (thenσ Z' t' Z t) := by
      unfold thenσ
      split_ifs
      · exact (measurable_move Z' t (Option.map fun m => (m.1.castSucc, m.2))).comp
          (f := fun h : History (Ω' × Ω) k t => (h.1.1, h.2)) (by fun_prop)
      · refine (measurable_move Z (t - t') (Option.map fun m => (Fin.last n, m.2))).comp
          (f := fun h : History (Ω' × Ω) k t => (h.1.2, fun i : Fin (t - t') => total h.2 (t' + i)))
          ((measurable_snd.comp measurable_fst).prodMk (Measurable.of_eval fun i => ?_))
        unfold total
        split_ifs <;> fun_prop
    exact this (MeasurableSpace.measurableSet_top (s := {m}))
  once t h i j a hσ hm := by
    rcases Nat.lt_or_ge t t' with ht | ht
    · obtain ⟨i', rfl, hi⟩ := used_early Z' t' Z t ht.le h i j hm
      rw [thenσ, if_pos ht, Option.map_eq_some_iff] at hσ
      obtain ⟨⟨i'', j', a'⟩, e, e'⟩ := hσ
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at e'
      obtain ⟨rfl, rfl, rfl⟩ := e'
      exact Z'.once t _ _ _ _ e hi
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [thenσ_late, Option.map_eq_some_iff] at hσ
      obtain ⟨⟨i'', j', a'⟩, e, e'⟩ := hσ
      simp only [Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl, rfl⟩ := e'
      obtain rfl : i'' = 0 := Subsingleton.elim _ _
      exact Z.once s _ _ _ _ e (used_late Z' t' Z s h _ hm)

lemma andThen_σ (Z' : Environment Ω' A k n) (t' : ℕ) (Z : Environment Ω A k 1) :
    (andThen Z' t' Z).σ = thenσ Z' t' Z := rfl

def front {t : ℕ} (h : History (Ω' × Ω) k t) : Ω × History Ω' k t := (h.1.2, (h.1.1, h.2))
lemma measurable_front {t : ℕ} : Measurable (front : History (Ω' × Ω) k t → _) := by unfold front; fun_prop

lemma history_early {T : Test A k} (hT : Proper T) (Z' : Environment Ω' A k n) (t' : ℕ) (Z : Environment Ω A k 1)
    (β : Fin (n + 1) → Block) (t : ℕ) (ht : t ≤ t') :
    (history (fun _ => T) (andThen Z' t' Z) β t).map front =
      Z.coins.prod (history (fun _ => T) Z' (fun i => β i.castSucc) t) := by
  have := Z'.prob
  have := Z.prob
  induction t with
  | zero =>
    have h0 : Measurable fun ω : Ω' => ((ω, Fin.elim0) : History Ω' k 0) := by fun_prop
    have e := Measure.map_prod_map Z.coins Z'.coins measurable_id h0
    rw [Measure.map_id] at e
    rw [history, history, e, Measure.map_map measurable_front (by fun_prop), ← Measure.prod_swap (μ := Z'.coins),
      Measure.map_map (measurable_id.prodMap h0) measurable_swap]
    rfl
  | succ t ih =>
    have := history_prob hT (andThen Z' t' Z) β t
    have := history_prob hT Z' (fun i => β i.castSucc) t
    have := stepK_markov hT (andThen Z' t' Z) β t
    have := stepK_markov hT Z' (fun i => β i.castSucc) t
    rw [history_succ hT (andThen Z' t' Z), history_succ hT Z']
    refine step_map _ _ _ _ _ measurable_front (ih (by omega)) (fun h => ?_)
      measurable_extend measurable_extend measurable_front fun _ _ => rfl
    rw [stepK_apply, stepK_apply, andThen_σ, thenσ, if_pos (by omega), respond_map, front]

lemma measurable_split {t s : ℕ} : Measurable fun h : History (Ω' × Ω) k (t + s) => (early h, late h) := by
  unfold early late; fun_prop

lemma history_late {T : Test A k} (hT : Proper T) (Z' : Environment Ω' A k n) (t' : ℕ) (Z : Environment Ω A k 1)
    (β : Fin (n + 1) → Block) : ∀ s,
    (history (fun _ => T) (andThen Z' t' Z) β (t' + s)).map (fun h => (early h, late h)) =
      (history (fun _ => T) Z' (fun i => β i.castSucc) t').prod (history (fun _ => T) Z (fun _ => β (Fin.last n)) s)
  | 0 => by
    have := Z.prob
    have := history_prob hT Z' (fun i => β i.castSucc) t'
    have h0 : Measurable fun ω : Ω => ((ω, Fin.elim0) : History Ω k 0) := by fun_prop
    have e := Measure.map_prod_map (history (fun _ => T) Z' (fun i => β i.castSucc) t') Z.coins measurable_id h0
    rw [Measure.map_id] at e
    rw [show history (fun _ => T) Z (fun _ => β (Fin.last n)) 0 = Z.coins.map fun ω => (ω, Fin.elim0) from rfl, e,
      ← Measure.prod_swap (μ := Z.coins), ← history_early hT Z' t' Z β t' le_rfl,
      Measure.map_map measurable_swap measurable_front,
      Measure.map_map (measurable_id.prodMap h0) (measurable_swap.comp measurable_front)]
    congr 1
    funext h
    exact Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0))
  | s + 1 => by
    have := history_prob hT (andThen Z' t' Z) β (t' + s)
    have := history_prob hT Z' (fun i => β i.castSucc) t'
    have := history_prob hT Z (fun _ => β (Fin.last n)) s
    have := stepK_markov hT (andThen Z' t' Z) β (t' + s)
    have := stepK_markov hT Z (fun _ => β (Fin.last n)) s
    rw [history_succ hT Z, show history (fun _ => T) (andThen Z' t' Z) β (t' + (s + 1)) =
      history (fun _ => T) (andThen Z' t' Z) β (t' + s + 1) from rfl, history_succ hT]
    refine step_map _ _ _ _ _ measurable_split (history_late hT Z' t' Z β s) (fun h => ?_)
      measurable_extend measurable_extend (measurable_split (s := s + 1)) fun h x => ?_
    · rw [stepK_apply, stepK_apply, andThen_σ, thenσ_late, respond_map T β fun _ => Fin.last n]
    · refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (Prod.ext rfl (funext fun i => ?_))
      · exact Fin.snoc_castSucc (α := fun _ => Shown k) x h.2 (Fin.castAdd s i)
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · exact (Fin.snoc_last (α := fun _ => Shown k) x h.2).trans
            (Fin.snoc_last (α := fun _ => Shown k) x (late h).2).symm
        · exact (Fin.snoc_castSucc (α := fun _ => Shown k) x h.2 (Fin.natAdd t' i)).trans
            (Fin.snoc_castSucc (α := fun _ => Shown k) x (late h).2 i).symm

/-- The environment that never moves. -/
def idle (A : Type) (k n : ℕ) : Environment Unit A k n where
  coins := Measure.dirac ()
  prob := inferInstance
  σ _ _ := none
  measurable _ _ := MeasurableSet.const _
  once _ _ _ _ _ h := by simp at h

lemma exists_repeat (Z : Environment Ω A k 1) (t : ℕ) : ∀ N : ℕ, ∃ (Ω' : Type) (_ : MeasurableSpace Ω')
    (Z' : Environment Ω' A k N) (t' : ℕ) (φ : History Ω' k t' → Fin N → History Ω k t), Measurable φ ∧
      ∀ T : Test A k, Proper T → ∀ β, (history (fun _ => T) Z' β t').map φ =
        Measure.pi fun i => history (fun _ => T) Z (fun _ => β i) t
  | 0 => ⟨Unit, inferInstance, idle A k 0, 0, fun _ => Fin.elim0, measurable_const, fun T hT β => by
    have := history_prob hT (idle A k 0) β 0
    rw [Measure.map_const, measure_univ, one_smul, Measure.pi_of_empty _ Fin.elim0]⟩
  | N + 1 => by
    obtain ⟨Ω', _, Z', t', φ, hφ, h⟩ := exists_repeat Z t N
    have hm : Measurable (Prod.map φ (id : History Ω k t → _)) := hφ.prodMap measurable_id
    refine ⟨Ω' × Ω, inferInstance, andThen Z' t' Z, t' + t,
      (fun p => Fin.snoc p.1 p.2) ∘ Prod.map φ id ∘ fun h => (early h, late h),
      measurable_snoc.comp (hm.comp measurable_split), fun T hT β => ?_⟩
    have := fun b => history_prob hT Z (fun _ => b) t
    have := history_prob hT Z' (fun i => β i.castSucc) t'
    rw [← Measure.map_map measurable_snoc (hm.comp measurable_split), ← Measure.map_map hm measurable_split,
      history_late hT, ← Measure.map_prod_map _ _ hφ measurable_id, h T hT, Measure.map_id]
    exact pi_snoc fun i => history (fun _ => T) Z (fun _ => β i) t
end Moulin.OneBlock
