import MainLines.Tools
/-! A main sample and one tape for each site: cuts at length n, and the infinite product. -/
open Finset BigOperators Classical MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems

noncomputable def Law.measure {α : Type} [Fintype α] [MeasurableSpace α] (μ : Law α) : Measure α :=
  ∑ a, ENNReal.ofReal (μ.w a) • Measure.dirac a
theorem Law.measure_single {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Law α) (a : α) :
    μ.measure {a} = ENNReal.ofReal (μ.w a) := by
  simp [Law.measure, Set.indicator_apply]
instance {α : Type} [Fintype α] [MeasurableSpace α] (μ : Law α) : IsProbabilityMeasure μ.measure :=
  ⟨by simp [Law.measure, ← ENNReal.ofReal_sum_of_nonneg fun a _ => μ.nonneg a, μ.total]⟩

/-- The law of the main sample and of an entry of the tape at each site. -/
structure Space (X I : Type) [Fintype X] where
  μ : Law X
  dr : I → Law X
/-- X with the discrete σ-algebra. -/
def Disc (X : Type) := X
instance {X : Type} [h : Fintype X] : Fintype (Disc X) := h
instance {X : Type} : MeasurableSpace (Disc X) := ⊤
instance {X : Type} : DiscreteMeasurableSpace (Disc X) := ⟨fun _ => trivial⟩

namespace Space
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] (P : Space X I)
def un {n : ℕ} (v : I → Fin n → X) (x : I) : List X := List.ofFn (v x)
noncomputable def tl (n : ℕ) : Law (I → Fin n → X) := Law.pi fun x => Law.pi fun _ => P.dr x
/-- Mean over the main sample and tapes of length n. -/
noncomputable def Mean (n : ℕ) (f : X → (I → List X) → ℝ) : ℝ := P.μ.E fun ω => (P.tl n).E fun v => f ω (un v)
/-- A point holds the main sample (index none) and entry j of the tape at x. All are independent. -/
noncomputable def PP : Measure (Option (I × ℕ) → Disc X) :=
  Measure.infinitePi fun i => Law.measure (α := Disc X) (i.elim P.μ fun x => P.dr x.1)
instance : IsProbabilityMeasure P.PP := by unfold PP; infer_instance
def cut (n : ℕ) (ω : Option (I × ℕ) → Disc X) : I → List X := un fun x (j : Fin n) => ω (some (x, j))
/-- An event holds for the uncut program if it holds for all long enough cuts. -/
def Ev (A : X → (I → List X) → Prop) : Set (Option (I × ℕ) → Disc X) := {ω | ∀ᶠ n in atTop, A (ω none) (cut n ω)}
/-- The mean of the limit of f along the cuts. -/
noncomputable def MeanU (f : X → (I → List X) → ℝ) : ENNReal :=
  ∫⁻ ω, liminf (fun n => ENNReal.ofReal (f (ω none) (cut n ω))) atTop ∂P.PP

theorem Mean_mono (n : ℕ) {f g : X → (I → List X) → ℝ} (h : ∀ ω tp, (∀ x, (tp x).length = n) → f ω tp ≤ g ω tp) :
    P.Mean n f ≤ P.Mean n g := Law.E_mono _ fun _ => Law.E_mono _ fun _ => h _ _ fun _ => by simp [un]
theorem Mean_add (n : ℕ) (f g : X → (I → List X) → ℝ) :
    P.Mean n (fun ω tp => f ω tp + g ω tp) = P.Mean n f + P.Mean n g := by simp only [Mean, Law.E_add]
theorem Mean_div (n : ℕ) (f : X → (I → List X) → ℝ) (c : ℝ) : P.Mean n (fun ω tp => f ω tp / c) = P.Mean n f / c := by
  simp only [Mean, Law.E_div]
theorem Mean_run (n : ℕ) (f : X → ℝ) : P.Mean n (fun ω _ => f ω) = P.μ.E f := by simp only [Mean, Law.E_const]
theorem Mean_nonneg (n : ℕ) {f : X → (I → List X) → ℝ} (h : ∀ ω tp, 0 ≤ f ω tp) : 0 ≤ P.Mean n f :=
  Law.E_nonneg _ fun _ => Law.E_nonneg _ fun _ => h _ _
theorem E_un (n : ℕ) (x : I) (f : List X → ℝ) : (P.tl n).E (fun v => f (un v x)) = (P.dr x).Ex n f :=
  Law.E_pi (fun x => Law.pi fun _ : Fin n => P.dr x) x fun v => f (List.ofFn v)

def proj (n : ℕ) (ω : Option (I × ℕ) → Disc X) : Disc X × (I → Fin n → Disc X) := (ω none, fun s j => ω (some (s, j)))
theorem proj_meas (n : ℕ) : Measurable (proj (X := X) (I := I) n) := by unfold proj; fun_prop
theorem proj_law (n : ℕ) (x) : P.PP (proj n ⁻¹' {x}) = ENNReal.ofReal ((P.μ.prod (P.tl n)).w x) := by
  let e : Option (I × Fin n) ↪ Option (I × ℕ) := ((Function.Embedding.refl _).prodMap Fin.valEmbedding).optionMap
  let v : Option (I × Fin n) → Disc X := fun i => i.elim x.1 fun y => x.2 y.1 y.2
  have h1 : proj n ⁻¹' {x} = Set.pi (univ.map e) fun i => {a | ∀ i', e i' = i → a = v i'} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_setOf_eq]
    constructor
    · rintro rfl _ _ (_ | y) rfl <;> rfl
    · intro h
      exact Prod.ext (h _ (mem_map_of_mem e (mem_univ none)) none rfl)
        (funext fun s => funext fun j => h _ (mem_map_of_mem e (mem_univ (some (s, j)))) (some (s, j)) rfl)
  have h2 : ∀ i, {a | ∀ i', e i' = e i → a = v i'} = {v i} := fun i => by ext a; simp
  rw [h1, PP, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete, prod_map]
  simp only [h2, Law.measure_single]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => Law.nonneg _ _, Fintype.prod_option, Fintype.prod_prod_type]
  rfl
theorem lint (n : ℕ) {f : X → (I → List X) → ℝ} (f0 : ∀ H tp, 0 ≤ f H tp) :
    Measurable (fun ω : Option (I × ℕ) → Disc X => ENNReal.ofReal (f (ω none) (cut n ω))) ∧
    ∫⁻ ω, ENNReal.ofReal (f (ω none) (cut n ω)) ∂P.PP = ENNReal.ofReal (P.Mean n f) := by
  let g : Disc X × (I → Fin n → Disc X) → ENNReal := fun x => ENNReal.ofReal (f x.1 (un x.2))
  have gm : Measurable g := Measurable.of_discrete
  refine ⟨gm.comp (proj_meas n), (lintegral_map gm (proj_meas n)).symm.trans ?_⟩
  rw [lintegral_fintype, Mean, ← Law.E_prod P.μ (P.tl n) fun x => f x.1 (un x.2), Law.E,
    ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (Law.nonneg _ _) (f0 _ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [Measure.map_apply (proj_meas n) (measurableSet_singleton x), proj_law, mul_comm]
  exact (ENNReal.ofReal_mul ((P.μ.prod (P.tl n)).nonneg x)).symm
theorem real_cut (n : ℕ) (A : X → (I → List X) → Prop) :
    P.PP.real {ω | A (ω none) (cut n ω)} = P.Mean n fun ω tp => ind (A ω tp) := by
  have m : MeasurableSet {ω : Option (I × ℕ) → Disc X | A (ω none) (cut n ω)} :=
    proj_meas n (MeasurableSet.of_discrete (s := {x : Disc X × (I → Fin n → Disc X) | A x.1 (un x.2)}))
  rw [Measure.real, ← lintegral_indicator_one m, ← ENNReal.toReal_ofReal (P.Mean_nonneg n fun _ _ => ind_nonneg _),
    ← (P.lint n fun _ _ => ind_nonneg _).2]
  refine congrArg _ (lintegral_congr fun ω => ?_)
  by_cases h : A (ω none) (cut n ω) <;> simp [ind, h]
theorem MeanU_le {f : X → (I → List X) → ℝ} (f0 : ∀ H tp, 0 ≤ f H tp) {c : ℝ} (h : ∀ n, P.Mean n f ≤ c) :
    P.MeanU f ≤ ENNReal.ofReal c :=
  (lintegral_liminf_le fun n => (P.lint n f0).1).trans (liminf_le_of_frequently_le' (.of_forall fun n =>
    (P.lint n f0).2.trans_le (ENNReal.ofReal_le_ofReal (h n))))
theorem cut_prefix {n m : ℕ} (h : n ≤ m) (ω : Option (I × ℕ) → Disc X) (s : I) : cut n ω s <+: cut m ω s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, (List.ofFn_add (f := fun j : Fin (n + k) => ω (some (s, j)))).symm⟩
/-- A quantity that grows with the tapes is at most its limit. -/
theorem le_MeanU {f : X → (I → List X) → ℝ} (f0 : ∀ H tp, 0 ≤ f H tp)
    (mono : ∀ H tp tp', (∀ s, tp s <+: tp' s) → f H tp ≤ f H tp') (n : ℕ) : ENNReal.ofReal (P.Mean n f) ≤ P.MeanU f :=
  (P.lint n f0).2.symm.trans_le (lintegral_mono fun ω => le_liminf_of_le (h := eventually_atTop.mpr ⟨n, fun _ hm =>
    ENNReal.ofReal_le_ofReal (mono _ _ _ (cut_prefix hm ω))⟩))
theorem compl_le {A B : X → (I → List X) → Prop} (h : ∀ H tp tp', (∀ s, tp s <+: tp' s) → A H tp → B H tp') (n : ℕ) :
    P.PP.real (Ev B)ᶜ ≤ P.Mean n fun ω tp => ind (¬ A ω tp) :=
  le_trans (b := P.PP.real {ω | ¬ A (ω none) (cut n ω)}) (measureReal_mono fun ω nb a =>
    nb (eventually_atTop.mpr ⟨n, fun _ hm => h _ _ _ (cut_prefix hm ω) a⟩)) (P.real_cut n fun ω tp => ¬ A ω tp).le
/-- From a work factor for the uncut finder to its cuts. -/
theorem of_work {f g : X → (I → List X) → ℝ} {T W c : ℝ} (f0 : ∀ H tp, 0 ≤ f H tp) (g0 : ∀ H tp, 0 ≤ g H tp)
    (mono : ∀ H tp tp', (∀ s, tp s <+: tp' s) → f H tp ≤ f H tp') (TW : 0 ≤ T / W)
    (h : P.MeanU f ≤ .ofReal (T / W) * P.MeanU g) (hc : ∀ n, P.Mean n g ≤ c) (n : ℕ) : P.Mean n f ≤ T / W * c := by
  have c0 := (P.Mean_nonneg 0 g0).trans (hc 0)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg TW c0), ENNReal.ofReal_mul TW]
  exact (P.le_MeanU f0 mono n).trans (h.trans (mul_le_mul' le_rfl (P.MeanU_le g0 hc)))
end Space
end TapeTheorems
