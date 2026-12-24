import Moulin.Proof.Chain.BridgeTree
import Moulin.Proof.Gauss.Core.Dom
import Moulin.Proof.Window.BridgeGenB
open Common
noncomputable section
namespace Moulin.Proof.Trees
open Classical MeasureTheory ProbabilityTheory Shared.Mldsa Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Window.Gen Common Shared.Gauss.Core
open scoped ENNReal
variable {β J V ι : Type}

abbrev I : Type := unitInterval

structure Place (β J V ι : Type) where (tree : Tree (Move β J V) (Obs ι)) (used : Finset (β × J))
instance : MeasurableSpace (Place β J V ι) := ⊤
instance : DiscreteMeasurableSpace (Place β J V ι) := ⟨fun _ => trivial⟩

theorem exists_pick {O : Type} [MeasurableSpace O] {κ : O → PMF ℕ} (hκ : ∀ n, Measurable fun o => κ o n) :
    ∃ f : O → I → ℕ, Measurable (Function.uncurry f) ∧ ∀ o, volume.map (f o) = (κ o).toMeasure := by
  let k : Kernel O ℕ := ⟨fun o => (κ o).toMeasure, Measure.measurable_of_measurable_coe _ fun s hs => by
    simp_rw [PMF.toMeasure_apply _ hs]
    refine Measurable.tsum fun n => ?_
    by_cases h : n ∈ s
    · simpa [Set.indicator_of_mem h] using hκ n
    · simp [Set.indicator_of_notMem h]⟩
  have : IsMarkovKernel k := ⟨fun o => inferInstanceAs (IsProbabilityMeasure (κ o).toMeasure)⟩
  exact k.exists_measurable_map_eq_unitInterval
def pick {O : Type} [MeasurableSpace O] {κ : O → PMF ℕ} (hκ : ∀ n, Measurable fun o => κ o n) : O → I → ℕ :=
  (exists_pick hκ).choose
theorem pick_meas {O : Type} [MeasurableSpace O] {κ : O → PMF ℕ} (hκ : ∀ n, Measurable fun o => κ o n) :
    Measurable fun p : I × O => pick hκ p.2 p.1 := (exists_pick hκ).choose_spec.1.comp measurable_swap
theorem pick_law {O : Type} [MeasurableSpace O] {κ : O → PMF ℕ} (hκ : ∀ n, Measurable fun o => κ o n) (ν : Measure O)
    [IsProbabilityMeasure ν] : (volume.prod ν).map (fun p : I × O => pick hκ p.2 p.1) = (Chain.mix ν κ).toMeasure := by
  refine Measure.ext_of_singleton fun n => ?_
  have s := measurableSet_singleton n
  rw [Measure.map_apply (pick_meas hκ) s, Measure.prod_apply_symm (pick_meas hκ s), PMF.toMeasure_apply_singleton _ _ s,
    mix_apply ν hκ]
  refine lintegral_congr fun o => ?_
  rw [← PMF.toMeasure_apply_singleton _ _ s, ← (exists_pick hκ).choose_spec.2 o,
    Measure.map_apply (exists_pick hκ).choose_spec.1.of_uncurry_left s]
  rfl

variable [DecidableEq β] [DecidableEq J]
def Place.move : Place β J V ι → Move β J V
  | ⟨.leaf _, _⟩ => (none : Option _)
  | ⟨.node m .., _⟩ => m
def Place.step : Place β J V ι → I → Obs ι → Place β J V ι
  | ⟨.leaf b, U⟩, _, _ => ⟨.leaf b, U⟩
  | ⟨.node m _ hκ k, U⟩, c, o => ⟨k (pick hκ o c), grow m U⟩
def Place.law (ϱ : Move β J V → Measure (Obs ι)) : Place β J V ι → PMF (Place β J V ι)
  | ⟨.leaf b, U⟩ => .pure ⟨.leaf b, U⟩
  | ⟨.node m κ _ k, U⟩ => (Chain.mix (ϱ m) κ).map fun n => ⟨k n, grow m U⟩
theorem step_meas : (x : Place β J V ι) → Measurable fun p : I × Obs ι => x.step p.1 p.2
  | ⟨.leaf _, _⟩ => measurable_const
  | ⟨.node m _ hκ k, U⟩ => (Measurable.of_discrete (f := fun n => (⟨k n, grow m U⟩ : Place β J V ι))).comp (pick_meas hκ)
theorem step_range : (x : Place β J V ι) → (Set.range fun p : I × Obs ι => x.step p.1 p.2).Countable
  | ⟨.leaf b, U⟩ => (Set.countable_singleton (⟨.leaf b, U⟩ : Place β J V ι)).mono (by rintro _ ⟨p, rfl⟩; rfl)
  | ⟨.node m _ hκ k, U⟩ => (Set.countable_range fun n => (⟨k n, grow m U⟩ : Place β J V ι)).mono
      (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)
section
variable (ϱ : Move β J V → Measure (Obs ι)) [∀ m, IsProbabilityMeasure (ϱ m)]
theorem step_law : (x : Place β J V ι) →
    (volume.prod (ϱ x.move)).map (fun p : I × Obs ι => x.step p.1 p.2) = (x.law ϱ).toMeasure
  | ⟨.leaf b, U⟩ => by
    simp only [Place.step, Place.law, Measure.map_const, measure_univ, one_smul, PMF.toMeasure_pure]
  | ⟨.node m κ hκ k, U⟩ => by
    have e : Measurable fun n => (⟨k n, grow m U⟩ : Place β J V ι) := .of_discrete
    rw [Place.law, ← PMF.toMeasure_map _ _ e, ← pick_law hκ, Measure.map_map e (pick_meas hκ)]
    rfl
theorem avg_run_succ {X : Type} (Q : X → PMF X) (x : X) (T : ℕ) (φ : X → ℝ≥0∞) :
    Common.avg (WhiteoutG.run Q (.pure x) (T + 1)) φ = Common.avg (Q x) fun y => Common.avg (WhiteoutG.run Q (.pure y) T) φ := by
  induction T generalizing φ with
  | zero => simp only [WhiteoutG.run, avg_bind', avg_pure]
  | succ T ih => rw [WhiteoutG.run, avg_bind', ih]; simp only [WhiteoutG.run, avg_bind']
theorem avg_run (T : ℕ) (x : Place β J V ι) :
    Common.avg (WhiteoutG.run (Place.law ϱ) (.pure x) T) (·.tree.won) = x.tree.valT ϱ T := by
  induction T generalizing x with
  | zero => exact avg_pure ..
  | succ T ih =>
    rw [avg_run_succ]; simp only [ih]
    obtain ⟨_ | ⟨m, κ, hκ, k⟩, U⟩ := x
    · rw [Place.law, avg_pure, Tree.valT_leaf, Tree.valT_leaf]
    · rw [Place.law, avg_map, avg_mix _ hκ]; rfl
end

variable (T : ℕ) (x₀ : Place β J V ι)
abbrev Coins (T : ℕ) := Unit × (Fin T → I)
abbrev now (t : ℕ) : Hs (Coins T) ι t → Place β J V ι := replay T 0 (fun _ => x₀) Place.step t
theorem now_range : ∀ t, (Set.range (now T x₀ t)).Countable
  | 0 => (Set.countable_singleton x₀).mono (by rintro _ ⟨a, rfl⟩; rfl)
  | t + 1 => ((now_range t).biUnion fun x _ => step_range x).mono (by
      rintro _ ⟨h, rfl⟩
      exact Set.mem_biUnion ⟨h.1, rfl⟩ ⟨(coin T 0 t (Window.Gen.first t h.1), h.2), rfl⟩)
theorem coin_meas (t : ℕ) : Measurable (coin (A0 := Unit) T (0 : I) t) := by
  unfold coin
  by_cases h : t < T
  · simp only [h, dite_true]; exact (measurable_pi_apply _).comp measurable_snd
  · simp only [h, dite_false]; exact measurable_const
theorem now_meas : ∀ t, Measurable (now T x₀ t)
  | 0 => measurable_const
  | t + 1 => meas_comp_cr (H := Hs (Coins T) ι t × Obs ι) ((now_meas t).comp measurable_fst)
      ((now_range T x₀ t).mono (by rintro _ ⟨h, rfl⟩; exact ⟨h.1, rfl⟩))
      ((((coin_meas T t).comp (measurable_first t)).comp measurable_fst).prodMk measurable_snd)
      (φ := fun x (p : I × Obs ι) => x.step p.1 p.2) step_meas
def moves (t : ℕ) (h : Hs (Coins T) ι t) : Move β J V := (now T x₀ t h).move
theorem moves_meas (t : ℕ) : Measurable (moves T x₀ t) :=
  (Measurable.of_discrete (f := Place.move)).comp (now_meas T x₀ t)
theorem step_used (x : Place β J V ι) (c o) : (x.step c o).used = grow x.move x.used := by
  obtain ⟨_ | _, U⟩ := x <;> rfl
theorem step_fit {M : ℕ} {x : Place β J V ι} (h : Fit M x.used x.tree) (c o) : Fit M (x.step c o).used (x.step c o).tree := by
  obtain ⟨_ | _, U⟩ := x
  exacts [h, h.2.2 _]
theorem now_fit {M : ℕ} (h : Fit M x₀.used x₀.tree) : ∀ t a, Fit M (now T x₀ t a).used (now T x₀ t a).tree
  | 0, _ => h
  | t + 1, a => step_fit (now_fit h t a.1) _ _
theorem now_used (h : x₀.used = ∅) : ∀ t a, used (moves T x₀) t a = (now T x₀ t a).used
  | 0, _ => h.symm
  | t + 1, a => by
    have e : used (moves T x₀) (t + 1) a = grow (moves T x₀ t a.1) (used (moves T x₀) t a.1) := by
      rw [used, grow.eq_def]; cases (moves T x₀ t a.1 : Option (β × J × V)) <;> rfl
    rw [e, now_used h t]; exact (step_used ..).symm
theorem fit_card {M : ℕ} {U : Finset (β × J)} {t : Tree (Move β J V) (Obs ι)} (h : Fit M U t) : U.card ≤ M := by
  cases t; exacts [h, h.1]
theorem fit_move {M : ℕ} {x : Place β J V ι} (h : Fit M x.used x.tree) {B j a}
    (e : x.move = (some (B, j, a) : Option (β × J × V))) : (B, j) ∉ x.used := by
  obtain ⟨_ | _, U⟩ := x
  · cases e
  · exact h.2.1 B j a e

variable [Fintype β] [Fintype J] [Fintype ι] [DecidableEq ι] [Countable V] {Y : Layout ι J} {Ξ : Type} [Fintype Ξ]
def Chances (A : Acts Y V) : Prop := ∀ j a x, 0 ≤ A.p j a x ∧ A.p j a x ≤ 1
omit [DecidableEq β] [DecidableEq J] [Fintype β] [Fintype J] [Countable V] [Fintype ι] in
theorem shown_meas (S : Finset ι) (y : ι → ℝ) (c : ℝ) : Measurable fun z : ι → ℝ => mask S (y + c • z) := by
  refine Measurable.of_eval fun a => ?_
  by_cases h : a ∈ S
  · simp only [mask, h, if_true]; fun_prop
  · simp only [mask, h, if_false]; exact measurable_const
omit [DecidableEq β] [DecidableEq J] [Fintype β] [Fintype J] [Countable V] in
theorem respond_prob (ρ : ℝ) {A : Acts Y V} (h : Chances A) (x : β → ι → ℝ) (m : Move β J V) :
    IsProbabilityMeasure (respond ρ A x m) := by
  rcases m with _ | ⟨B, j, a⟩
  · exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))
  · refine ⟨?_⟩
    simp only [respond, stepM]
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.map_apply (measurable_const.prodMk (shown_meas ..)) .univ, Set.preimage_univ, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (h ..).1 (sub_nonneg.2 (h ..).2)]
    simp
def drawn (S : Src Ξ ι) (β : Type) [Fintype β] [DecidableEq β] (f : (β → ι → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) * f fun B => S.x (ξ B)
abbrev coins (T : ℕ) : Measure (Coins T) := (Measure.dirac ()).prod (Measure.pi fun _ => volume)
theorem proc_eq (S : Src Ξ ι) (ρ : ℝ) {A : Acts Y V} (h : Chances A) :
    proc S ρ A (coins T) (moves T x₀) (moves_meas T x₀) T (now T x₀ T ⁻¹' {x | x.tree = .leaf true}) =
      drawn S β fun x => x₀.tree.valT (respond ρ A x) T := by
  rw [proc, Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  congr 1
  set ϱ := respond ρ A fun B => S.x (ξ B)
  have := respond_prob ρ h fun B => S.x (ξ B)
  let k : Kernel (Place β J V ι) (Obs ι) := ⟨fun x => ϱ x.move, .of_discrete⟩
  have : IsMarkovKernel k := ⟨fun x => this x.move⟩
  have e : (fun t => stepK ϱ (moves T x₀ t) (moves_meas T x₀ t)) = fun t => k.comap (now T x₀ t) (now_meas T x₀ t) := by
    funext t; ext1 a; rfl
  have g := genLaw (Place β J V ι) I (Obs ι) Unit (.dirac ()) volume k (fun _ => x₀) Place.step T 0 (.pure x₀)
    (Place.law ϱ) measurable_const (by simp [PMF.toMeasure_pure]) step_meas step_range (step_law ϱ) (now_meas T x₀)
    (now_range T x₀) T le_rfl
  show _ = x₀.tree.valT ϱ T
  rw [e, ← Measure.map_apply (now_meas T x₀ T) .of_discrete, g, ← avg_run, PMF.toMeasure_apply _ .of_discrete]
  refine tsum_congr fun ⟨t, U⟩ => ?_
  rcases t with (_ | _) | _ <;> simp [Tree.won, Hop.indB]

theorem tree_bound {S : Src Ξ ι} {ρ : ℝ} {A : Acts Y V} {a : ℕ} {s0 σ eps : ℝ} (G : ConclM S ρ A a s0 σ eps)
    (h : Chances A) (h' : Chances A.sim) {M : ℕ} {t : Tree (Move β J V) (Obs ι)} (fit : Fit M ∅ t) :
    drawn S β (fun x => t.val (respond ρ A x)) ≤
      ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) ^ (1 / (a : ℝ)) *
        drawn S β (fun x => t.val (respond ρ A.sim x)) ^ (((a : ℝ) - 1) / a) +
      (min (Fintype.card β) M : ℕ) * ENNReal.ofReal eps := by
  have θ : 0 ≤ ((a : ℝ) - 1) / a := by
    rcases a with _ | a
    · simp
    · push_cast; rw [add_sub_cancel_right]; positivity
  have e : drawn S β (fun x => t.val (respond ρ A x)) = ⨆ T, drawn S β fun x => t.valT (respond ρ A x) T := by
    simp only [drawn, Tree.val_eq, ENNReal.mul_iSup, ← tsum_fintype (L := .unconditional _)]
    exact Tree.tsum_iSup fun ξ _ _ l => mul_le_mul_right (Tree.valT_mono t l) _
  rw [e]
  refine iSup_le fun T => ?_
  have := G β (Coins T) (coins T) (moves T ⟨t, ∅⟩) (moves_meas T _)
    (fun n c B j b m => (now_used T ⟨t, ∅⟩ rfl n c).symm ▸ fit_move (now_fit T ⟨t, ∅⟩ fit n c) m) T M
    (fun c => (now_used T ⟨t, ∅⟩ rfl T c).symm ▸ fit_card (now_fit T ⟨t, ∅⟩ fit T c)) _ (now_meas T ⟨t, ∅⟩ T (.of_discrete
      (s := {x | x.tree = .leaf true})))
  rw [proc_eq T _ S ρ h, proc_eq T _ S ρ h'] at this
  refine this.trans ?_
  gcongr
  exact Finset.sum_le_sum fun ξ _ => mul_le_mul_right (Tree.valT_le_val t T) _
end Moulin.Proof.Trees
