import Moulin.Proof.Lines.Chain.BridgeEnv
import Moulin.Proof.Window.BridgeGenA
open Moulin.Proof.Lines.Trees Moulin.Proof.Window
set_option linter.unusedSectionVars false
variable [_root_.Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Game
open Classical MeasureTheory ProbabilityTheory Shared.Mldsa Moulin.Proof.Window.Gen Common Shared.Gauss.Core
open MoulinTracked.Rejection (Source Move View Environment history chance used attempt Bounded Fair Flat)
open Moulin.Rejection (Shown History Test)
open Moulin.Proof.Lines.Trees (Tree I pick pick_meas pick_law)
open scoped ENNReal

variable {n m : ℕ} {A : Type}

abbrev Tr (n m : ℕ) (A : Type) := Trees.Tree (Move n m A) (Shown 1)
def grow (v : Move n m A) (U : Finset (Fin n × Fin m)) : Finset (Fin n × Fin m) :=
  match v with
  | none => U
  | some x => insert (x.1, x.2.1) U
def Fit (M : ℕ) : Finset (Fin n × Fin m) → Tr n m A → Prop
  | U, .leaf _ => U.card ≤ M
  | U, .node v _ _ k => U.card ≤ M ∧ (∀ B j a, v = some (B, j, a) → (B, j) ∉ U) ∧ ∀ i, Fit M (grow v U) (k i)

structure Place (n m : ℕ) (A : Type) where (tree : Tr n m A) (used : Finset (Fin n × Fin m))
instance : MeasurableSpace (Place n m A) := ⊤
instance : DiscreteMeasurableSpace (Place n m A) := ⟨fun _ => trivial⟩
def Place.move : Place n m A → Move n m A
  | ⟨.leaf _, _⟩ => none
  | ⟨.node v .., _⟩ => v
def Place.step : Place n m A → I → Shown 1 → Place n m A
  | ⟨.leaf b, U⟩, _, _ => ⟨.leaf b, U⟩
  | ⟨.node v _ hκ k, U⟩, c, o => ⟨k (pick hκ o c), grow v U⟩
def Place.law (ϱ : Move n m A → Measure (Shown 1)) : Place n m A → PMF (Place n m A)
  | ⟨.leaf b, U⟩ => .pure ⟨.leaf b, U⟩
  | ⟨.node v κ _ k, U⟩ => (Chain.mix (ϱ v) κ).map fun i => ⟨k i, grow v U⟩
theorem step_meas : (x : Place n m A) → Measurable fun p : I × Shown 1 => x.step p.1 p.2
  | ⟨.leaf _, _⟩ => measurable_const
  | ⟨.node v _ hκ k, U⟩ => (Measurable.of_discrete (f := fun i => (⟨k i, grow v U⟩ : Place n m A))).comp (pick_meas hκ)
theorem step_range : (x : Place n m A) → (Set.range fun p : I × Shown 1 => x.step p.1 p.2).Countable
  | ⟨.leaf b, U⟩ => (Set.countable_singleton (⟨.leaf b, U⟩ : Place n m A)).mono (by rintro _ ⟨p, rfl⟩; rfl)
  | ⟨.node v _ hκ k, U⟩ => (Set.countable_range fun i => (⟨k i, grow v U⟩ : Place n m A)).mono
      (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)
section
variable (ϱ : Move n m A → Measure (Shown 1)) [∀ v, IsProbabilityMeasure (ϱ v)]
theorem step_law : (x : Place n m A) →
    (volume.prod (ϱ x.move)).map (fun p : I × Shown 1 => x.step p.1 p.2) = (x.law ϱ).toMeasure
  | ⟨.leaf b, U⟩ => by
    simp only [Place.step, Place.law, Measure.map_const, measure_univ, one_smul, PMF.toMeasure_pure]
  | ⟨.node v κ hκ k, U⟩ => by
    have e : Measurable fun i => (⟨k i, grow v U⟩ : Place n m A) := .of_discrete
    rw [Place.law, ← PMF.toMeasure_map _ _ e, ← pick_law hκ, Measure.map_map e (pick_meas hκ)]
    rfl
theorem avg_run (T : ℕ) (x : Place n m A) :
    avg (WhiteoutG.run (Place.law ϱ) (.pure x) T) (·.tree.won) = x.tree.valT ϱ T := by
  induction T generalizing x with
  | zero => exact avg_pure ..
  | succ T ih =>
    rw [avg_run_succ]; simp only [ih]
    obtain ⟨_ | ⟨v, κ, hκ, k⟩, U⟩ := x
    · rw [Place.law, avg_pure, Tree.valT_leaf, Tree.valT_leaf]
    · rw [Place.law, avg_map, avg_mix _ hκ]; rfl
end

theorem step_used (x : Place n m A) (c o) : (x.step c o).used = grow x.move x.used := by
  obtain ⟨_ | _, U⟩ := x <;> rfl
theorem step_fit {M : ℕ} {x : Place n m A} (h : Fit M x.used x.tree) (c o) : Fit M (x.step c o).used (x.step c o).tree := by
  obtain ⟨_ | _, U⟩ := x
  exacts [h, h.2.2 _]
theorem fit_card {M : ℕ} {U : Finset (Fin n × Fin m)} {t : Tr n m A} (h : Fit M U t) : U.card ≤ M := by
  cases t; exacts [h, h.1]
theorem fit_move {M : ℕ} {x : Place n m A} (h : Fit M x.used x.tree) {B j a}
    (e : x.move = some (B, j, a)) : (B, j) ∉ x.used := by
  obtain ⟨_ | _, U⟩ := x
  · cases e
  · exact h.2.1 B j a e

variable {Pub : Type} [MeasurableSpace Pub] (T : ℕ) (x0 : (Fin n → Pub) → Place n m A)
def coinAt (t : ℕ) (ω : Fin T → I) : I := if h : t < T then ω ⟨t, h⟩ else 0
def now : ∀ t, View (Fin T → I) Pub n 1 t → Place n m A
  | 0, v => x0 v.1.2
  | t + 1, v => (now t v.past).step (coinAt T t v.1.1) (v.2 (Fin.last t))
theorem measurable_past (t : ℕ) : Measurable fun v : View (Fin T → I) Pub n 1 (t + 1) => v.past :=
  measurable_fst.prodMk (Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_snd)
theorem now_range [Countable Pub] : ∀ t, (Set.range (now T x0 t)).Countable
  | 0 => (Set.countable_range x0).mono (by rintro _ ⟨v, rfl⟩; exact ⟨_, rfl⟩)
  | t + 1 => ((now_range t).biUnion fun x _ => step_range x).mono (by
      rintro _ ⟨v, rfl⟩
      exact Set.mem_biUnion ⟨v.past, rfl⟩ ⟨(coinAt T t v.1.1, v.2 (Fin.last t)), rfl⟩)
theorem coinAt_meas (t : ℕ) : Measurable (coinAt T t) := by
  unfold coinAt
  by_cases h : t < T
  · simp only [h, dite_true]; exact measurable_pi_apply _
  · simp only [h, dite_false]; exact measurable_const
theorem now_meas [Countable Pub] [DiscreteMeasurableSpace Pub] : ∀ t, Measurable (now T x0 t)
  | 0 => (Measurable.of_discrete (f := x0)).comp (measurable_snd.comp measurable_fst)
  | t + 1 => Gen.meas_comp_cr (H := View (Fin T → I) Pub n 1 t × Shown 1)
      ((now_meas t).comp measurable_fst) ((now_range T x0 t).mono (by rintro _ ⟨h, rfl⟩; exact ⟨h.1, rfl⟩))
      ((((coinAt_meas T t).comp (measurable_fst.comp measurable_fst)).comp measurable_fst).prodMk measurable_snd)
      (φ := fun x (p : I × Shown 1) => x.step p.1 p.2) step_meas |>.comp
      ((measurable_past T t).prodMk ((measurable_pi_apply (Fin.last t)).comp measurable_snd))
theorem now_fit {M : ℕ} (h : ∀ α, Fit M (x0 α).used (x0 α).tree) : ∀ t v, Fit M (now T x0 t v).used (now T x0 t v).tree
  | 0, v => h _
  | t + 1, v => step_fit (now_fit h t v.past) _ _
theorem now_used (h : ∀ α, (x0 α).used = ∅) : ∀ t v, used (fun t v => (now T x0 t v).move) t v = (now T x0 t v).used
  | 0, v => (h _).symm
  | t + 1, v => by
    have e : used (fun t v => (now T x0 t v).move) (t + 1) v =
        grow (now T x0 t v.past).move (used (fun t v => (now T x0 t v).move) t v.past) := by
      rw [used, grow.eq_def]; cases ((now T x0 t v.past).move : Option (Fin n × Fin m × A)) <;> rfl
    rw [e, now_used h t]; exact (step_used ..).symm
def env [Countable Pub] [DiscreteMeasurableSpace Pub] {M : ℕ} (fit : ∀ α, Fit M (x0 α).used (x0 α).tree)
    (empty : ∀ α, (x0 α).used = ∅) : Environment (Fin T → I) Pub A n m 1 where
  coins := Measure.pi fun _ => volume
  prob := inferInstance
  σ t v := (now T x0 t v).move
  measurable t v := now_meas T x0 t (DiscreteMeasurableSpace.forall_measurableSet {x : Place n m A | x.move = v})
  once t v B j a e := (now_used T x0 empty t v).symm ▸ fit_move (now_fit T x0 fit t v) e

abbrev Nest (T : ℕ) := Renyi.Hist (Unit × (Fin T → I)) (fun _ => Shown 1)
abbrev replayed (α : Fin n → Pub) (t : ℕ) : Nest T t → Place n m A := replay T (0 : I) (fun _ => x0 α) Place.step t
theorem replayed_range (α : Fin n → Pub) : ∀ t, (Set.range (replayed T x0 α t)).Countable
  | 0 => (Set.countable_singleton (x0 α)).mono (by rintro _ ⟨a, rfl⟩; rfl)
  | t + 1 => ((replayed_range α t).biUnion fun x _ => step_range x).mono (by
      rintro _ ⟨h, rfl⟩
      exact Set.mem_biUnion ⟨h.1, rfl⟩ ⟨(Gen.coin T 0 t (Gen.first t h.1), h.2), rfl⟩)
theorem coin_meas (t : ℕ) : Measurable (Gen.coin (A0 := Unit) T (0 : I) t) := by
  unfold Gen.coin
  by_cases h : t < T
  · simp only [h, dite_true]; exact (measurable_pi_apply _).comp measurable_snd
  · simp only [h, dite_false]; exact measurable_const
theorem replayed_meas (α : Fin n → Pub) : ∀ t, Measurable (replayed T x0 α t)
  | 0 => measurable_const
  | t + 1 => Gen.meas_comp_cr (H := Nest T t × Shown 1) ((replayed_meas α t).comp measurable_fst)
      ((replayed_range T x0 α t).mono (by rintro _ ⟨h, rfl⟩; exact ⟨h.1, rfl⟩))
      ((((coin_meas T t).comp (Gen.measurable_first t)).comp measurable_fst).prodMk measurable_snd)
      (φ := fun x (p : I × Shown 1) => x.step p.1 p.2) step_meas
def view (α : Fin n → Pub) : ∀ t, Nest T t → View (Fin T → I) Pub n 1 t
  | 0, a => ((a.2, α), Fin.elim0)
  | t + 1, h => ((view α t h.1).1, Fin.snoc (view α t h.1).2 h.2)
theorem measurable_next (t : ℕ) : Measurable fun p : View (Fin T → I) Pub n 1 t × Shown 1 =>
    ((p.1.1, Fin.snoc p.1.2 p.2) : View (Fin T → I) Pub n 1 (t + 1)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun i => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
theorem view_meas (α : Fin n → Pub) : ∀ t, Measurable (view (n := n) T α t)
  | 0 => (measurable_snd.prodMk measurable_const).prodMk measurable_const
  | t + 1 => (measurable_next T t).comp (((view_meas α t).comp measurable_fst).prodMk measurable_snd)
theorem view_first (α : Fin n → Pub) : ∀ t h, (view (n := n) T α t h).1 = ((Gen.first t h).2, α)
  | 0, _ => rfl
  | t + 1, h => view_first α t h.1
theorem past_view (α : Fin n → Pub) (t : ℕ) (h : Nest T (t + 1)) : (view (n := n) T α (t + 1) h).past = view T α t h.1 :=
  Prod.ext rfl (Fin.init_snoc (α := fun _ => Shown 1) h.2 (view T α t h.1).2)
theorem now_view (α : Fin n → Pub) : ∀ t h, now T x0 t (view T α t h) = replayed T x0 α t h
  | 0, _ => rfl
  | t + 1, h => by
    rw [now, past_view, now_view α t h.1]
    show Place.step _ (coinAt T t (view T α (t + 1) h).1.1) _ = Place.step _ (Gen.coin T 0 t (Gen.first t h.1)) h.2
    have e1 : (view (n := n) T α (t + 1) h).1.1 = (Gen.first t h.1).2 := by rw [view_first]; rfl
    have e2 : (view (n := n) T α (t + 1) h).2 (Fin.last t) = h.2 := by simp only [view, Fin.snoc_last]
    rw [e1, e2]; rfl
end Moulin.Proof.Lines.Game
