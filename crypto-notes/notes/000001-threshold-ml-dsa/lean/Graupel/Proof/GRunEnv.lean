import Graupel.Proof.GLawGLInterProc
import Graupel.Proof.Gauss.Lemmas.MoulinTrackedBridgeGenB
import Graupel.Proof.Signer.CBridgeEnv
open Graupel.Proof.Signer.Bridge Graupel.Rejection.Abstract
noncomputable section
namespace Graupel.Proof.Run
open Classical MeasureTheory ProbabilityTheory Mldsa Shared.MldsaGraupel Mldsa.LawG Mldsa.LawG.Lb Mldsa.MoulinTracked.Gen Common Graupel.Proof.Hops.Core
open Graupel.Rejection.Abstract (Layout Move)
open Graupel.Proof.Signer.Bridge (Tree grow pick pick_meas pick_law avg_run_succ avg_mix Coins coins coin_meas)
open scoped ENNReal
variable {β J V O : Type} [MeasurableSpace O] [DecidableEq β] [DecidableEq J]

def Fit (M : ℕ) : Finset (β × J) → Signer.Bridge.Tree (Move β J V) O → Prop
  | U, .leaf _ => U.card ≤ M
  | U, .node m _ _ k => U.card ≤ M ∧ (∀ B j a, m = (some (B, j, a) : Option (β × J × V)) → (B, j) ∉ U) ∧
      ∀ n, Fit M (grow m U) (k n)
structure Spot (β J V O : Type) [MeasurableSpace O] where (tree : Signer.Bridge.Tree (Move β J V) O) (used : Finset (β × J))
instance : MeasurableSpace (Spot β J V O) := ⊤
instance : DiscreteMeasurableSpace (Spot β J V O) := ⟨fun _ => trivial⟩

def Spot.move : Spot β J V O → Move β J V
  | ⟨.leaf _, _⟩ => (none : Option _)
  | ⟨.node m .., _⟩ => m
def Spot.step : Spot β J V O → unitInterval → O → Spot β J V O
  | ⟨.leaf b, U⟩, _, _ => ⟨.leaf b, U⟩
  | ⟨.node m _ hκ k, U⟩, c, o => ⟨k (pick hκ o c), grow m U⟩
def Spot.law (ϱ : Move β J V → Measure O) : Spot β J V O → PMF (Spot β J V O)
  | ⟨.leaf b, U⟩ => .pure ⟨.leaf b, U⟩
  | ⟨.node m κ _ k, U⟩ => (Signer.Chain.mix (ϱ m) κ).map fun n => ⟨k n, grow m U⟩
theorem step_meas : (x : Spot β J V O) → Measurable fun p : unitInterval × O => x.step p.1 p.2
  | ⟨.leaf _, _⟩ => measurable_const
  | ⟨.node m _ hκ k, U⟩ => (Measurable.of_discrete (f := fun n => (⟨k n, grow m U⟩ : Spot β J V O))).comp (pick_meas hκ)
theorem step_range : (x : Spot β J V O) → (Set.range fun p : unitInterval × O => x.step p.1 p.2).Countable
  | ⟨.leaf b, U⟩ => (Set.countable_singleton (⟨.leaf b, U⟩ : Spot β J V O)).mono (by rintro _ ⟨p, rfl⟩; rfl)
  | ⟨.node m _ hκ k, U⟩ => (Set.countable_range fun n => (⟨k n, grow m U⟩ : Spot β J V O)).mono
      (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)
section
variable (ϱ : Move β J V → Measure O) [∀ m, IsProbabilityMeasure (ϱ m)]
theorem step_law : (x : Spot β J V O) →
    (volume.prod (ϱ x.move)).map (fun p : unitInterval × O => x.step p.1 p.2) = (x.law ϱ).toMeasure
  | ⟨.leaf b, U⟩ => by
    simp only [Spot.step, Spot.law, Measure.map_const, measure_univ, one_smul, PMF.toMeasure_pure]
  | ⟨.node m κ hκ k, U⟩ => by
    have e : Measurable fun n => (⟨k n, grow m U⟩ : Spot β J V O) := .of_discrete
    rw [Spot.law, ← PMF.toMeasure_map _ _ e, ← pick_law hκ, Measure.map_map e (pick_meas hκ)]
    rfl
theorem avg_run (T : ℕ) (x : Spot β J V O) :
    avg (WhiteoutG.run (Spot.law ϱ) (.pure x) T) (·.tree.won) = x.tree.valT ϱ T := by
  induction T generalizing x with
  | zero => exact avg_pure ..
  | succ T ih =>
    rw [avg_run_succ]; simp only [ih]
    obtain ⟨_ | ⟨m, κ, hκ, k⟩, U⟩ := x
    · rw [Spot.law, avg_pure, Tree.valT_leaf, Tree.valT_leaf]
    · rw [Spot.law, avg_map, avg_mix _ hκ]; rfl
end

section
variable (T : ℕ) (x₀ : Spot β J V O)
abbrev now (t : ℕ) : History (Coins T) (fun _ => O) t → Spot β J V O := replay T 0 (fun _ => x₀) Spot.step t
theorem now_range : ∀ t, (Set.range (now T x₀ t)).Countable
  | 0 => (Set.countable_singleton x₀).mono (by rintro _ ⟨a, rfl⟩; rfl)
  | t + 1 => ((now_range t).biUnion fun x _ => step_range x).mono (by
      rintro _ ⟨h, rfl⟩
      exact Set.mem_biUnion ⟨h.1, rfl⟩ ⟨(coin T 0 t (MoulinTracked.Gen.first t h.1), h.2), rfl⟩)
theorem now_meas : ∀ t, Measurable (now T x₀ t)
  | 0 => measurable_const
  | t + 1 => meas_comp_cr (H := History (Coins T) (fun _ => O) t × O) ((now_meas t).comp measurable_fst)
      ((now_range T x₀ t).mono (by rintro _ ⟨h, rfl⟩; exact ⟨h.1, rfl⟩))
      ((((coin_meas T t).comp (measurable_first t)).comp measurable_fst).prodMk measurable_snd)
      (φ := fun x (p : unitInterval × O) => x.step p.1 p.2) step_meas
def moves (t : ℕ) (h : History (Coins T) (fun _ => O) t) : Move β J V := (now T x₀ t h).move
theorem moves_meas (t : ℕ) : Measurable (moves T x₀ t) :=
  (Measurable.of_discrete (f := Spot.move)).comp (now_meas T x₀ t)
theorem step_used (x : Spot β J V O) (c o) : (x.step c o).used = grow x.move x.used := by
  obtain ⟨_ | _, U⟩ := x <;> rfl
theorem step_fit {M : ℕ} {x : Spot β J V O} (h : Fit M x.used x.tree) (c o) : Fit M (x.step c o).used (x.step c o).tree := by
  obtain ⟨_ | _, U⟩ := x
  exacts [h, h.2.2 _]
theorem now_fit {M : ℕ} (h : Fit M x₀.used x₀.tree) : ∀ t a, Fit M (now T x₀ t a).used (now T x₀ t a).tree
  | 0, _ => h
  | t + 1, a => step_fit (now_fit h t a.1) _ _
theorem fit_card {M : ℕ} {U : Finset (β × J)} {t : Signer.Bridge.Tree (Move β J V) O} (h : Fit M U t) : U.card ≤ M := by
  cases t; exacts [h, h.1]
theorem fit_move {M : ℕ} {x : Spot β J V O} (h : Fit M x.used x.tree) {B j a}
    (e : x.move = (some (B, j, a) : Option (β × J × V))) : (B, j) ∉ x.used := by
  obtain ⟨_ | _, U⟩ := x
  · cases e
  · exact h.2.1 B j a e
end

variable {Λ ι : Type} (T : ℕ) (x₀ : Spot β J V (Shown Λ ι))
theorem now_used (h : x₀.used = ∅) : ∀ t a, used (moves T x₀) t a = (now T x₀ t a).used
  | 0, _ => h.symm
  | t + 1, a => by
    have e : used (moves T x₀) (t + 1) a = grow (moves T x₀ t a.1) (used (moves T x₀) t a.1) := by
      rw [used, grow.eq_def]; cases (moves T x₀ t a.1 : Option (β × J × V)) <;> rfl
    rw [e, now_used h t]; exact (step_used ..).symm

variable [Fintype β] [Fintype J] [Fintype ι] [DecidableEq ι] [Fintype Λ] [Countable V] {Y : Layout ι J} {Ξ : Type} [Fintype Ξ]
theorem respond_prob (S : Source Ξ ι) (ρ : ℝ) {A : Tests Y V Λ Ξ} (h : Inter.Ok A) (ξ : β → Ξ) (m : Move β J V) :
    IsProbabilityMeasure (respond S ρ A ξ m) := ⟨Inter.respond_univ h.pa h.pr h.tot ξ m⟩
def drawn (S : Source Ξ ι) (β : Type) [Fintype β] [DecidableEq β] (f : (β → Ξ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) * f ξ
theorem proc_eq (S : Source Ξ ι) (ρ : ℝ) {A : Tests Y V Λ Ξ} (h : Inter.Ok A) :
    process S ρ A (coins T) (moves T x₀) (moves_meas T x₀) T (now T x₀ T ⁻¹' {x | x.tree = .leaf true}) =
      drawn S β fun ξ => x₀.tree.valT (respond S ρ A ξ) T := by
  rw [process, Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  congr 1
  set ϱ := respond S ρ A ξ
  have := respond_prob S ρ h ξ
  let k : Kernel (Spot β J V (Shown Λ ι)) (Shown Λ ι) := ⟨fun x => ϱ x.move, .of_discrete⟩
  have : IsMarkovKernel k := ⟨fun x => this x.move⟩
  have e : (fun t => step ϱ (moves T x₀ t) (moves_meas T x₀ t)) = fun t => k.comap (now T x₀ t) (now_meas T x₀ t) := by
    funext t; ext1 a; rfl
  have g := genLaw (Spot β J V (Shown Λ ι)) unitInterval (Shown Λ ι) Unit (.dirac ()) volume k (fun _ => x₀) Spot.step T 0
    (.pure x₀) (Spot.law ϱ) measurable_const (by simp [PMF.toMeasure_pure]) step_meas step_range (step_law ϱ)
    (now_meas T x₀) (now_range T x₀) T le_rfl
  show _ = x₀.tree.valT ϱ T
  rw [e, ← Measure.map_apply (now_meas T x₀ T) .of_discrete, g, ← avg_run, PMF.toMeasure_apply _ .of_discrete]
  refine tsum_congr fun ⟨t, U⟩ => ?_
  rcases t with (_ | _) | _ <;> simp [Tree.won, Hop.indB]

theorem tree_bound {S : Source Ξ ι} {ρ : ℝ} {A : Tests Y V Λ Ξ} {a : ℕ} {s0 σ eps : ℝ} (G : Concl S ρ A a s0 σ eps)
    (h : Inter.Ok A) {M : ℕ} {t : Signer.Bridge.Tree (Move β J V) (Shown Λ ι)} (fit : Fit M ∅ t) :
    drawn S β (fun ξ => t.val (respond S ρ A ξ)) ≤
      ENNReal.ofReal (s0 ^ min (Fintype.card β) M * σ ^ M) ^ (1 / (a : ℝ)) *
        drawn S β (fun ξ => t.val (respond S ρ A.simulated ξ)) ^ (((a : ℝ) - 1) / a) +
      (min (Fintype.card β) M : ℕ) * ENNReal.ofReal eps := by
  have θ : 0 ≤ ((a : ℝ) - 1) / a := by
    rcases a with _ | a
    · simp
    · push_cast; rw [add_sub_cancel_right]; positivity
  have e : drawn S β (fun ξ => t.val (respond S ρ A ξ)) = ⨆ T, drawn S β fun ξ => t.valT (respond S ρ A ξ) T := by
    simp only [drawn, Tree.val_eq, ENNReal.mul_iSup, ← tsum_fintype (L := .unconditional _)]
    exact Tree.tsum_iSup fun ξ _ _ l => mul_le_mul_right (Tree.valT_mono t l) _
  rw [e]
  refine iSup_le fun T => ?_
  have := G β (Coins T) (coins T) (moves T ⟨t, ∅⟩) (moves_meas T _)
    (fun n c B j b m => (now_used T ⟨t, ∅⟩ rfl n c).symm ▸ fit_move (now_fit T ⟨t, ∅⟩ fit n c) m) T M
    (fun c => (now_used T ⟨t, ∅⟩ rfl T c).symm ▸ fit_card (now_fit T ⟨t, ∅⟩ fit T c)) _ (now_meas T ⟨t, ∅⟩ T (.of_discrete
      (s := {x | x.tree = .leaf true})))
  rw [proc_eq T _ S ρ h, proc_eq T _ S ρ h.sim] at this
  refine this.trans ?_
  gcongr
  exact Finset.sum_le_sum fun ξ _ => mul_le_mul_right (Tree.valT_le_val t T) _
end Graupel.Proof.Run
