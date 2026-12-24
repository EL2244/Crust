import Refine.GlazeNamed.Statement.Programs
import Refine.Glaze.Proof.Apart
import Common.Tools.Given
import Common.Ladder.Proof.Each
import Mathlib.Probability.Independence.InfinitePi
/-! # Samplers on uniform bytes -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical MeasureTheory ProbabilityTheory
open scoped ENNReal
open Common (Bytes each unif)
open Mldsa (read)
variable {α β γ : Type}

abbrev Sampler (α : Type) := Flow → ℕ → Option (α × ℕ)
instance : IsProbabilityMeasure flows := by unfold flows; infer_instance

/-- Membership in E depends on the places in s alone. -/
def Dep (s : Finset ℕ) (E : Set Flow) : Prop := ∀ f ∈ E, ∀ f' : Flow, (∀ n ∈ s, f' n = f n) → f' ∈ E
theorem Dep.eq {s E} (h : Dep s E) : E = (fun (f : Flow) (i : s) => f i) ⁻¹' ((fun (f : Flow) (i : s) => f i) '' E) := by
  ext f
  exact ⟨fun hf => ⟨f, hf, rfl⟩, fun ⟨g, hg, e⟩ => h g hg f fun n hn => (congrFun e ⟨n, hn⟩).symm⟩
theorem Dep.measurable {s E} (h : Dep s E) : MeasurableSet E := by
  rw [h.eq]
  exact Measurable.of_eval (fun i => measurable_pi_apply _) (MeasurableSet.of_discrete)
theorem Dep.inter {s t E F} (h : Dep s E) (h' : Dep t F) (d : Disjoint s t) : flows (E ∩ F) = flows E * flows F := by
  have i : iIndepFun (fun (i : ℕ) (f : Flow) => f i) flows := iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have := (i.indepFun_finset s t d fun _ => measurable_pi_apply _).measure_inter_preimage_eq_mul
    ((fun (f : Flow) (i : s) => f i) '' E) ((fun (f : Flow) (i : t) => f i) '' F) .of_discrete .of_discrete
  rwa [← h.eq, ← h'.eq] at this
theorem cylinder (s : Finset ℕ) (f : Flow) : flows {f' | ∀ n ∈ s, f' n = f n} = 256⁻¹ ^ s.card := by
  have : {f' : Flow | ∀ n ∈ s, f' n = f n} = (s : Set ℕ).pi fun n => {f n} := by ext; simp
  rw [this, flows, Measure.infinitePi_pi _ fun _ _ => .of_discrete]
  simp

/-- The streams on which S ends at j with a, and those on which it ends with a. -/
def atom (S : Sampler α) (i : ℕ) (y : α × ℕ) : Set Flow := {f | S f i = some y}
def gives (S : Sampler α) (i : ℕ) (a : α) : Set Flow := {f | ∃ j, S f i = some (a, j)}
theorem atom_dep {S : Sampler α} (h : Local S) (i y) : Dep (Finset.Ico i y.2) (atom S i y) := fun f hf f' e =>
  (h f i y.1 y.2 hf).2 f' fun n a b => e n (Finset.mem_Ico.2 ⟨a, b⟩)
theorem atom_apart (S : Sampler α) (i) : Pairwise (Function.onFun Disjoint (atom S i)) := fun _ _ n =>
  Set.disjoint_left.2 fun _ a b => n (Option.some.inj (a.symm.trans b))
theorem gives_eq (S : Sampler α) (i a) : gives S i a = ⋃ j, atom S i (a, j) := by ext; simp [gives, atom]
theorem gives_sum {S : Sampler α} (h : Local S) (i a) (E : Set Flow) (hE : MeasurableSet E) :
    flows (E ∩ gives S i a) = ∑' j, flows (E ∩ atom S i (a, j)) := by
  rw [gives_eq, Set.inter_iUnion, measure_iUnion]
  · exact fun j j' n => ((atom_apart S i (by simpa using n : (a, j) ≠ (a, j'))).mono Set.inter_subset_right Set.inter_subset_right)
  · exact fun j => hE.inter (atom_dep h i _).measurable
theorem gives_mass {S : Sampler α} (h : Local S) (i a) : flows (gives S i a) = ∑' j, flows (atom S i (a, j)) := by
  simpa using gives_sum h i a _ .univ
/-- What is drawn after a place does not depend on what was drawn before it. -/
theorem atom_gives {S : Sampler α} {T : Sampler β} (h : Local S) (h' : Local T) (i y b) :
    flows (atom S i y ∩ gives T y.2 b) = flows (atom S i y) * flows (gives T y.2 b) := by
  rw [gives_sum h' _ _ _ (atom_dep h i y).measurable, gives_mass h', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => (atom_dep h i y).inter (atom_dep h' _ _) ?_
  simp only [Finset.disjoint_left, Finset.mem_Ico]
  omega
theorem gives_bind [Countable α] {S : Sampler α} {T : α → Sampler β} (h : Local S) (h' : ∀ a, Local (T a)) (i b) :
    flows (gives (fun f i => (S f i).bind fun y => T y.1 f y.2) i b) = ∑' y : α × ℕ, flows (atom S i y) * flows (gives (T y.1) y.2 b) := by
  have : gives (fun f i => (S f i).bind fun y => T y.1 f y.2) i b = ⋃ y, atom S i y ∩ gives (T y.1) y.2 b := by
    ext f
    simp only [gives, atom, Set.mem_ofPred_eq, Option.bind_eq_some_iff, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨j, y, a, c⟩ => ⟨y, a, j, c⟩, fun ⟨y, a, j, c⟩ => ⟨j, y, a, c⟩⟩
  rw [this, measure_iUnion]
  · exact tsum_congr fun y => atom_gives h (h' _) i y b
  · exact fun y y' n => (atom_apart S i n).mono Set.inter_subset_left Set.inter_subset_left
  · intro y
    rw [gives_eq]
    exact (atom_dep h i y).measurable.inter (.iUnion fun j => (atom_dep (h' _) _ _).measurable)

/-- S reads forward, and has the law p from each place. -/
structure Law (S : Sampler α) (p : PMF α) : Prop where
  near : Local S
  mass : ∀ i a, flows (gives S i a) = p a

namespace Law
theorem ret (a : α) : Law (fun _ i => some (a, i)) (PMF.pure a) := ⟨.ret a, fun i b => by
  by_cases e : b = a
  · subst e; simp [gives]
  · simp [gives, e, Ne.symm e]⟩
theorem bind [Countable α] {S : Sampler α} {T : α → Sampler β} {p q} (h : Law S p) (h1 : ∀ a, Local (T a))
    (h2 : ∀ a ∈ p.support, Law (T a) (q a)) : Law (fun f i => (S f i).bind fun y => T y.1 f y.2) (p.bind q) :=
  ⟨h.near.bind h1, fun i b => by
    rw [gives_bind h.near h1, ENNReal.tsum_prod', PMF.bind_apply]
    refine tsum_congr fun a => ?_
    by_cases c : a ∈ p.support
    · simp only [(h2 a c).mass, ENNReal.tsum_mul_right, ← gives_mass h.near, h.mass]
    · have z : p a = 0 := by simpa using c
      have := (gives_mass h.near i a).symm.trans ((h.mass i a).trans z)
      simp [z, ENNReal.tsum_eq_zero.1 this]⟩
theorem map [Countable α] {S : Sampler α} {p} (h : Law S p) (g : α → β) :
    Law (fun f i => (S f i).map fun y => (g y.1, y.2)) (p.map g) := by
  have := h.bind (fun a => Local.ret (g a)) fun a _ => ret (g a)
  simpa only [Option.map_eq_bind, Function.comp_def, PMF.map] using this
theorem congr {S S' : Sampler α} {p p'} (h : Law S p) (e : ∀ f i, S' f i = S f i) (e' : p' = p) : Law S' p' := by
  obtain rfl : S' = S := funext fun f => funext (e f)
  exact e' ▸ h
theorem pos {S : Sampler α} {p} (h : Law S p) {f i y} (e : S f i = some y) : y.1 ∈ p.support := by
  have : flows {f' | ∀ n ∈ Finset.Ico i y.2, f' n = f n} ≤ flows (gives S i y.1) :=
    measure_mono fun f' hf => ⟨y.2, atom_dep h.near i y f e f' hf⟩
  rw [cylinder, h.mass] at this
  exact fun z => by simp [z] at this
theorem hasLaw [Countable α] {S : Sampler α} {p} (h : Law S p) (g : α → β) {q} (e : q = p.map g) : HasLaw S g q := ⟨h.near, fun i b => by
  rw [e, ← (h.map g).mass i b]
  congr 1
  ext f
  rcases c : S f i with _ | ⟨a, j⟩ <;> simp [gives, c]⟩
/-- A loop that draws by S until k keeps a value. -/
theorem loop [Countable α] {S : Sampler α} {R : Sampler β} {p} (h : Law S p) (k : α → Option β) (d : β) (hR : Local R)
    (step : ∀ f i, R f i = (S f i).bind fun y => (k y.1).elim (R f y.2) fun b => some (b, y.2))
    (some' : ∃ a ∈ p.support, (k a).isSome) : Law R ((Common.given p fun a => (k a).isSome).map fun a => (k a).getD d) := by
  refine ⟨hR, fun i b => ?_⟩
  have P0 : p.toOuterMeasure {a | (k a).isSome} ≠ 0 := Common.event_ne_zero_iff.2 (let ⟨a, x, y⟩ := some'; ⟨a, y, x⟩)
  set P := p.toOuterMeasure {a | (k a).isSome} with hP
  set N := p.toOuterMeasure {a | (k a).isSome}ᶜ with hN
  have one : P + N = 1 := Common.event_compl p _
  have Pt : P ≠ ⊤ := Common.event_ne_top _ _
  set c := ∑' a, if k a = some b then p a else 0 with hc
  have near (a : α) : Local fun f j => (k a).elim (R f j) fun b => some (b, j) := by
    cases k a
    · exact hR
    · exact .ret _
  have key (i : ℕ) (m : ℝ≥0∞) : c + N * m = ∑' y : α × ℕ, flows (atom S i y) * (k y.1).elim m fun b' => if b' = b then 1 else 0 := by
    rw [ENNReal.tsum_prod', hN, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right, hc, ← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    simp only [ENNReal.tsum_mul_right, ← gives_mass h.near, h.mass]
    cases e : k a <;> simp [e]
  have turn (i : ℕ) : flows (gives R i b) =
      ∑' y : α × ℕ, flows (atom S i y) * (k y.1).elim (flows (gives R y.2 b)) fun b' => if b' = b then 1 else 0 := by
    rw [show R = fun f i => (S f i).bind fun y => (k y.1).elim (R f y.2) fun b => some (b, y.2) from funext fun f => funext (step f),
      gives_bind h.near near]
    refine tsum_congr fun y => ?_
    rw [← show R = fun f i => (S f i).bind fun y => (k y.1).elim (R f y.2) fun b => some (b, y.2) from funext fun f => funext (step f)]
    cases k y.1 with
    | none => rfl
    | some b' => simp only [Option.elim]; rw [(ret b').mass, PMF.pure_apply]; simp only [eq_comm]
  have hi : (⨆ i, flows (gives R i b)) * P ≤ c := by
    set M := ⨆ i, flows (gives R i b)
    have Mt : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun _ => prob_le_one)
    have : M ≤ c + N * M := iSup_le fun i => by
      rw [turn, key i]
      refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right ?_ _
      cases k y.1
      · exact le_iSup (fun i => flows (gives R i b)) _
      · exact le_rfl
    have e : M = M * P + N * M := by rw [mul_comm N, ← mul_add, one, mul_one]
    exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (Common.event_ne_top _ _) Mt) (e.ge.trans this)
  have lo : c ≤ (⨅ i, flows (gives R i b)) * P := by
    set M := ⨅ i, flows (gives R i b)
    have Mt : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((iInf_le _ 0).trans prob_le_one)
    have : c + N * M ≤ M := le_iInf fun i => by
      rw [turn, key i]
      refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right ?_ _
      cases k y.1
      · exact iInf_le (fun i => flows (gives R i b)) _
      · exact le_rfl
    have e : M = M * P + N * M := by rw [mul_comm N, ← mul_add, one, mul_one]
    exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (Common.event_ne_top _ _) Mt) (this.trans e.le)
  have eq : flows (gives R i b) * P = c := le_antisymm
    ((mul_le_mul_left (le_iSup (fun i => flows (gives R i b)) i) _).trans hi) (lo.trans (mul_le_mul_left (iInf_le _ i) _))
  rw [PMF.map_apply, ← (ENNReal.mul_left_inj P0 Pt), eq, ← ENNReal.tsum_mul_right, hc]
  refine tsum_congr fun a => ?_
  rw [Common.given_apply P0, ← hP]
  cases e : k a with
  | none => simp
  | some x =>
    by_cases z : x = b
    · simp [z, mul_assoc, ENNReal.inv_mul_cancel P0 Pt]
    · simp [z, Ne.symm z]
end Law

end Refine.Glaze.Play
