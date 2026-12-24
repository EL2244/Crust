import Refine.Glaze.Statement.GameStreams
import Refine.Glaze.Proof.Game.Laws.Loops
/-! # A stream that begins with a tape -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical MeasureTheory ProbabilityTheory
open scoped ENNReal
open Common (unif)
variable {α : Type} {L : ℕ} {S : Sampler α}

def glue (tape : Fin L → Fin 256) (f : Flow) : Flow := fun n => if h : n < L then tape ⟨n, h⟩ else f n
def begins (tape : Fin L → Fin 256) : Set Flow := {f | ∀ n ∈ Finset.range L, f n = glue tape f n}
theorem begins_dep (tape : Fin L → Fin 256) : Dep (Finset.range L) (begins tape) := fun f hf f' e n hn => by
  rw [e n hn, hf n hn]; simp only [glue, Finset.mem_range.1 hn, dite_true]
theorem begins_mass (tape : Fin L → Fin 256) : flows (begins tape) = unif (Fin L → Fin 256) tape := by
  have : begins tape = {f | ∀ n ∈ Finset.range L, f n = glue tape 0 n} := by
    ext f; refine forall₂_congr fun n hn => ?_; simp only [glue, Finset.mem_range.1 hn, dite_true]
  rw [this, cylinder]; simp [ENNReal.inv_pow]
theorem glued {s E} (h : Dep s E) (tape : Fin L → Fin 256) : Dep (s \ Finset.range L) (glue tape ⁻¹' E) := fun f hf f' e =>
  h _ hf _ fun n hn => by
    unfold glue; split
    · rfl
    · exact e n (by simp_all)
theorem split {s E} (h : Dep s E) : flows E = ∑' tape : Fin L → Fin 256, unif (Fin L → Fin 256) tape * flows (glue tape ⁻¹' E) := by
  have same {tape : Fin L → Fin 256} {f} (hf : f ∈ begins tape) : glue tape f = f := funext fun n => by
    by_cases c : n < L
    · exact (hf n (Finset.mem_range.2 c)).symm
    · exact dif_neg c
  have : E = ⋃ tape : Fin L → Fin 256, begins tape ∩ glue tape ⁻¹' E := by
    ext f
    refine ⟨fun hf => Set.mem_iUnion.2 ⟨fun n => f n, ?_⟩, fun hf => ?_⟩
    · have b : f ∈ begins fun n : Fin L => f n := fun n hn => by simp only [glue, Finset.mem_range.1 hn, dite_true]
      exact ⟨b, by rwa [Set.mem_preimage, same b]⟩
    · obtain ⟨tape, b, e⟩ := Set.mem_iUnion.1 hf
      rwa [Set.mem_preimage, same b] at e
  conv_lhs => rw [this]
  rw [measure_iUnion]
  · exact tsum_congr fun tape => by rw [(begins_dep tape).inter (glued h tape) Finset.disjoint_sdiff, begins_mass]
  · refine fun t t' n => Set.disjoint_left.2 fun f a b => n (funext fun m => ?_)
    have := (a.1 m (by simp)).symm.trans (b.1 m (by simp))
    simpa only [glue, m.isLt, dite_true] using this
  · exact fun tape => (begins_dep tape).measurable.inter (glued h tape).measurable
theorem glued_sum (h : Local S) (tape : Fin L → Fin 256) (v) :
    flows (glue tape ⁻¹' gives S 0 v) = ∑' j, flows (glue tape ⁻¹' atom S 0 (v, j)) := by
  rw [gives_eq, Set.preimage_iUnion, measure_iUnion]
  · exact fun j j' n => (atom_apart S 0 (by simpa using n : (v, j) ≠ (v, j'))).preimage _
  · exact fun j => (glued (atom_dep h 0 _) tape).measurable
theorem split_gives (h : Local S) (v) :
    flows (gives S 0 v) = ∑' tape : Fin L → Fin 256, unif (Fin L → Fin 256) tape * flows (glue tape ⁻¹' gives S 0 v) := by
  simp only [gives_mass h, glued_sum h, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun j => split (atom_dep h 0 _)
theorem glued_total [Countable α] {p} (h : Law S p) (tape : Fin L → Fin 256) :
    HasSum (fun v => flows (glue tape ⁻¹' gives S 0 v)) 1 := by
  have le (t : Fin L → Fin 256) : ∑' v, flows (glue t ⁻¹' gives S 0 v) ≤ 1 := by
    rw [← measure_iUnion]
    · exact prob_le_one
    · exact fun v v' n => Set.disjoint_left.2 fun f ⟨_, a⟩ ⟨_, b⟩ => n (Prod.mk.inj (Option.some.inj (a.symm.trans b))).1
    · intro v
      rw [gives_eq, Set.preimage_iUnion]
      exact .iUnion fun j => (glued (atom_dep h.near 0 _) t).measurable
  have all : ∑' t : Fin L → Fin 256, unif (Fin L → Fin 256) t * ∑' v, flows (glue t ⁻¹' gives S 0 v) = 1 := by
    simp only [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    simp only [← split_gives h.near, h.mass, p.tsum_coe]
  rw [ENNReal.summable.hasSum_iff]
  by_contra c
  have lt := ENNReal.tsum_lt_tsum (f := fun t => unif (Fin L → Fin 256) t * ∑' v, flows (glue t ⁻¹' gives S 0 v))
    (g := fun t => unif (Fin L → Fin 256) t) (i := tape) (by rw [all]; simp) (fun t => mul_le_of_le_one_right' (le t)) (by
      have := ENNReal.mul_lt_mul_right (a := unif (Fin L → Fin 256) tape) (by simp) (PMF.apply_ne_top _ _) (lt_of_le_of_ne (le tape) c)
      rwa [mul_one] at this)
  rw [all, PMF.tsum_coe] at lt
  exact lt.false
variable [Inhabited α] [Countable α] {p : PMF α}
theorem beyond_apply (h : Law S p) (tape : Fin L → Fin 256) (v) : beyond S tape v = flows (glue tape ⁻¹' gives S 0 v) := by
  exact congrFun (congrArg Subtype.val (dif_pos (glued_total h tape) : beyond S tape = ⟨_, glued_total h tape⟩)) v
theorem beyond_fair (h : Law S p) : (unif (Fin L → Fin 256)).bind (beyond S) = p := by
  ext v
  simp only [PMF.bind_apply, beyond_apply h, ← split_gives h.near, h.mass]
theorem beyond_pure (h : Law S p) {f v j} (hj : j ≤ L) (e : S f 0 = some (v, j)) : beyond (L := L) S (fun n => f n) = PMF.pure v := by
  have all (g : Flow) : S (glue (L := L) (fun n => f n) g) 0 = some (v, j) := (h.near f 0 v j e).2 _ fun n _ c => dif_pos (by omega)
  ext w
  rw [beyond_apply h, PMF.pure_apply]
  split
  · rename_i c
    rw [show glue _ ⁻¹' gives S 0 w = Set.univ from Set.eq_univ_of_forall fun g => ⟨j, c ▸ all g⟩, measure_univ]
  · rename_i c
    rw [show glue _ ⁻¹' gives S 0 w = ∅ from Set.eq_empty_of_forall_notMem fun g ⟨_, a⟩ =>
      c (Prod.mk.inj (Option.some.inj (a.symm.trans (all g)))).1, measure_empty]
/-- What the sampler reads from a stream has mass, whatever the length of the tape. -/
theorem beyond_pos (h : Law S p) {f v j} (e : S f 0 = some (v, j)) : v ∈ (beyond (L := L) S fun n => f n).support := by
  have : flows {g | ∀ n ∈ Finset.range j, g n = f n} ≤ flows (glue (L := L) (fun n => f n) ⁻¹' gives S 0 v) :=
    measure_mono fun g hg => ⟨j, (h.near f 0 v j e).2 _ fun n _ c => by
      unfold glue; split
      · rfl
      · exact hg n (Finset.mem_range.2 c)⟩
  rw [cylinder, ← beyond_apply h] at this
  exact fun z => by simp [z] at this

end Refine.Glaze.Play
