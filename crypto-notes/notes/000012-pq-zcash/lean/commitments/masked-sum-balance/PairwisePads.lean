import Masks
/-! Masks from pads on the edges of any graph. -/
set_option linter.unusedSectionVars false
namespace Mask
open Finset
variable {V E G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [AddCommGroup G]
variable (src tgt : E → V)

/-- masks of the parties from the masks of the (oriented) edges -/
def bd : (E → G) →+ (V → G) where
  toFun r := ∑ e, (Pi.single (src e) (r e) - Pi.single (tgt e) (r e))
  map_zero' := by simp
  map_add' r s := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [Pi.add_apply, Pi.single_add]; abel

theorem bd_apply (r : E → G) :
    bd src tgt r = ∑ e, (Pi.single (src e) (r e) - Pi.single (tgt e) (r e) : V → G) := rfl

def Conn : V → V → Prop := Relation.EqvGen fun u v => ∃ e, src e = u ∧ tgt e = v

/-- masks cancel on any vertex set closed under edges -/
theorem closed_sum (Y : Finset V) (hY : ∀ e, src e ∈ Y ↔ tgt e ∈ Y) (r : E → G) :
    ∑ v ∈ Y, bd src tgt r v = 0 := by
  simp only [bd_apply, Finset.sum_apply, Pi.sub_apply]
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  simp [sum_sub_distrib, Pi.single_apply, hY e]

theorem telescope (r : E → G) : ∑ v, bd src tgt r v = 0 :=
  closed_sum src tgt univ (by simp) r

theorem conn_mem {u v : V} (h : Conn src tgt u v) (g : G) :
    (Pi.single u g - Pi.single v g : V → G) ∈ (bd (G := G) src tgt).range := by
  induction h with
  | rel u v h =>
    obtain ⟨e, rfl, rfl⟩ := h
    refine ⟨Pi.single e g, ?_⟩
    rw [bd_apply, sum_eq_single e]
    · simp
    · intro e' _ h; simp [Pi.single_eq_of_ne h]
    · simp
  | refl u => simp
  | symm u v _ ih => simpa using neg_mem ih
  | trans u v w _ _ i1 i2 => simpa using add_mem i1 i2

/-- rep picks a representative of each connected component. The reachable mask vectors are
exactly those summing to zero on every component. -/
theorem range_iff (rep : V → V) (h1 : ∀ v, Conn src tgt v (rep v))
    (h2 : ∀ e, rep (src e) = rep (tgt e)) (y : V → G) :
    y ∈ (bd (G := G) src tgt).range ↔ ∀ k, ∑ v ∈ univ.filter (fun v => rep v = k), y v = 0 := by
  constructor
  · rintro ⟨r, rfl⟩ k
    exact closed_sum src tgt _ (by simp [h2]) r
  · intro h
    have e : y = ∑ v, (Pi.single v (y v) - Pi.single (rep v) (y v) : V → G) := by
      funext u
      have := h u
      rw [sum_filter] at this
      simp only [Finset.sum_apply, Pi.sub_apply, sum_sub_distrib, Pi.single_apply]
      have e2 : ∑ x, (if u = rep x then y x else 0) = 0 := by
        exact (sum_congr rfl fun x _ => by simp [eq_comm]).trans this
      rw [e2]; simp
    rw [e]
    exact sum_mem fun v _ => conn_mem src tgt (h1 v) _

/-- connected graph: onto the zero-sum subgroup -/
theorem connected_surj (v0 : V) (h : ∀ v, Conn src tgt v v0) (y : V → G) (hy : ∑ v, y v = 0) :
    ∃ r, bd src tgt r = y := by
  refine (range_iff src tgt (fun _ => v0) h (fun _ => rfl) y).2 fun k => ?_
  by_cases hk : v0 = k <;> simp [hk, hy]

variable [Fintype G] [DecidableEq G]

theorem fibre_shift (y y' : V → G) (h : y - y' ∈ (bd (G := G) src tgt).range) :
    (univ.filter fun r => bd src tgt r = y).card = (univ.filter fun r => bd src tgt r = y').card := by
  obtain ⟨r0, h0⟩ := h
  refine card_bij' (fun r _ => r - r0) (fun r _ => r + r0) ?_ ?_ (by simp) (by simp)
  · intro r hr; simp only [mem_filter, mem_univ, true_and] at *; rw [map_sub, hr, h0]; abel
  · intro r hr; simp only [mem_filter, mem_univ, true_and] at *; rw [map_add, hr, h0]; abel

/-- Hiding form: two payload vectors a, a' (a i = φ(net i) + terms the coalition knows)
with equal component sums give the same distribution of z = mask + payload. -/
theorem mask_hiding (rep : V → V) (h1 : ∀ v, Conn src tgt v (rep v))
    (h2 : ∀ e, rep (src e) = rep (tgt e)) (a a' z : V → G)
    (h : ∀ k, ∑ v ∈ univ.filter (fun v => rep v = k), a v
            = ∑ v ∈ univ.filter (fun v => rep v = k), a' v) :
    (univ.filter fun r => bd src tgt r + a = z).card
      = (univ.filter fun r => bd src tgt r + a' = z).card := by
  simp only [← eq_sub_iff_add_eq]
  refine fibre_shift src tgt _ _ ((range_iff src tgt rep h1 h2 _).2 fun k => ?_)
  simp [sum_sub_distrib, h k]

/-- Uniformity form: any two views z, z' with equal component sums are equally likely. -/
theorem mask_uniform (rep : V → V) (h1 : ∀ v, Conn src tgt v (rep v))
    (h2 : ∀ e, rep (src e) = rep (tgt e)) (a z z' : V → G)
    (h : ∀ k, ∑ v ∈ univ.filter (fun v => rep v = k), z v
            = ∑ v ∈ univ.filter (fun v => rep v = k), z' v) :
    (univ.filter fun r => bd src tgt r + a = z).card
      = (univ.filter fun r => bd src tgt r + a = z').card := by
  simp only [← eq_sub_iff_add_eq]
  refine fibre_shift src tgt _ _ ((range_iff src tgt rep h1 h2 _).2 fun k => ?_)
  simp [sum_sub_distrib, h k]

/-- On a connected graph, an adaptive adversary that asks each vertex at most once sees what the sampler of Lemma 4
gives. A query is (i, (), g_i). -/
theorem graph_masks {Out : Type*} (v0 : V) (h : ∀ v, Conn src tgt v v0) (t : MaskedSum.Alg (V × Unit × G) G Out)
    (ho : MaskedSum.Once (·.1) t ∅) (p : Out → Prop) :
    MaskedSum.pr (fun r : E → G => p (t.run fun (i, _, g) => bd src tgt r i + g)) =
    MaskedSum.pr (fun u => p (MaskedSum.sampled (fun _ => ()) (fun _ => True) MaskedSum.close₁ u t)) := by
  rw [← MaskedSum.masks_one _ _ t ho p, MaskedSum.pr_eq, MaskedSum.pr_eq]
  refine MaskedSum.ex_hom_range (Z := E → G) (W := V → G) (bd src tgt)
    (MaskedSum.zeroSum G (fun _ => ()) fun _ => True) (AddSubgroup.ext fun y => ⟨?_, fun hy => ?_⟩)
    fun w => MaskedSum.ind (p (t.run fun (i, _, g) => w i + g))
  · rintro ⟨r, rfl⟩ _ _; simpa using telescope src tgt r
  · exact connected_surj src tgt v0 h y (by simpa using hy () trivial)

#print axioms telescope
#print axioms range_iff
#print axioms connected_surj
#print axioms mask_hiding
#print axioms mask_uniform
#print axioms graph_masks
end Mask
