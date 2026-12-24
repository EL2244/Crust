import Gyre.Reshare.Statement
import Gyre.Engine.Statement.Sharing
import Gyre.Circuit.Proof.Base
/-! # The set of givers that a newcomer takes -/
noncomputable section
namespace Gyre.Reshare
open Common Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly)
variable {p : Setup} {c : Committee p} {J G : Finset (Party p)} {v v' : Party p → List Fq}

/-- The polynomials `P` have the committee's degree and pass through the vectors `v` of the givers `G`. -/
def Committee.Through (c : Committee p) (v : Party p → List Fq) (G : Finset (Party p)) (P : Fin (5 * 256) → Poly p) : Prop :=
  ∀ k, c.cut (P k) = P k ∧ ∀ i ∈ G, c.at (P k) i = (v i).getD k 0
/-- The set of givers that a newcomer takes. -/
def chosen (c : Committee p) (J : Finset (Party p)) (v : Party p → List Fq) : Option (Finset (Party p)) :=
  ((J.powersetCard (max (2 * c.f + 1) (#J - c.f))).filter fun G => ∃ P, c.Through v G P).toList.head?
theorem pick_eq (c : Committee p) (J v) : pick c J v = (chosen c J v).map fun G k => epsilon (c.Through v G) k 0 := by
  unfold pick chosen
  exact congrArg (fun F : Finset (Finset (Party p)) => F.toList.head?.map _) (filter_congr fun _ _ => Iff.rfl)
theorem Committee.Through.mono {G' P} (h : c.Through v G P) (hG : G' ⊆ G) : c.Through v G' P :=
  fun k => ⟨(h k).1, fun i hi => (h k).2 i (hG hi)⟩
/-- The set that is taken has at least `2 f + 1` givers and leaves out at most `f`. -/
theorem chosen_some (h : chosen c J v = some G) : G ⊆ J ∧ 2 * c.f + 1 ≤ #G ∧ #J ≤ #G + c.f ∧ ∃ P, c.Through v G P := by
  have := mem_filter.1 (mem_toList.1 (List.mem_of_mem_head? h))
  obtain ⟨a, b⟩ := mem_powersetCard.1 this.1
  exact ⟨a, by omega, by omega, this.2⟩
/-- The choice depends only on which sets fit. -/
theorem chosen_congr (h : ∀ G ⊆ J, 2 * c.f + 1 ≤ #G → ((∃ P, c.Through v G P) ↔ ∃ P, c.Through v' G P)) :
    chosen c J v = chosen c J v' :=
  congrArg (fun F : Finset (Finset (Party p)) => F.toList.head?)
    (filter_congr fun G hG => h G (mem_powersetCard.1 hG).1 ((le_max_left _ _).trans (mem_powersetCard.1 hG).2.ge))
/-- Some set is taken if and only if some large set fits. -/
theorem chosen_eq_none : chosen c J v = none ↔ ∀ G ⊆ J, 2 * c.f + 1 ≤ #G → #J ≤ #G + c.f → ¬ ∃ P, c.Through v G P := by
  unfold chosen
  rw [List.head?_eq_none_iff, toList_eq_nil, filter_eq_empty_iff]
  refine ⟨fun h G a b d ⟨P, hP⟩ => ?_, fun h G hG => ?_⟩
  · obtain ⟨G', e, n⟩ := exists_subset_card_eq (show max (2 * c.f + 1) (#J - c.f) ≤ #G by omega)
    exact h (mem_powersetCard.2 ⟨e.trans a, n⟩) ⟨P, hP.mono e⟩
  · obtain ⟨a, b⟩ := mem_powersetCard.1 hG
    exact h G a (by omega) (by omega)
theorem chosen_self (hc : #J = 2 * c.f + 1) (h : ∃ P, c.Through v J P) : chosen c J v = some J := by
  rcases e : chosen c J v with _ | G
  · exact absurd h (chosen_eq_none.1 e J Subset.rfl hc.ge (Nat.le_add_right _ _))
  · obtain ⟨a, b, -⟩ := chosen_some e
    rw [eq_of_subset_of_card_le a (by omega)]
theorem pick_some {x} (h : pick c J v = some x) : ∃ G ⊆ J, 2 * c.f + 1 ≤ #G ∧ #J ≤ #G + c.f ∧ (∃ P, c.Through v G P) ∧
    x = fun k => epsilon (c.Through v G) k 0 := by
  rw [pick_eq, Option.map_eq_some_iff] at h
  obtain ⟨G, e, rfl⟩ := h
  obtain ⟨a, b, d, f⟩ := chosen_some e
  exact ⟨G, a, b, d, f, rfl⟩
theorem pick_eq_none : pick c J v = none ↔ ∀ G ⊆ J, 2 * c.f + 1 ≤ #G → #J ≤ #G + c.f → ¬ ∃ P, c.Through v G P := by
  rw [pick_eq, Option.map_eq_none_iff, chosen_eq_none]
theorem pick_self (hc : #J = 2 * c.f + 1) (h : ∃ P, c.Through v J P) :
    pick c J v = some fun k => epsilon (c.Through v J) k 0 := by
  rw [pick_eq, chosen_self hc h]; rfl
/-- Polynomials of the committee's degree that agree at `f + 1` members are equal. -/
theorem Committee.Ok.poly_unique (ok : c.Ok) {K : Finset (Party p)} (hK : K ⊆ c.members) (hc : c.f + 1 ≤ #K) {P Q : Poly p}
    (hP : c.cut P = P) (hQ : c.cut Q = Q) (h : ∀ i ∈ K, c.at P i = c.at Q i) : P = Q := by
  have deg {R : Poly p} (hR : c.cut R = R) : R.poly.natDegree ≤ c.f := by
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    by_cases hk : k.val ≤ c.f
    · exact (natDegree_monomial_le _).trans hk
    · have : R k = 0 := by rw [← hR]; exact if_neg hk
      simp [this]
  have ev (R : Poly p) (i : Party p) : R.poly.eval (c.point i) = c.at R i := by
    simp [Engine.Poly.poly, Committee.at, eval_finsetSum, eval_monomial]
  have co (R : Poly p) (k : Fin (p.f + 1)) : R.poly.coeff k.val = R k := by
    simp [Engine.Poly.poly, finsetSum_coeff, coeff_monomial, Fin.val_inj]
  have e : P.poly = Q.poly := by
    refine sub_eq_zero.1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (K.image c.point) (fun y hy => ?_) ?_)
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      rw [eval_sub, ev, ev, h i hi, sub_self]
    · rw [card_image_of_injOn (ok.2.2.2.2.1.mono hK)]
      have := (natDegree_sub_le P.poly Q.poly).trans (max_le (deg hP) (deg hQ))
      omega
  funext k
  rw [← co P, ← co Q, e]
/-- Two sets of givers that are large enough to share `f + 1` givers fit the same polynomials. -/
theorem Committee.Through.unique (ok : c.Ok) (hJ : J ⊆ c.members) {G' P P'} (hG : G ⊆ J) (hG' : G' ⊆ J)
    (hc : #J + c.f + 1 ≤ #G + #G') (h : c.Through v G P) (h' : c.Through v G' P') : P = P' := by
  have a := card_union_add_card_inter G G'
  have b := card_le_card (union_subset hG hG')
  refine funext fun k => ok.poly_unique (K := G ∩ G') ((inter_subset_left.trans hG).trans hJ) (by omega) (h k).1 (h' k).1 fun i hi => ?_
  rw [(h k).2 i (mem_inter.1 hi).1, (h' k).2 i (mem_inter.1 hi).2]
/-- The share is unique. If polynomials pass through the vectors of any `2 f + 1` or more givers that leave out at most `f`, then the newcomer
takes their values at 0. So each decoder that finds such polynomials computes `pick`. -/
theorem pick_unique (ok : c.Ok) (hJ : J ⊆ c.members) (hG : G ⊆ J) (many : 2 * c.f + 1 ≤ #G) (most : #J ≤ #G + c.f) {P}
    (h : c.Through v G P) : pick c J v = some fun k => P k 0 := by
  rcases e : pick c J v with _ | x
  · exact absurd ⟨P, h⟩ (pick_eq_none.1 e G hG many most)
  · obtain ⟨G', a, b, d, f, rfl⟩ := pick_some e
    rw [(epsilon_spec f).unique ok hJ a hG (by omega) h]
/-- The share reads only the vectors of the givers in `J`. -/
theorem pick_congr (h : ∀ i ∈ J, ∀ k : Fin (5 * 256), (v i).getD k 0 = (v' i).getD k 0) : pick c J v = pick c J v' := by
  have e : ∀ G ⊆ J, c.Through v G = c.Through v' G := fun G hG => funext fun P => propext <|
    forall_congr' fun k => and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [h i (hG hi)]
  rw [pick_eq, pick_eq, ← chosen_congr (v := v) (v' := v') fun G hG _ => by rw [e G hG]]
  rcases hc : chosen c J v with _ | G
  · rfl
  · rw [Option.map_some, Option.map_some, e G (chosen_some hc).1]
end Gyre.Reshare
