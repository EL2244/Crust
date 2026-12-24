-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.CheckRoots`.
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckGap
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckPlan
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckSumReads
open Moulin MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Check
open MoulinHelped.Packed MoulinHelped.Packed.Check
open Classical Finset Shared.Games Moulin.Proof Polynomial
open MoulinMajority.Check.Chk (card_roots_le)
attribute [local irreducible] instFintypeF4
variable {G : Setup} (t : Task G) (y : Course) (V : Dealt)

def gapPoly (σ : Kp) : Kp[X] := ∑ e ∈ range (y.l.length + y.l'.length), monomial (e + 1) (coef t y V σ e)
theorem gapPoly_eval (σ r : Kp) :
    (gapPoly t y V σ).eval r = ∑ e ∈ range (y.l.length + y.l'.length), coef t y V σ e * r ^ (e + 1) := by
  simp only [gapPoly, eval_finsetSum, eval_monomial]
theorem gapPoly_coeff (σ : Kp) {e : ℕ} (he : e < y.l.length + y.l'.length) :
    (gapPoly t y V σ).coeff (e + 1) = coef t y V σ e := by
  simp only [gapPoly, finsetSum_coeff, coeff_monomial]
  rw [sum_eq_single e (fun b _ hb => if_neg fun h => hb (by omega)) (fun h => absurd (mem_range.2 he) h), if_pos rfl]
theorem gapPoly_degree (σ : Kp) : (gapPoly t y V σ).natDegree ≤ y.l.length + y.l'.length :=
  natDegree_sum_le_of_forall_le _ _ fun _ he => (natDegree_monomial_le _).trans (mem_range.1 he)

variable {t y V}
theorem z_slot (hy : Lists t y) {x : SlotRelation} (hx : x ∈ y.l) {s : ℕ} (hs : s < t.slots) : x.z s (atSlot t V s) = x.z s V :=
  kept_read ((hy.reads.1 x hx).2.1 s hs) (v := V) (v' := atSlot t V s) rfl
theorem errAt_eq (hy : Lists t y) {x : SlotRelation} (hx : x ∈ y.l) (e : ℕ) {s : ℕ} (hs : s < t.slots) :
    errAt t V x e s = x.z s (atSlot t V s) + rightOf t V e s - onPoints (read (atSlot t V s)) (x.pairs, x.l) := by
  rw [errAt, z_slot hy hx hs]
theorem coef_met (hy : Lists t y) (hm : Met t V y.l y.l') (σ : Kp) (e : ℕ) : coef t y V σ e = 0 := by
  unfold coef
  split_ifs with h
  · cases hx : y.l[e]? with
    | none => rfl
    | some x =>
      simp only [Option.elim_some]
      refine sum_eq_zero fun s hs => ?_
      have hs := mem_range.1 hs
      rw [errAt_eq hy (List.mem_of_getElem? hx) e hs, hm.1 (x, e) (List.mem_zipIdx_iff_getElem?.2 hx) s hs, sub_self,
        zero_smul]
  · cases hx : y.l'[e - y.l.length]? with
    | none => rfl
    | some x =>
      simp only [Option.elim_some]
      rw [errU, hm.2 x (List.mem_of_getElem? hx), sub_self, map_zero]
theorem metGap : MetGap := by
  intro G t _ hs y V hy hm hσ
  rw [gap1_eq t y V hs hy hσ]
  exact sum_eq_zero fun e _ => by rw [coef_met hy hm, zero_mul]

theorem card_zero_sigma (hy : Lists t y) (hm : ¬ Met t V y.l y.l') :
    #(univ.filter fun σ : Kp => gapPoly t y V σ = 0) ≤ t.slots := by
  by_cases h1 : ∀ x ∈ y.l.zipIdx, ∀ s < t.slots,
      onPoints (read (atSlot t V s)) (x.1.pairs, x.1.l) = x.1.z s (atSlot t V s) + rightOf t V x.2 s
  · have h2 : ¬ MoulinHelped.Adaptive.Met V y.l' := fun h => hm ⟨h1, h⟩
    simp only [MoulinHelped.Adaptive.Met, not_forall] at h2
    obtain ⟨x, hx, hne⟩ := h2
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have e : (univ.filter fun σ : Kp => gapPoly t y V σ = 0) = ∅ := eq_empty_of_forall_notMem fun σ hσ => by
      have c := gapPoly_coeff t y V σ (e := y.l.length + j) (by omega)
      rw [(mem_all.1 hσ), coeff_zero, coef, if_neg (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj,
        Option.elim_some, errU] at c
      exact hne (sub_eq_zero.1 ((algebraMap Fp Kp).injective (c.symm.trans (map_zero _).symm))).symm
    rw [e]; exact Nat.zero_le _
  push Not at h1
  obtain ⟨⟨x, e⟩, hx, s, hs, hne⟩ := h1
  have hxe := List.mem_zipIdx_iff_getElem?.1 hx
  have he : e < y.l.length := (List.getElem?_eq_some_iff.1 hxe).1
  have herr : errAt t V x e s ≠ 0 := fun h0 => hne (by
    rw [errAt_eq hy (List.mem_of_getElem? hxe) e hs] at h0
    exact (sub_eq_zero.1 h0).symm)
  let Q : Kp[X] := ∑ s ∈ range t.slots, monomial (s + 1) (algebraMap Fp Kp (errAt t V x e s))
  have hQ : Q ≠ 0 := fun h0 => by
    have := congrArg (coeff · (s + 1)) h0
    simp only [Q, finsetSum_coeff, coeff_monomial, coeff_zero] at this
    rw [sum_eq_single s (fun b _ hb => if_neg fun h => hb (by omega)) (fun h => absurd (mem_range.2 hs) h), if_pos rfl] at this
    exact herr ((algebraMap Fp Kp).injective (this.trans (map_zero _).symm))
  refine (card_roots_le hQ fun σ hσ => ?_).trans (natDegree_sum_le_of_forall_le _ _ fun b hb =>
    (natDegree_monomial_le _).trans (mem_range.1 hb))
  have c := gapPoly_coeff t y V σ (e := e) (by omega)
  rw [(mem_all.1 hσ), coeff_zero, coef, if_pos he, hxe, Option.elim_some] at c
  rw [c]
  simp only [Q, eval_finsetSum, eval_monomial, Algebra.smul_def]
theorem roots0 : Roots0 := by
  intro G t _ hs y V hy
  by_cases hm : Met t V y.l y.l'
  · have e : Bad0 t y V = ∅ := eq_empty_of_forall_notMem fun r hr => (mem_all.1 hr).1 hm
    rw [e]; exact Nat.zero_le _
  let S1 : Finset (Kp × Kp) := univ ×ˢ univ.filter fun σ : Kp => gapPoly t y V σ = 0
  let S2 : Finset (Kp × Kp) := univ.filter fun p : Kp × Kp => gapPoly t y V p.2 ≠ 0 ∧ (gapPoly t y V p.2).eval p.1 = 0
  have hsub : Bad0 t y V ⊆ S1 ∪ S2 := by
    intro p hp
    obtain ⟨-, hσ, hg⟩ := mem_all.1 hp
    have e := gap1_eq t { y with r₀ := (p.1, y.r₀.2), σ := p.2 } V hs ⟨hy.1, hy.2⟩ hσ
    rw [hg] at e
    by_cases h0 : gapPoly t y V p.2 = 0
    · exact mem_union_left _ (mem_product.2 ⟨mem_univ _, mem_all.2 h0⟩)
    · exact mem_union_right _ (mem_all.2 ⟨h0, by rw [gapPoly_eval]; exact e.symm⟩)
  have h1 : #S1 ≤ Fintype.card Kp * t.slots := by
    rw [card_product, card_univ]; exact Nat.mul_le_mul_left _ (card_zero_sigma hy hm)
  have h2 : #S2 ≤ (y.l.length + y.l'.length) * Fintype.card Kp := by
    rw [← card_univ]
    refine card_le_mul_card_image_of_maps_to (f := Prod.snd) (fun _ _ => mem_univ _) _ fun σ _ => ?_
    by_cases h0 : gapPoly t y V σ = 0
    · have e0 : (S2.filter fun p => p.2 = σ) = ∅ := eq_empty_of_forall_notMem fun p hp => by
        obtain ⟨hp, e⟩ := mem_filter.1 hp
        exact (mem_filter.1 hp).2.1 (e ▸ h0)
      rw [e0]; exact Nat.zero_le _
    rw [← card_image_of_injOn (f := Prod.fst) fun a ha b hb e =>
      Prod.ext e (by rw [(mem_filter.1 (mem_coe.1 ha)).2, (mem_filter.1 (mem_coe.1 hb)).2])]
    refine (card_roots_le h0 fun r hr => ?_).trans (gapPoly_degree t y V σ)
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hr
    obtain ⟨hp, e⟩ := mem_filter.1 hp
    exact e ▸ (mem_filter.1 hp).2.2
  calc #(Bad0 t y V) ≤ #(S1 ∪ S2) := card_le_card hsub
    _ ≤ #S1 + #S2 := card_union_le _ _
    _ ≤ Fintype.card Kp * t.slots + (y.l.length + y.l'.length) * Fintype.card Kp := add_le_add h1 h2
    _ = (y.l.length + y.l'.length + t.slots) * Fintype.card Kp := by ring
end MoulinHelped.Adaptive.Packed.Check
