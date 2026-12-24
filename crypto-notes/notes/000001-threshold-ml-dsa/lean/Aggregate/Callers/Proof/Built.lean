import Aggregate.Callers.Proof
import Aggregate.Callers.Statement.Built
import Aggregate.Flat.Main
import Aggregate.Built.Main
/-! The joins. -/
namespace Aggregate.Callers.Proof
open Common Finset
variable (X : Texts Bytes)
theorem onFlat : OnFlat X := fun hX b U kept => ⟨fun A n hn =>
  have h := unforgeable (F := Flat.form b) (U := U) (X := X) hX kept A
  h.1.trans (add_le_add (Flat.bound b U _ n (h.2.1 n hn)) le_rfl), fun r small i hi pk ⟨w, h⟩ =>
  List.mem_map.2 ⟨i, (Finset.mem_sort _).2 hi, Prod.ext (by simp [Flat.Claim.key, List.getD_eq_getElem?_getD, h]; rfl) rfl⟩⟩
theorem onDigest : OnDigest X := fun hX b => ⟨fun r small ct i hi pk ⟨w, h⟩ =>
  List.mem_map.2 ⟨i, (Finset.mem_sort _).2 hi, Prod.ext (by simp [Flat.Claim.key, List.getD_eq_getElem?_getD, h]) rfl⟩,
  fun U kept A n hn =>
  have h := unforgeable (F := Flat.byDigest b Flat.digestSystem) (U := U) (X := X) hX kept A
  h.1.trans (add_le_add (((Flat.digestBound b).1 U n).1 _ (h.2.1 n hn)).1 le_rfl)⟩
open Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Reader Built
theorem binds (F b S) : (reading F b S).Binds := fun T s l o w ⟨_, ht, _⟩ hr => by
  change Sub at o
  have hfit : S.fits s (keys o.list) o.salt := by_contra fun a =>
    empty_fails _ _ w (by have := hr; simp only [form, if_neg a] at this; exact this)
  have hr : Outer.Relation F (o.claim F T) w := by have := hr; simp only [form, if_pos hfit] at this; exact this
  refine ⟨(congrArg KeyLists.listSize hr.1).trans (indices_claim F T o ht), fun ⟨j, m⟩ hp => ?_, ?_⟩
  · have lt := pair_lt F T o ht hr hp
    exact ⟨o.list[j], List.getElem?_eq_getElem lt, List.mem_map.2 ⟨(j, m), hp, Prod.ext ((key_eq lt).trans (List.getElem_map ..)) rfl⟩⟩
  · show ∑ j ∈ (o.pairs.map Prod.fst).toFinset, _ ≤ ∑ j ∈ (o.pairs.map (·.1)).toFinset, (o.list[j]?).elim 0 (·.2)
    refine sum_le_sum fun j hj => ?_
    obtain ⟨⟨j, m⟩, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    have lt := pair_lt F T o ht hr hp
    refine (((congrArg (weightOf · j) hr.1).trans (weight_build F ht _ _ lt)).trans ?_).le
    show _ = (o.list[j]?).elim 0 (·.2)
    rw [List.getD_eq_getElem _ _ lt, List.getElem?_eq_getElem lt]
    rfl
theorem onLayers : OnLayers X := fun hX F₀ sol hs b S U kept A n hn => by
  have h := unforgeable (F := Built.form _ b S) (U := U) (X := X) hX kept A
  have a := Built.headline F₀ sol hs b S U n _ (h.2.1 n hn)
  have e := Aggregate.extraction _ _ _ (Built.form (closedForm F₀ sol) b S) U _ n _ (Outer.Proof.extracts_closed.2 F₀ sol hs) (h.2.1 n hn)
  have r := recorded (reading _ b S) hX (binds _ b S) kept A
  have := h.1
  simp only [Outer.error] at e
  intro M aim ε rest
  constructor <;> simp only [M, aim, ε, rest] <;> dsimp only at a <;> linarith
end Aggregate.Callers.Proof
