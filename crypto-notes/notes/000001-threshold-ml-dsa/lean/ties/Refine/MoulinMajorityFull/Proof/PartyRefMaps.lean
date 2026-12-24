import Refine.MoulinMajorityFull.Proof.PartyRel
import Rust.MoulinMajorityFull.Funs.Participant
open moulin_majority_full.participant
noncomputable section
namespace Refine.MoulinMajorityFull.Rel
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full alloc.collections.btree.map

theorem run_cmp : @Map.Cmp participant.Run runOrder Run.Insts.CoreCmpOrd := by
  intro a b
  have e : @compare _ runOrder.toOrd a b = compare (UScalar.val (a : U64)) (UScalar.val (b : U64)) := by
    rw [@LinearOrder.compare_eq_compareOfLessAndEq _ runOrder, LinearOrder.compare_eq_compareOfLessAndEq]
    unfold compareOfLessAndEq
    have l : @LT.lt _ runOrder.toLT a b ↔ UScalar.val (a : U64) < UScalar.val (b : U64) := Iff.rfl
    have q : a = b ↔ UScalar.val (a : U64) = UScalar.val (b : U64) := ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
    split_ifs <;> simp_all
  show Run.Insts.CoreCmpOrd.cmp a b = ok (@compare _ runOrder.toOrd a b)
  rw [e]; rfl
theorem dig_cmp : @Map.Cmp (Array U8 64#usize) digOrder (Array.Insts.CoreCmpOrd 64#usize core.cmp.OrdU8) :=
  fun a b => Order.bytes_cmp a b
theorem num_inj : Function.Injective num := fun _ _ h => UScalar.eq_of_val_eq h
theorem dig_inj : Function.Injective dig := by
  intro a b h
  exact Aeneas.Std.Array.ext _ _ ((_root_.Rust.fixed_inj a.property b.property).1 h)

section
variable {K V K' V' : Type} [DecidableEq K'] {o : LinearOrder K} {key : K → K'} {R : V → V' → Prop}
  {m : BTreeMap K V Global} {f : K' → Option V'} {oK : core.cmp.Ord K}

omit [DecidableEq K'] in
theorem MapIs.get (ho : @Map.Cmp K o oK) (h : MapIs o key R m f) (k : K) :
    BTreeMap.get core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket K) oK oK m k ⦃ r => Option.Rel R r (f (key k)) ⦄ := by
  rw [@Map.get_eq K V Global o _ _ (fun _ => rfl) _ _ ho _ h.rises]
  exact (spec_ok _).2 (h.holds k)

omit [DecidableEq K'] in
theorem MapIs.contains_key (ho : @Map.Cmp K o oK) (h : MapIs o key R m f) (k : K) :
    BTreeMap.contains_key core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket K) oK oK m k
      ⦃ b => b = (f (key k)).isSome ⦄ := by
  rw [@Map.contains_key_eq K V Global o _ _ (fun _ => rfl) _ _ ho _ h.rises]
  refine (spec_ok _).2 ?_
  have hh := h.holds k
  revert hh
  generalize @Map.look _ _ o m.items k = a
  generalize f (key k) = b
  intro hh
  cases hh <;> rfl

theorem MapIs.update (hk : Function.Injective key) (h : MapIs o key R m f) {m' : BTreeMap K V Global}
    (r : @Map.Rises _ _ o m'.items) (k : K) {y : Option V'} (here : Option.Rel R (@Map.look _ _ o m'.items k) y)
    (other : ∀ j, j ≠ k → @Map.look _ _ o m'.items j = @Map.look _ _ o m.items j) :
    MapIs o key R m' (Function.update f (key k) y) := by
  refine ⟨r, fun j => ?_, fun k' hk' => ?_⟩
  · by_cases c : j = k
    · rw [c, Function.update_self]; exact here
    · rw [Function.update_of_ne (fun e => c (hk e)), other j c]; exact h.holds j
  · rw [Function.update_of_ne (fun e => hk' k e.symm)]; exact h.onto k' hk'

theorem MapIs.insert (hk : Function.Injective key) (ho : @Map.Cmp K o oK) (h : MapIs o key R m f) (k : K) {v : V}
    {v' : V'} (hv : R v v') :
    BTreeMap.insert core.core.clone.CloneGlobal oK m k v
      ⦃ r => Option.Rel R r.1 (f (key k)) ∧ MapIs o key R r.2 (Function.update f (key k) (some v')) ⦄ := by
  obtain ⟨m', e, hr, hl⟩ := @Map.insert_eq K V Global o core.core.clone.CloneGlobal oK ho m h.rises k v
  rw [e]
  refine (spec_ok _).2 ⟨h.holds k, h.update hk hr k ?_ fun j hj => by rw [hl j, if_neg hj]⟩
  rw [hl k, if_pos rfl]; exact .some hv

theorem MapIs.remove (hk : Function.Injective key) (ho : @Map.Cmp K o oK) (h : MapIs o key R m f) (k : K) :
    BTreeMap.remove core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket K) oK oK m k
      ⦃ r => Option.Rel R r.1 (f (key k)) ∧ MapIs o key R r.2 (Function.update f (key k) none) ⦄ := by
  obtain ⟨m', e, hr, hl⟩ := @Map.remove_eq K V Global o core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket K) (fun _ => rfl) oK oK ho m h.rises k
  rw [e]
  refine (spec_ok _).2 ⟨h.holds k, h.update hk hr k ?_ fun j hj => by rw [hl j, if_neg hj]⟩
  rw [hl k, if_pos rfl]; exact .none

theorem MapIs.get_mut (hk : Function.Injective key) (ho : @Map.Cmp K o oK) (h : MapIs o key R m f) (k : K) :
    BTreeMap.get_mut core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket K) oK oK m k
      ⦃ r => Option.Rel R r.1 (f (key k)) ∧
        (∀ w w', R w w' → r.1.isSome → MapIs o key R (r.2 (some w)) (Function.update f (key k) (some w'))) ∧
        MapIs o key R (r.2 none) f ⦄ := by
  obtain ⟨back, e, hb⟩ := @Map.get_mut_eq K V Global o core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket K)
    (fun _ => rfl) oK oK ho m h.rises k
  rw [e]
  refine (spec_ok _).2 ⟨h.holds k, fun w w' hw hs => ?_, ?_⟩
  · refine h.update hk (hb (some w)).1 k ?_ fun j hj => ?_
    · rw [(hb _).2 k]; simp only [true_and, Option.isSome_some, and_true]; rw [if_pos hs]; exact .some hw
    · rw [(hb _).2 j, if_neg (fun c => hj c.1)]
  · refine ⟨(hb none).1, fun j => ?_, h.onto⟩
    rw [(hb none).2 j, if_neg (by simp)]; exact h.holds j
end
end Refine.MoulinMajorityFull.Rel
