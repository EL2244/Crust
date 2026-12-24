import KeyMoves.Witness.FanoFirst

/-! # A control: a first key on an own set-up

* `first_on_own_shows_key`: `Realizes` fails if a place stores a first key without the test of the kind of its set-up.
* `first_on_own_refused`: the step of the model refuses this key.

The committee has seven lines and `f = 2`, lines 6 and 7 are named, and the key is born on the Fano plane, so its points have degree 3.
The model admits the kind *own*, and section 3 of proofs/key-moves-by-rows.md refuses it, so the control shows what the test guards once this kind is let in. -/
namespace KeyMoves.Witness
open Finset Function Common

namespace FirstOnOwn
set_option maxRecDepth 100000 in
theorem ideal_set : ∃ z ∈ quiet (idealIn D (picks D) (firstAny T₀ D (picks D))) acts (({}, {}), 0), Set z.1.1 0 := by decide +kernel
theorem values : keyFrom (third (point (5, 7))) = (5, 7) ∧ keyFrom (third (point 0)) = 0 ∧ ∀ U ∈ members, third (rings.off U) = 0 := by decide +kernel
theorem third_add (y z : ℕ → F × F) : third (fun j => y j + z j) = third y + third z := by simp only [third, smul_add]; abel
theorem third_sub (y z : ℕ → F × F) : third (fun j => y j - z j) = third y - third z := by simp only [third, smul_sub]; abel
/-- The mask of a whole set-up has degree 2. -/
theorem third_mask (ms : List (Finset ℕ)) (h : ∀ U ∈ ms, third (rings.off U) = 0) (r : Finset ℕ → F × F) :
    third (fun j => (ms.map fun U => rings.off U j • r U).sum) = 0 := by
  induction ms with
  | nil => simp only [third, List.map_nil, List.sum_nil, smul_zero, sub_zero, add_zero]
  | cons U ms ih =>
    have a : third (fun j => rings.off U j • r U) = third (rings.off U) • r U := by simp only [third, sub_smul, add_smul, smul_assoc]
    simp only [List.map_cons, List.sum_cons]
    rw [third_add, a, h U List.mem_cons_self, ih fun V hV => h V (List.mem_cons_of_mem _ hV), zero_smul, add_zero]
theorem test_iff (y : ℕ → F × F) : test ([1, 2, 3, 4].map fun j => [ofVec (y j)]) ↔ keyFrom (third y) = (5, 7) := Iff.rfl
theorem shown {st key} (h : Set st key) (t k) : ∃ os, Read (firstAny T₀ D (picks D) k) t st last os ∧ (test os ↔ keyFrom (third (point key)) = (5, 7)) := by
  let m (j : ℕ) := (members.map fun U => rings.off U j • (piece D t names.1 names.2.1 names.2.2 U).1.1).sum
  refine ⟨[1, 2, 3, 4].map fun j => [ofVec (point key j - m j)], ?_, (test_iff _).trans ?_⟩
  · rw [Read, last, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    refine fun j hj => ⟨rfl, ?_⟩
    have := barePointIf_val (ok := (· = .whole)) (t := t) (h j hj) rfl
    rw [sum_filter_off] at this
    exact (val_bind ..).trans (by rw [show val t (st.barePoint D j names.1 names.2.1) = _ from this]; rfl)
  · rw [third_sub, show third m = 0 from third_mask _ values.2.2 _, sub_zero]
end FirstOnOwn

open FirstOnOwn in
/-- **A first key needs a whole set-up.** Without the test of the kind, four bare values on a later whole set-up show the key on each table. The mask has
degree 2 and the points have degree 3, so the top coefficient shows, and the key stands in it. The written simulator runs on zeros and gives another value.
After the birth the environment makes acts of the network and of the named lines only, and it uses the polynomial that it named at the birth. The theorem
speaks of this simulator, one key and the kind *own* on this family. It says nothing of the kind *pairs*, on which no set-up of this profile is admitted. -/
theorem first_on_own_shows_key : ¬ RealizesIn firstAny := by
  obtain ⟨⟨z, e, h⟩, c⟩ := real_set
  obtain ⟨z', e', h'⟩ := ideal_set
  exact not_realizesIn_reads (design_ok [6, 7]) (picks_ok _) test c e e' (fun t => (shown h t z.2).imp fun _ a => ⟨a.1, a.2.2 values.1⟩)
    fun t => (shown h' t 0).imp fun _ a => ⟨a.1, fun x => absurd (values.2.1 ▸ a.2.1 x) (by decide +kernel)⟩

set_option maxRecDepth 100000 in
open FirstOnOwn in
/-- Under the steps of the model the set-up and the birth pass, and line 1 refuses to store the key. -/
theorem first_on_own_refused : ((do let b ← born; let _ ← pass (.bear 1 b (5, 7)); refuse (.keepFirst 1 1) : Script T₀ Unit).ends
    (step D (picks D)) 0).isSome := by decide +kernel

end KeyMoves.Witness
