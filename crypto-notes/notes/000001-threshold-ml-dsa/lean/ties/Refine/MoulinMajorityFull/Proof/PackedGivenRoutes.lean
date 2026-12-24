import Refine.MoulinMajorityFull.Proof.PackedDealCoordinator
import Refine.MoulinMajorityFull.Proof.PackedGivenCoordinator
import Rust.MoulinMajorityFull.Funs.PackedRoutes
open Common Rust MoulinMajority.Packed
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority Refine.MoulinMajorityFull

def appendL (old new : List (List U8)) (p : ℕ) : List (List U8) :=
  (List.range old.length).map fun q => old.getD q [] ++ if q < p ∧ q < new.length then new.getD q [] else []

variable [X : Rust.Ext] {G : Setup} {t : _root_.MoulinMajority.Task G}

omit [X : Rust.Ext] in
theorem reply_decoded_loop_spec (sums : alloc.vec.Vec (alloc.vec.Vec U8)) (priv : Slice (alloc.vec.Vec U8))
    (hl : sums.val.length ≤ priv.val.length)
    (hb : ∀ q (h1 : q < sums.val.length) (h2 : q < priv.val.length), (priv.val[q]).val.length + (sums.val[q]).val.length ≤ Usize.max) :
    packed.routes.reply_decoded_loop ⟨0#usize, alloc.vec.Vec.len sums⟩ priv sums ⦃ r =>
      r.val.map (·.val) = appendL (priv.val.map (·.val)) (sums.val.map (·.val)) sums.val.length ⦄ := by
  unfold packed.routes.reply_decoded_loop
  refine Turns.span_loop _ (fun p (r : Slice (alloc.vec.Vec U8)) =>
    r.val.map (·.val) = appendL (priv.val.map (·.val)) (sums.val.map (·.val)) p) _ _ _ _ (by simp)
    (by apply List.ext_getElem (by simp [appendL]); intro q h1 h2; simp [appendL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show q < priv.val.length by simpa using h1)]) ?_ ?_
  · intro q it it' r hq en I
    have hqs : q.val < sums.val.length := by simpa using hq
    have hrl : r.val.length = priv.val.length := by have := congrArg List.length I; simpa [appendL] using this
    simp only [packed.routes.reply_decoded_loop.body, en, bind_tc_ok]
    step as ⟨v, back, hv, hback⟩
    step as ⟨v1, hv1⟩
    have hvv : v.val = (priv.val.map (·.val)).getD q.val [] := by
      have := congrArg (fun l => l.getD q.val []) I
      simp only [appendL, List.getD_eq_getElem?_getD, List.getElem?_map] at this
      rw [hv]; simpa [List.getElem?_eq_getElem (show q.val < r.val.length by omega), List.getElem?_range (show q.val < priv.val.length by omega)] using this
    step with Code.extend_spec v (alloc.vec.Vec.deref v1) (by
      simp only [Code.deref_val, hvv, hv1]
      have := hb q.val hqs (by omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show q.val < priv.val.length by omega)] using this) as ⟨v2, hv2⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, Slice.set_val_eq, List.map_set, I]
    apply List.ext_getElem (by simp [appendL])
    intro p h1 h2
    simp only [appendL, List.getElem_set, List.getElem_map, List.getElem_range]
    split
    · rename_i e; subst e
      rw [hv2, Code.deref_val, hvv, hv1]
      simp [List.getD_eq_getElem?_getD, hqs, show q.val < priv.val.length by omega]
    · rename_i e
      by_cases h3 : p < q.val
      · simp [h3, show p < q.val + 1 by omega]
      · simp [h3, show ¬ p < q.val + 1 by omega]
  · intro it it' r en I
    simp only [packed.routes.reply_decoded_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
omit [X : Rust.Ext] in
theorem sums_again_decoded_loop_spec (sums : alloc.vec.Vec (alloc.vec.Vec U8)) (priv : Slice (alloc.vec.Vec U8))
    (hl : sums.val.length ≤ priv.val.length)
    (hb : ∀ q (h1 : q < sums.val.length) (h2 : q < priv.val.length), (priv.val[q]).val.length + (sums.val[q]).val.length ≤ Usize.max) :
    packed.routes.sums_again_decoded_loop ⟨0#usize, alloc.vec.Vec.len sums⟩ priv sums ⦃ r =>
      r.val.map (·.val) = appendL (priv.val.map (·.val)) (sums.val.map (·.val)) sums.val.length ⦄ := by
  unfold packed.routes.sums_again_decoded_loop
  refine Turns.span_loop _ (fun p (r : Slice (alloc.vec.Vec U8)) =>
    r.val.map (·.val) = appendL (priv.val.map (·.val)) (sums.val.map (·.val)) p) _ _ _ _ (by simp)
    (by apply List.ext_getElem (by simp [appendL]); intro q h1 h2; simp [appendL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show q < priv.val.length by simpa using h1)]) ?_ ?_
  · intro q it it' r hq en I
    have hqs : q.val < sums.val.length := by simpa using hq
    have hrl : r.val.length = priv.val.length := by have := congrArg List.length I; simpa [appendL] using this
    simp only [packed.routes.sums_again_decoded_loop.body, en, bind_tc_ok]
    step as ⟨v, back, hv, hback⟩
    step as ⟨v1, hv1⟩
    have hvv : v.val = (priv.val.map (·.val)).getD q.val [] := by
      have := congrArg (fun l => l.getD q.val []) I
      simp only [appendL, List.getD_eq_getElem?_getD, List.getElem?_map] at this
      rw [hv]; simpa [List.getElem?_eq_getElem (show q.val < r.val.length by omega), List.getElem?_range (show q.val < priv.val.length by omega)] using this
    step with Code.extend_spec v (alloc.vec.Vec.deref v1) (by
      simp only [Code.deref_val, hvv, hv1]
      have := hb q.val hqs (by omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show q.val < priv.val.length by omega)] using this) as ⟨v2, hv2⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, Slice.set_val_eq, List.map_set, I]
    apply List.ext_getElem (by simp [appendL])
    intro p h1 h2
    simp only [appendL, List.getElem_set, List.getElem_map, List.getElem_range]
    split
    · rename_i e; subst e
      rw [hv2, Code.deref_val, hvv, hv1]
      simp [List.getD_eq_getElem?_getD, hqs, show q.val < priv.val.length by omega]
    · rename_i e
      by_cases h3 : p < q.val
      · simp [h3, show p < q.val + 1 by omega]
      · simp [h3, show ¬ p < q.val + 1 by omega]
  · intro it it' r en I
    simp only [packed.routes.sums_again_decoded_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
omit [X : Rust.Ext] in
theorem reply_read_loop_spec (sums : alloc.vec.Vec (alloc.vec.Vec U8)) (priv : Slice (alloc.vec.Vec U8))
    (hl : sums.val.length ≤ priv.val.length)
    (hb : ∀ q (h1 : q < sums.val.length) (h2 : q < priv.val.length), (priv.val[q]).val.length + (sums.val[q]).val.length ≤ Usize.max) :
    packed.routes.reply_read_loop ⟨0#usize, alloc.vec.Vec.len sums⟩ priv sums ⦃ r =>
      r.val.map (·.val) = appendL (priv.val.map (·.val)) (sums.val.map (·.val)) sums.val.length ⦄ := by
  unfold packed.routes.reply_read_loop
  refine Turns.span_loop _ (fun p (r : Slice (alloc.vec.Vec U8)) =>
    r.val.map (·.val) = appendL (priv.val.map (·.val)) (sums.val.map (·.val)) p) _ _ _ _ (by simp)
    (by apply List.ext_getElem (by simp [appendL]); intro q h1 h2; simp [appendL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show q < priv.val.length by simpa using h1)]) ?_ ?_
  · intro q it it' r hq en I
    have hqs : q.val < sums.val.length := by simpa using hq
    have hrl : r.val.length = priv.val.length := by have := congrArg List.length I; simpa [appendL] using this
    simp only [packed.routes.reply_read_loop.body, en, bind_tc_ok]
    step as ⟨v, back, hv, hback⟩
    step as ⟨v1, hv1⟩
    have hvv : v.val = (priv.val.map (·.val)).getD q.val [] := by
      have := congrArg (fun l => l.getD q.val []) I
      simp only [appendL, List.getD_eq_getElem?_getD, List.getElem?_map] at this
      rw [hv]; simpa [List.getElem?_eq_getElem (show q.val < r.val.length by omega), List.getElem?_range (show q.val < priv.val.length by omega)] using this
    step with Code.extend_spec v (alloc.vec.Vec.deref v1) (by
      simp only [Code.deref_val, hvv, hv1]
      have := hb q.val hqs (by omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show q.val < priv.val.length by omega)] using this) as ⟨v2, hv2⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, Slice.set_val_eq, List.map_set, I]
    apply List.ext_getElem (by simp [appendL])
    intro p h1 h2
    simp only [appendL, List.getElem_set, List.getElem_map, List.getElem_range]
    split
    · rename_i e; subst e
      rw [hv2, Code.deref_val, hvv, hv1]
      simp [List.getD_eq_getElem?_getD, hqs, show q.val < priv.val.length by omega]
    · rename_i e
      by_cases h3 : p < q.val
      · simp [h3, show p < q.val + 1 by omega]
      · simp [h3, show ¬ p < q.val + 1 by omega]
  · intro it it' r en I
    simp only [packed.routes.reply_read_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩

def sumsFor (t : _root_.MoulinMajority.Task G) (B : Party G → Message G) (j : Party G) : Bytes :=
  (Byte.givenParts t j 2 fun e => outputs t fun i => heard t B i e j).flatten

@[step] theorem reply_decoded_spec (hw64 : System.Platform.numBits = 64) (ht : Ok t) {x : packed.deal.PackedDeals} (hx : DealsIs x t) {B : Party G → Message G}
    {d : packed.deal.Decoded} (hd : DecodedIs d t (fun i => some (B i))) (priv : Slice (alloc.vec.Vec U8))
    (hpl : priv.val.length = t.partyList.length)
    (hb : ∀ p (h1 : p < t.partyList.length) (h2 : p < priv.val.length),
      (priv.val[p]).val.length + (sumsFor t B (t.partyList[p])).length ≤ Usize.max)
    (hc : 44 * (coverSums t B 0 1).length ≤ Usize.max) :
    packed.routes.reply_decoded x d priv ⦃ r => r.2.val.length = t.partyList.length ∧
      (∀ p (h1 : p < t.partyList.length) (h2 : p < r.2.val.length) (h3 : p < priv.val.length),
        bytes (r.2.val[p]).val = bytes (priv.val[p]).val ++ sumsFor t B (t.partyList[p])) ∧
      r.1.val.length = 1 ∧ ∀ (h : 0 < r.1.val.length), bytes (r.1.val[0]).val =
        pack [(false, (coverSums t B 0 1).length)] (ofP fun i => (coverSums t B 0 1).getD i 0) ⦄ := by
  unfold packed.routes.reply_decoded
  step with sums_part_spec hw64 ht hx hd 0#usize 1#usize (by simp) as ⟨sums, told, h1, h2, h3, h4⟩
  have hsl : sums.val.length = priv.val.length := by rw [h1, hpl]
  have hsv : ∀ p (hp : p < sums.val.length), bytes (sums.val[p]).val = sumsFor t B (t.partyList[p]'(by omega)) := by
    intro p hp
    have := h2 p (by omega)
    rw [List.getElem?_eq_getElem hp, Option.map_some, if_pos (Nat.mod_one p)] at this
    exact Option.some.inj this
  step with reply_decoded_loop_spec sums priv (by omega) (by
      intro q hq1 hq2
      have := hb q (by omega) hq2
      have e := congrArg List.length (hsv q hq1); rw [bytes_length] at e
      omega) as ⟨r2, er2⟩
  have htl : told.val.length = (coverSums t B 0 1).length := by
    have := congrArg List.length h3; simpa [wordsP] using this
  step with Bits.write_p (s := alloc.vec.Vec.deref told) (n := told.val.length)
    (by simpa [Code.deref_val] using holdsP_goods told.val h4) (by omega) as ⟨v, hv⟩
  simp only [Std.lift, bind_tc_ok, spec_ok]
  have hr2l : r2.val.length = priv.val.length := by have := congrArg List.length er2; simpa [appendL] using this
  have key : ∀ h, (alloc.slice.Slice.into_vec (Array.make 1#usize [v] h).to_slice).val = [v] := fun h => by
    simp [alloc.slice.Slice.into_vec, Std.Array.to_slice, Array.make]
  refine ⟨by rw [hr2l, hpl], ?_, by rw [key]; rfl, ?_⟩
  · intro p hp1 hp2 hp3
    have := congrArg (fun l => l.getD p []) er2
    simp only [appendL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp2,
      List.getElem?_range (show p < (priv.val.map (·.val)).length by simpa using hp3), Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem hp3] at this
    rw [this, bytes_append, if_pos ⟨by omega, by simpa using (show p < sums.val.length by omega)⟩]
    congr 1
    simp only [List.getElem?_eq_getElem (show p < sums.val.length by omega), Option.map_some, Option.getD_some]
    exact hsv p (by omega)
  · intro h
    simp only [key, List.getElem_cons_zero]
    rw [hv, htl, ← h3]
    simp [wordsP, List.getD_eq_getElem?_getD]

@[step] theorem sums_again_decoded_spec (hw64 : System.Platform.numBits = 64) (ht : Ok t) {x : packed.deal.PackedDeals} (hx : DealsIs x t)
    {B : Party G → Message G} {d : packed.deal.Decoded} (hd : DecodedIs d t (fun i => some (B i)))
    (priv : Slice (alloc.vec.Vec U8)) (hpl : priv.val.length = t.partyList.length)
    (hb : ∀ p (h1 : p < t.partyList.length) (h2 : p < priv.val.length),
      (priv.val[p]).val.length + (sumsFor t B (t.partyList[p])).length ≤ Usize.max) :
    packed.routes.sums_again_decoded x d priv ⦃ r => r.val.length = t.partyList.length ∧
      ∀ p (h1 : p < t.partyList.length) (h2 : p < r.val.length) (h3 : p < priv.val.length),
        bytes (r.val[p]).val = bytes (priv.val[p]).val ++ sumsFor t B (t.partyList[p]) ⦄ := by
  unfold packed.routes.sums_again_decoded
  step with sums_part_spec hw64 ht hx hd 0#usize 1#usize (by simp) as ⟨sums, told, h1, h2, h3, h4⟩
  have hsv : ∀ p (hp : p < sums.val.length), bytes (sums.val[p]).val = sumsFor t B (t.partyList[p]'(by omega)) := by
    intro p hp
    have := h2 p (by omega)
    rw [List.getElem?_eq_getElem hp, Option.map_some, if_pos (Nat.mod_one p)] at this
    exact Option.some.inj this
  step with sums_again_decoded_loop_spec sums priv (by omega) (by
      intro q hq1 hq2
      have := hb q (by omega) hq2
      have e := congrArg List.length (hsv q hq1); rw [bytes_length] at e
      omega) as ⟨r2, er2⟩
  have hr2l : r2.val.length = priv.val.length := by have := congrArg List.length er2; simpa [appendL] using this
  refine ⟨by rw [hr2l, hpl], ?_⟩
  intro p hp1 hp2 hp3
  have := congrArg (fun l => l.getD p []) er2
  simp only [appendL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hp2,
    List.getElem?_range (show p < (priv.val.map (·.val)).length by simpa using hp3), Option.map_some, Option.getD_some,
    List.getElem?_eq_getElem hp3] at this
  rw [this, bytes_append, if_pos ⟨by omega, by simpa using (show p < sums.val.length by omega)⟩]
  congr 1
  simp only [List.getElem?_eq_getElem (show p < sums.val.length by omega), Option.map_some, Option.getD_some]
  exact hsv p (by omega)
end Refine.MoulinMajorityFull.Packed
