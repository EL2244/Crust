import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Rust.MoulinMajorityFull.Funs.Plan
/-! # The small functions of plan.rs on sets of parties and lists of pairs

Each function returns on parties from 1 to 128 and computes the set or list that its name says. -/
open moulin_majority_full.plan
namespace Refine.MoulinMajorityFull.Plan
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset moulin_majority_full

/-- The parties of a list, as numbers. -/
abbrev nums (l : List U8) : List ℕ := l.map (·.val)
/-- The pairs of l that meet no party of out, in their order. -/
def amongL (l : List (U8 × U8)) (out : Finset ℕ) : List (U8 × U8) := l.filter fun p => Disjoint (edge p) out
/-- The parties from 1 to 128 that lie in more than two pairs of the list. -/
def busy (l : List (U8 × U8)) : Finset ℕ := (Icc 1 128).filter fun s => 2 < l.countP (s ∈ edge ·)
def nb (a : Std.Array U128 129#usize) (s : ℕ) : Finset ℕ := bits (a.val[s]!)

theorem take_snoc {α : Type} {l : List α} {i : ℕ} (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] :=
  (List.take_append_getElem h).symm
theorem bits_or_of {a b c : U128} (h : c.val = (a ||| b).val) : bits c = bits a ∪ bits b := by
  rw [UScalar.eq_of_val_eq h, bits_or]
@[step] theorem bit_spec (s : U8) (h1 : 1 ≤ s.val) (h2 : s.val ≤ 128) : plan.bit s ⦃ r => bits r = {s.val} ⦄ := by
  unfold plan.bit
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  ext x
  have : r.val = 2 ^ (s.val - 1) := by
    rw [hr, hi, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simpa [U128.size, U128.numBits] using Nat.pow_lt_pow_right (a := 2) (by decide) (show s.val - 1 < 128 by omega))
  rw [mem_bits, this, Nat.testBit_two_pow, mem_singleton, decide_eq_true_iff]; omega
theorem card_bits_eq (b : U128) : #(bits b) = ((List.range 128).filter b.val.testBit).length := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine card_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ <;> intro x hx <;> simp [mem_bits] at hx ⊢ <;> first | omega | (refine ⟨by omega, hx.2.2⟩)
@[step] theorem count_spec (b : U128) : plan.count b ⦃ r => r.val = #(bits b) ⦄ := by
  unfold plan.count
  step as ⟨i, hi⟩
  rw [card_bits_eq, ← hi]; simp
@[step] theorem first_spec (b : U128) : plan.first b ⦃ r => (bits b = ∅ ∧ r.val = 0) ∨
    (r.val ∈ bits b ∧ ∀ s ∈ bits b, r.val ≤ s) ⦄ := by
  unfold plan.first
  split_ifs with h
  · simp [h]
  · obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.2 (mt bits_eq_empty.1 h)
    rw [mem_bits] at hs
    have hl : (List.range 128).findIdx b.val.testBit < (List.range 128).length :=
      List.findIdx_lt_length_of_exists ⟨s - 1, by simp; omega, hs.2.2⟩
    have ht := List.findIdx_getElem (w := hl)
    have hlo := fun j (hj : j < (List.range 128).findIdx b.val.testBit) => List.not_of_lt_findIdx hj
    simp only [List.getElem_range, List.length_range] at ht hlo hl
    step as ⟨i, hi⟩
    rw [← hi] at ht hlo hl
    step as ⟨i1, hi1⟩
    have e : i1.val = i.val := by rw [hi1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨r, hr⟩
    refine .inr ⟨mem_bits.2 ⟨by omega, by omega, by rwa [hr, e, Nat.add_sub_cancel]⟩, fun x hx => ?_⟩
    rw [mem_bits] at hx
    by_contra hc
    have := hlo (x - 1) (by omega)
    simp [hx.2.2] at this
@[step] theorem set_spec (l : Slice U8) (h : Indexed 128 l.val) : plan.set l ⦃ r => bits r = (nums l.val).toFinset ⦄ := by
  unfold plan.set plan.set_loop
  refine span_loop _ (fun i b => bits b = (nums (l.val.take i)).toFinset) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b _ hi e hI
    simp only [plan.set_loop.body, e, bind_tc_ok]
    have hi' : i.val < l.val.length := by simpa using hi
    have := h _ (List.getElem_mem hi')
    step as ⟨s, hs⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    rw [take_snoc hi', bits_or_of hd, hI, hc, hs]; simp [-List.take_append_getElem]
  · intro it b e hI
    simp only [plan.set_loop.body, e, bind_tc_ok]
    simpa using hI
@[step] theorem parties_spec (b : U128) : parties b ⦃ r => nums r.val = (bits b).sort (· ≤ ·) ⦄ := by
  unfold parties parties_loop
  refine loop.spec_decr_nat (fun x => #(bits x.1)) (fun x => nums x.2.val ++ (bits x.1).sort (· ≤ ·) = (bits b).sort (· ≤ ·))
    _ _ _ ?_ (by simp)
  rintro ⟨left, all⟩ hI
  dsimp only at hI
  simp only [parties_loop.body]
  have hlen := congrArg List.length hI
  have hb := card_bits b
  simp only [List.length_append, List.length_map, length_sort] at hlen
  split_ifs with h
  · have hne : bits left ≠ ∅ := mt bits_eq_empty.1 (by simpa using h)
    step as ⟨s, hs⟩
    obtain ⟨hs, hm⟩ := hs.resolve_left fun x => hne x.1
    have := mem_bits.1 hs
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨l1, hl1⟩
    step as ⟨a1, ha1⟩
    have e : bits l1 = (bits left).erase s.val := by
      rw [show l1 = left &&& ~~~i from UScalar.eq_of_val_eq (by rw [hl1, hi1]), bits_and_not, hi, sdiff_singleton_eq_erase]
    have e2 : (bits left).sort (· ≤ ·) = s.val :: (bits l1).sort (· ≤ ·) := by
      rw [e, ← sort_insert (· ≤ ·) (fun x hx => hm x (mem_of_mem_erase hx)) (notMem_erase _ _), insert_erase hs]
    refine ⟨by rw [← hI, e2, ha1]; simp, ?_⟩
    rw [e]; exact card_erase_lt_of_mem hs
  · have : left = 0#u128 := UScalar.eq_of_val_eq (by simpa using h)
    simpa [this] using hI
@[step] theorem both_spec (p : U8 × U8) (h : 1 ≤ p.1.val ∧ p.1.val < p.2.val ∧ p.2.val ≤ 128) :
    plan.both p ⦃ r => bits r = edge p ⦄ := by
  unfold plan.both
  obtain ⟨u, w⟩ := p
  dsimp only at h
  step*
  simp_all [edge]
theorem endsOf_append (l l' : List (U8 × U8)) : endsOf (l ++ l') = endsOf l ∪ endsOf l' := by
  ext s; simp only [mem_endsOf, mem_union, List.mem_append, or_and_right, exists_or]
@[simp] theorem endsOf_one (p : U8 × U8) : endsOf [p] = edge p := by simp [endsOf, edges]
@[simp] theorem endsOf_nil : endsOf [] = ∅ := rfl
@[step] theorem ends_spec (l : Slice (U8 × U8)) (h : Plain 128 l.val) : plan.ends l ⦃ r => bits r = endsOf l.val ⦄ := by
  unfold plan.ends plan.ends_loop
  refine span_loop _ (fun i b => bits b = endsOf (l.val.take i)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b _ hi e hI
    simp only [plan.ends_loop.body, e, bind_tc_ok]
    have hi' : i.val < l.val.length := by simpa using hi
    have := h _ (List.getElem_mem hi')
    step as ⟨s, hs⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    rw [take_snoc hi', bits_or_of hd, hI, hc, hs, endsOf_append]; simp
  · intro it b e hI
    simp only [plan.ends_loop.body, e, bind_tc_ok]
    simpa using hI
theorem and_eq_zero {a b c : U128} (h : c.val = (a &&& b).val) : c = 0#u128 ↔ Disjoint (bits b) (bits a) := by
  rw [UScalar.eq_of_val_eq h, ← bits_eq_empty, bits_and, disjoint_iff_inter_eq_empty, inter_comm]
@[step] theorem among_spec (l : Slice (U8 × U8)) (out : U128) (h : Plain 128 l.val) :
    plan.among l out ⦃ r => r.val = amongL l.val (bits out) ⦄ := by
  unfold plan.among plan.among_loop
  refine span_loop _ (fun i (k : alloc.vec.Vec (U8 × U8)) => k.val = amongL (l.val.take i) (bits out)) _ _ _ _ (by simp) (by simp [amongL]) ?_ ?_
  · intro i it it' k _ hi e hI
    simp only [plan.among_loop.body, e, bind_tc_ok]
    have hi' : i.val < l.val.length := by simpa using hi
    have := h _ (List.getElem_mem hi')
    have hk : k.val.length ≤ i.val := by rw [hI]; exact (List.length_filter_le _ _).trans (List.length_take_le _ _)
    step as ⟨p, hp⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    have e2 := and_eq_zero hc
    rw [hb, hp] at e2
    split_ifs with hz
    · step as ⟨q, hq⟩
      step as ⟨k1, hk1⟩
      rw [hk1, hI, hq, take_snoc hi']; simp [amongL, e2.1 hz, -List.take_append_getElem]
    · rw [spec_ok]; dsimp only; rw [hI, take_snoc hi']; simp [amongL, mt e2.2 hz, -List.take_append_getElem]
  · intro it b e hI
    simp only [plan.among_loop.body, e, bind_tc_ok]
    simpa using hI
theorem disjoint_endsOf {l : List (U8 × U8)} {e : Finset ℕ} : Disjoint e (endsOf l) ↔ ∀ x ∈ l, Disjoint e (edge x) := by
  simp only [disjoint_left, mem_endsOf, not_exists, not_and]
  exact ⟨fun h x hx _ ha => h ha x hx, fun h _ ha x hx => h x hx ha⟩
theorem spaced_snoc (l : List (U8 × U8)) (p : U8 × U8) :
    spaced (l ++ [p]) = if Disjoint (edge p) (endsOf (spaced l)) then spaced l ++ [p] else spaced l := by
  simp only [disjoint_endsOf]; unfold spaced; rw [List.foldl_append]; simp
@[step] theorem disjoint_spec (l : Slice (U8 × U8)) (h : Plain 128 l.val) : plan.disjoint l ⦃ r => r.val = spaced l.val ⦄ := by
  unfold plan.disjoint plan.disjoint_loop
  refine span_loop (σ := U128 × alloc.vec.Vec (U8 × U8)) _ (fun i k => k.2.val = spaced (l.val.take i) ∧ bits k.1 = endsOf k.2.val)
    _ _ _ _ (by simp) (by simp [spaced]) ?_ ?_
  · rintro i it it' ⟨t, k⟩ _ hi e ⟨hI, hJ⟩
    simp only [plan.disjoint_loop.body, e, bind_tc_ok]
    dsimp only at hI hJ
    have hi' : i.val < l.val.length := by simpa using hi
    have := h _ (List.getElem_mem hi')
    have hk : k.val.length ≤ i.val := by rw [hI]; exact (spaced_sublist _).length_le.trans (List.length_take_le _ _)
    step as ⟨p, hp⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    have e2 := and_eq_zero hc
    rw [hb, hp, hJ, hI] at e2
    split_ifs with hz
    · step as ⟨q, hq⟩
      step as ⟨b', hb'⟩
      step as ⟨t1, ht1⟩
      step as ⟨q', hq'⟩
      step as ⟨k1, hk1⟩
      rw [bits_or_of ht1, hk1, hJ, hI, hq', hb', hq, take_snoc hi', spaced_snoc, if_pos (e2.1 hz), endsOf_append]; simp
    · rw [spec_ok]; dsimp only; rw [hJ, hI, take_snoc hi', spaced_snoc, if_neg (mt e2.2 hz)]; simp
  · rintro it ⟨t, k⟩ e hI
    simp only [plan.disjoint_loop.body, e, bind_tc_ok]
    simpa using hI.1
theorem amongL_sublist (l : List (U8 × U8)) (out : Finset ℕ) : (amongL l out).Sublist l := List.filter_sublist
theorem amongL_anti (l : List (U8 × U8)) {a b : Finset ℕ} (h : a ⊆ b) : (amongL l b).Sublist (amongL l a) :=
  List.monotone_filter_right _ fun _ x => decide_eq_true ((of_decide_eq_true x).mono_right h)
theorem spaced_pairwise (l : List (U8 × U8)) : (edges (spaced l)).Pairwise Disjoint := by
  induction l using List.reverseRecOn with
  | nil => simp [spaced, edges]
  | append_singleton l p ih =>
    rw [spaced_snoc]; split_ifs with h
    · rw [disjoint_endsOf] at h
      simp only [edges, List.map_append, List.pairwise_append, List.map_cons, List.map_nil, List.pairwise_singleton,
        List.mem_singleton, List.mem_map, true_and] at ih ⊢
      exact ⟨ih, by rintro _ ⟨x, hx, rfl⟩ _ rfl; exact (h x hx).symm⟩
    · exact ih
theorem spaced_meets {l : List (U8 × U8)} {p : U8 × U8} (hp : p ∈ l) : ¬ Disjoint (edge p) (endsOf (spaced l)) := by
  induction l using List.reverseRecOn with
  | nil => simp at hp
  | append_singleton l q ih =>
    rw [spaced_snoc]
    rcases List.mem_append.1 hp with hp | hp <;> split_ifs with h
    · rw [endsOf_append]; exact fun x => ih hp (x.mono_right subset_union_left)
    · exact ih hp
    · obtain rfl := List.mem_singleton.1 hp
      rw [endsOf_append, endsOf_one]; intro x
      have := disjoint_self.1 (x.mono_right subset_union_right)
      simp [edge] at this
    · obtain rfl := List.mem_singleton.1 hp; exact h
theorem Plain.card_edge {n : ℕ} {l : List (U8 × U8)} (h : Plain n l) {p : U8 × U8} (hp : p ∈ l) : #(edge p) = 2 := by
  have := h p hp; exact card_pair (by omega)
theorem Plain.endsOf_subset {n : ℕ} {l : List (U8 × U8)} (h : Plain n l) : endsOf l ⊆ Icc 1 n := fun s hs => by
  obtain ⟨p, hp, hs⟩ := mem_endsOf.1 hs
  have := h p hp
  rw [mem_edge] at hs; rw [mem_Icc]; omega
theorem Plain.card_endsOf {n : ℕ} {l : List (U8 × U8)} (h : Plain n l) (hd : (edges l).Pairwise Disjoint) :
    #(endsOf l) = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [edges, List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hd
    rw [show p :: l = [p] ++ l from rfl, endsOf_append, endsOf_one, card_union_of_disjoint (disjoint_endsOf.2 hd.1),
      h.card_edge List.mem_cons_self, ih (h.sub (List.subset_cons_self _ _)) hd.2]
    simp; omega
theorem Indexed.length_le {n : ℕ} {l : List U8} (h : Indexed n l) (hd : l.Nodup) : l.length ≤ n := by
  have : (nums l).Nodup := hd.map fun _ _ => UScalar.eq_of_val_eq
  have h2 : (nums l).toFinset ⊆ Icc 1 n := fun s hs => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs); exact mem_Icc.2 (h x hx)
  simpa [List.toFinset_card_of_nodup this] using card_le_card h2
theorem Plain.length_le {n : ℕ} {l : List (U8 × U8)} (h : Plain n l) (hd : l.Nodup) : l.length ≤ n * n := by
  have : (l.map fun p => (p.1.val, p.2.val)).Nodup := hd.map fun _ _ e =>
    Prod.ext (UScalar.eq_of_val_eq (congrArg Prod.fst e)) (UScalar.eq_of_val_eq (congrArg Prod.snd e))
  have h2 : (l.map fun p => (p.1.val, p.2.val)).toFinset ⊆ Icc 1 n ×ˢ Icc 1 n := fun s hs => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs)
    have := h x hx; simp; omega
  simpa [List.toFinset_card_of_nodup this] using card_le_card h2
end Refine.MoulinMajorityFull.Plan
