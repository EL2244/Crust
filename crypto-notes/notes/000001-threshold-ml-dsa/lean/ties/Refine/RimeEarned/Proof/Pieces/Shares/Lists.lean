import Refine.RimeEarned.Proof.Pieces.Shares.Draw
/-! # The sets and vectors that a party holds -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Signed Sh
variable {sx : shares.Shares} {i : ℕ} {s : Shares} {gid : Array U8 64#usize}
namespace Sh
section
omit [rime_earned.Ext]
theorem holding_filter (L : List Parties) {G : Parties} (h : i ∈ G) : holding L G = (holding L [i]).filter (G ⊆ L[·]!) := by
  simp only [holding, List.filter_filter]
  refine List.filter_congr fun m _ => ?_
  generalize L[m]! = U
  simpa using fun c : G ⊆ U => c h
theorem holding_nodup (L : List Parties) (G : Parties) : (holding L G).Nodup := (holding_sorted L G).imp fun h => h.ne
/-- The sets of the two lists rise and lie in 1 to N. -/
def Fine (ρ : Row) (U : Parties) : Prop := U.Pairwise (· < ·) ∧ (∀ j ∈ U, 1 ≤ j ∧ j ≤ ρ.N) ∧ U.length ≤ ρ.N
theorem fine_of_mem {k U} (h : U ∈ ρ.sets k) : Fine ρ U := by
  obtain ⟨-, h1, h2⟩ := mem_sets.1 h
  refine ⟨h1, h2, ?_⟩
  have := (List.subperm_of_subset (h1.imp fun h => h.ne) (l₂ := List.range' 1 ρ.N) fun j hj => by
    have := h2 j hj; rw [List.mem_range'_1]; omega).length_le
  simpa using this
theorem holder_fine {m} (h : m < ρ.holders.length) : Fine ρ ρ.holders[m]! := fine_of_mem (k := ρ.g) (get_mem h)
theorem group_mem {n} (h : n < ρ.groups.length) : ∃ z ∈ ρ.sizes, ρ.groups[n]! ∈ ρ.sets z.k := List.mem_flatMap.1 (get_mem h)
theorem group_fine {n} (h : n < ρ.groups.length) : Fine ρ ρ.groups[n]! := let ⟨_, _, h⟩ := group_mem h; fine_of_mem h
theorem of_held {m} (h : m ∈ ρ.held i) : m < ρ.holders.length ∧ i ∈ ρ.holders[m]! := by simpa using mem_holding.1 h
theorem of_own {n} (h : n ∈ ρ.own i) : n < ρ.groups.length ∧ i ∈ ρ.groups[n]! := by simpa using mem_holding.1 h
theorem slice_get {T : Type} [Inhabited T] (v : List T) (a n j : ℕ) (h : j < n) : (List.slice a (a + n) v)[j]! = v[a + j]! := by
  simp only [List.slice, List.getElem!_eq_getElem?_getD, Nat.add_sub_cancel_left, List.getElem?_take, if_pos h, List.getElem?_drop]
theorem sum_filter' (l : List ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℤ) :
    ((l.filter (P ·)).map f).sum = (l.map fun a => if P a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : P a <;> simp [c, ih]
theorem sum_take (l : List ℕ) (f : ℕ → ℤ) {k} (h : k < l.length) : ((l.take (k + 1)).map f).sum = ((l.take k).map f).sum + f l[k]! := by
  rw [take_succ_get _ _ h]; simp
theorem inter_le {U S : Parties} (h : U.Pairwise (· < ·)) : (U ∩ S).length ≤ U.length ∧ (U ∩ S).length ≤ S.length :=
  ⟨List.length_filter_le _ _, (List.subperm_of_subset ((h.imp fun h => h.ne).filter _) fun _ hx => (List.mem_inter_iff.1 hx).2).length_le⟩
theorem inter_pos {U S : Parties} (h : i ∈ U) (h' : i ∈ S) : 1 ≤ (U ∩ S).length := List.length_pos_of_mem (List.mem_inter_iff.2 ⟨h, h'⟩)
theorem idxOf_at {L : List Parties} {G : Parties} {a} (h : a < (holding L G).length) : (holding L G).idxOf (holding L G)[a]! = a := by
  rw [getElem!_pos _ a h]; exact (holding_nodup L G).idxOf_getElem a h
/-- Entry a of two lists of values, one after the other. -/
theorem both_at {α : Type} [Inhabited α] (A B : List ℕ) (f g : ℕ → α) {a : ℕ} (h : a < A.length + B.length) :
    (A.map f ++ B.map g)[a]! = if a < A.length then f A[a]! else g B[a - A.length]! := by
  rw [getElem!_pos _ a (by simpa using h)]
  split_ifs with c
  · rw [List.getElem_append_left (by simpa using c), List.getElem_map, getElem!_pos A a c]
  · rw [List.getElem_append_right (by simpa using c), List.getElem_map, getElem!_pos B _ (by omega)]; simp
theorem setsOf_length : (setsOf ρ i).length = (ρ.held i).length + (ρ.own i).length := by simp [setsOf]
theorem setsOf_le (h : ρ ∈ rows) : (setsOf ρ i).length ≤ 31180 ∧ (ρ.nc ≠ 0 → (setsOf ρ i).length ≤ 130) := by
  have c := rows_counted ρ h
  have := c.holders.2 i; have := c.groups.2 i
  rw [setsOf_length]
  exact ⟨by omega, fun z => by have := (c.small z).2.2.2.2.2.2 i; omega⟩
theorem place_at {v : List Usize} {l : List ℕ} (h : nats v = l) : v.length = l.length ∧ ∀ a : ℕ, (v[a]!).val = l[a]! := by
  subst h
  refine ⟨by simp, fun a => ?_⟩
  simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases v[a]? <;> rfl
theorem part_left {α : Type} (b t : List α) {a n : ℕ} (h : a + n ≤ b.length) : part (b ++ t) a n = part b a n := by
  rw [part, part, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
theorem flat_length {l : List ℕ} {f : ℕ → Bytes} (h : ∀ m, (f m).length = 32) : (l.flatMap f).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons]; omega
theorem part_flat {l : List ℕ} {f : ℕ → Bytes} (h : ∀ m, (f m).length = 32) {a : ℕ} (ha : a < l.length) :
    part (l.flatMap f) (32 * a) 32 = f l[a]! := by
  conv_lhs => rw [← List.take_append_drop a l, List.drop_eq_getElem_cons ha, List.flatMap_append, List.flatMap_cons]
  rw [part, List.drop_left' (by rw [flat_length h, List.length_take, min_eq_left ha.le]), List.take_left' (h _), getElem!_pos l a ha]
end
theorem vec_slice {T : Type} (v : alloc.vec.Vec T) (a b : Usize) (n : ℕ) (h : b.val = a.val + n) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩ ⦃ r => r.val = List.slice a.val (a.val + n) v.val ⦄ := by
  step as ⟨r, hr, _⟩
  rw [hr, h]
theorem key_of_spec (hρ : ρ ∈ rows) (h : IsShares sx x gid ρ i s) (l : U16) (hl : 1 ≤ l.val ∧ l.val ≤ ρ.N) :
    shares.Shares.pair sx l ⦃ k => bytes k.val = s.pair l.val ⦄ := by
  obtain ⟨-, e, len⟩ := h.keys
  have hN := (rows_counted ρ hρ).N.2
  have lp : sx.pairs.val.length = 32 * ρ.N := by rw [← Rust.bytes_length, e, flat_length len, List.length_range']
  unfold shares.Shares.pair
  simp only [lift, bind_tc_ok]
  have el : (core.convert.num.FromUsizeU16.from l).val = l.val := by simp
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine spec_mono (cut_spec _ _ _ (by simp [Slice.length, lp]; omega)) fun k hk => ?_
  rw [hk, bytes_part, deref_val, e, hb, ha, el]
  refine (part_flat len (by simp; omega)).trans (congrArg s.pair ?_)
  rw [getElem!_pos _ _ (by simp; omega), List.getElem_range']; omega
end Sh
end Refine.RimeEarned.Pieces
