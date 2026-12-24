-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.E
import Refine.FlatRegistered.Proof.Same.Place
import Refine.Flat.Proof.Push
/-! # The positions of queries -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Iop.Inner.Open (ringClaim ringWeight)
open Aggregate.Iop.Fields (K)
open Aggregate.Flat (cat)
open Rust (range_loop)

theorem index_words_spec (k : Usize) : opening.index_words k ⦃ r => r.val = (k.val + 1) / 2 ⦄ := by
  unfold opening.index_words
  step as ⟨r, hr⟩
  simpa using hr
theorem positions_length (w : List Word) (first k depth : ℕ) : (Flat203.positions w first k depth).length = k := by
  simp [Flat203.positions]
theorem positions_lt {w : List Word} {first k depth x : ℕ} (h : x ∈ Flat203.positions w first k depth) : x < 2 ^ depth := by
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 h
  exact Nat.mod_lt _ (by positivity)
theorem map_val_eq {v : List U32} {k : ℕ} {f : ℕ → ℕ} (h : Pt (fun x y => x.val = y) v k f) :
    v.map (·.val) = (List.range k).map f :=
  List.ext_getElem (by simp [h.1]) fun i h1 _ => by simpa using h.get (by simpa using h1)
theorem positions_from_spec (w : Slice U64) (first k depth : Usize) (hd : depth.val ≤ 31) (h : first.val + k.val ≤ 2 * w.length)
    (hw : w.length ≤ 2 ^ 16) : opening.positions_from w first k depth ⦃ r =>
      r.val.map (·.val) = Flat203.positions (wds w.val) first.val k.val depth.val ⦄ := by
  unfold opening.positions_from opening.positions_from_loop
  have hw' : w.val.length ≤ 65536 := hw
  have h' : first.val + k.val ≤ 2 * w.val.length := h
  step as ⟨b, hb⟩
  refine WP.spec_mono (push_pt (fun (x : U32) y => x.val = y) (fun j => (if first.val + j < (wds w.val).length then
    ((wds w.val).getD (first.val + j) 0).val else ((wds w.val).getD (first.val + j - (wds w.val).length) 0).val / 2 ^ 32) %
      2 ^ depth.val) _ first b _ rfl (by omega) ?_ ?_) fun r hr => ?_
  · intro i it it' v h1 h2 e hv
    simp only [opening.positions_from_loop.body, e, bind_tc_ok, lift]
    have key : (if i < w.len then w.index_usize i else do
        let i2 ← i - w.len
        let i3 ← w.index_usize i2
        i3 >>> 32#i32) ⦃ x => x.val = if i.val < (wds w.val).length then ((wds w.val).getD i.val 0).val
          else ((wds w.val).getD (i.val - (wds w.val).length) 0).val / 2 ^ 32 ⦄ := by
      split
      · have c : i.val < w.val.length := by scalar_tac
        step as ⟨x, hx⟩
        simp [wds, c, hx]
      · have c : ¬ i.val < w.val.length := by scalar_tac
        step as ⟨j, hj⟩
        have c' : j.val < w.val.length := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨z, hz⟩
        have : i.val - w.val.length = j.val := by scalar_tac
        simp [wds, c, c', this, hz, hx, Nat.shiftRight_eq_div_pow]
    step with key as ⟨x, hx⟩
    step as ⟨m, hm⟩
    have hp : 2 ^ depth.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hd
    have em : m.val = 2 ^ depth.val := by rw [hm, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by rw [size64]; omega)]
    have : m.val ≠ 0 := by rw [em]; positivity
    step as ⟨z, hz⟩
    step as ⟨u, hu⟩
    refine ⟨_, u, rfl, hu, ?_⟩
    have hlt : z.val < 2 ^ depth.val := by rw [hz, em]; exact Nat.mod_lt _ (by positivity)
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (show z.val < 2 ^ UScalarTy.U32.numBits from (by omega : z.val < 2 ^ 32)), hz, em, hx, show first.val + (i.val - first.val) = i.val by omega]
  · intro it it' v e
    simp only [opening.positions_from_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
  · rw [map_val_eq hr, Flat203.positions, show b.val - first.val = k.val by omega, List.range'_eq_map_range, List.map_map]
    rfl

theorem distinct_sorted (xs : List ℕ) : (Flat203.distinct xs).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
theorem mem_distinct {xs : List ℕ} {x : ℕ} : x ∈ Flat203.distinct xs ↔ x ∈ xs := by simp [Flat203.distinct]
theorem distinct_length (xs : List ℕ) : (Flat203.distinct xs).length ≤ xs.length := by
  rw [Flat203.distinct, Finset.length_sort]; exact List.toFinset_card_le _

/-- r is the least member of l from floor on, or 2^32 if there is none. -/
def Least (l : List ℕ) (floor r : ℕ) : Prop :=
  r ≤ 2 ^ 32 ∧ (r < 2 ^ 32 → r ∈ l ∧ floor ≤ r) ∧ ∀ x ∈ l, floor ≤ x → r ≤ x
theorem places_top_spec : (1#u64 <<< 32#i32 : Result U64) ⦃ r => r.val = 2 ^ 32 ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, size64]; rfl
theorem least_from_spec (xs : Slice U32) (floor : U64) :
    opening.least_from xs floor ⦃ r => Least (xs.val.map (·.val)) floor.val r.val ⦄ := by
  unfold opening.least_from opening.least_from_loop
  step with places_top_spec as ⟨t, ht⟩
  refine range_loop _ xs.length (fun j (r : U64) => Least ((xs.val.map (·.val)).take j) floor.val r.val) _ _ _ (by simp) (by simp)
    ⟨ht.le, by omega, by simp⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2, h3⟩
    simp only [opening.least_from_loop.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    have hc : (UScalar.cast .U64 x).val = x.val := by simp
    have hx32 : x.val < 2 ^ 32 := x.hBounds
    have et : (xs.val.map (·.val)).take (i.val + 1) = (xs.val.map (·.val)).take i.val ++ [x.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi)]; simp [hx]
    rw [et]
    have keep (c : floor.val ≤ x.val → r.val ≤ x.val) : Least ((xs.val.map (·.val)).take i.val ++ [x.val]) floor.val r.val :=
      ⟨h1, fun c' => ⟨List.mem_append_left _ (h2 c').1, (h2 c').2⟩, fun z hz => (List.mem_append.1 hz).elim (h3 z)
        fun hz => by rw [List.mem_singleton.1 hz]; exact c⟩
    split
    · split
      · refine (WP.spec_ok _).2 ⟨_, rfl, by omega, fun _ => ⟨by simp, by scalar_tac⟩, fun z hz c => ?_⟩
        rcases List.mem_append.1 hz with hz | hz
        · have := h3 z hz c; scalar_tac
        · rw [List.mem_singleton.1 hz, hc]
      · exact (WP.spec_ok _).2 ⟨_, rfl, keep fun _ => by scalar_tac⟩
    · exact (WP.spec_ok _).2 ⟨_, rfl, keep fun _ => by scalar_tac⟩
  · intro it r e hr
    simp only [opening.least_from_loop.body, e, bind_tc_ok]
    exact ⟨r, rfl, by rwa [List.take_of_length_le (by simp)] at hr⟩
theorem distinct_spec (xs : Slice U32) :
    opening.distinct xs ⦃ r => r.val.map (·.val) = Flat203.distinct (xs.val.map (·.val)) ⦄ := by
  unfold opening.distinct opening.distinct_loop
  set l := xs.val.map (·.val) with hl
  have small : ∀ x ∈ l, x < 2 ^ 32 := fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.hBounds
  step with least_from_spec xs 0#u64 as ⟨t, ht⟩
  refine loop.spec_decr_nat (fun x => 2 ^ 32 - x.2.val) (fun x => (x.1.val.map (·.val)).Pairwise (· < ·) ∧
    (∀ z, z ∈ x.1.val.map (·.val) ↔ z ∈ l ∧ z < x.2.val) ∧ x.2.val ≤ 2 ^ 32 ∧ (x.2.val < 2 ^ 32 → x.2.val ∈ l)) _ _ _ ?_
    ⟨by simp, fun z => ⟨by simp, fun h => by have := ht.2.2 z h.1 (by simp); have := h.2; simp at *; omega⟩, ht.1,
      fun h => (ht.2.1 h).1⟩
  rintro ⟨v, nx⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  simp only [opening.distinct_loop.body, lift]
  step with places_top_spec as ⟨top, htop⟩
  split
  · have c : nx.val < 2 ^ 32 := by scalar_tac
    have hc : (UScalar.cast .U32 nx).val = nx.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt c
    have sorted : (v.val.map (·.val) ++ [nx.val]).Pairwise (· < ·) :=
      List.pairwise_append.2 ⟨h1, by simp, fun a ha b hb => by rw [List.mem_singleton.1 hb]; exact ((h2 a).1 ha).2⟩
    have hlen : v.val.length < Usize.max := by
      have := (List.Nodup.subperm (sorted.imp ne_of_lt) fun z hz => (List.mem_append.1 hz).elim (fun h => ((h2 z).1 h).1)
        fun h => List.mem_singleton.1 h ▸ h4 c).length_le
      simp [hl] at this
      scalar_tac
    step as ⟨w, hw⟩
    step as ⟨k, hk⟩
    step with least_from_spec xs k as ⟨n', g⟩
    obtain ⟨g1, g2, g3⟩ := g
    have e : w.val.map (·.val) = v.val.map (·.val) ++ [nx.val] := by simp [hw, hc]
    have lt : nx.val < n'.val := by by_cases c' : n'.val < 2 ^ 32 <;> [have := (g2 c').2; skip] <;> omega
    refine ⟨e ▸ sorted, fun z => ?_, g1, fun c' => (g2 c').1, by omega⟩
    rw [e, List.mem_append, h2, List.mem_singleton]
    constructor
    · rintro (h | rfl)
      exacts [⟨h.1, by omega⟩, ⟨h4 c, lt⟩]
    · rintro ⟨h5, h6⟩
      have := g3 z h5
      by_cases c' : z = nx.val
      exacts [.inr c', .inl ⟨h5, by omega⟩]
  · have c : nx.val = 2 ^ 32 := by scalar_tac
    refine (WP.spec_ok _).2 (List.Pairwise.eq_of_mem_iff h1 (distinct_sorted l) fun z => ?_)
    rw [h2, mem_distinct, c]
    exact and_iff_left_of_imp (small z)

end Refine.FlatRegistered.Code
