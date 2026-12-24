import Refine.ChainLocked.Proof.Base
noncomputable section
namespace Refine.ChainLocked.Holder
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest quorum)
open Refine.Chain (dig toProposal SignedBy encodeList)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting be)
open Refine.RangeKeys (Wide)
open Refine.Maps

variable {T : Type}
theorem at_slice {l : Slice T} {i : Usize} {x} (h : l.val[i.val]? = some x) : Slice.index_usize l i = ok x := by
  simp [Slice.index_usize, h]
theorem at_vec {v : alloc.vec.Vec T} {i : Usize} {x} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := at_slice (l := v.slice) h
theorem at_mut {v : alloc.vec.Vec T} {i : Usize} {x} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (x, v.set i) := by
  have : Slice.index_usize v.slice i = ok x := at_slice (l := v.slice) h
  simp only [alloc.vec.Vec.index_mut, Slice.index_mut_usize, this, bind_tc_ok]
  rfl
theorem at_vec' {v : alloc.vec.Vec T} {i : Usize} {x} (h : v.val[i.val]? = some x) : v.index_usize i = ok x := by
  simp [alloc.vec.Vec.index_usize, h]
theorem at_mut' {v : alloc.vec.Vec T} {i : Usize} {x} (h : v.val[i.val]? = some x) : v.index_mut_usize i = ok (x, v.set i) := by
  simp [alloc.vec.Vec.index_mut_usize, at_vec' h]
theorem set_same {l : List T} {i x} (h : l[i]? = some x) : l = l.set i x := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 h; simp
theorem vec_ne (a b : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 a b = ok (!decide (a.val = b.val)) := by
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  split
  · have : ∀ x y : List U8, x.length = y.length → List.anyM (fun p : U8 × U8 => core.cmp.PartialEqU8.ne p.1 p.2) (x.zip y) =
        ok (!decide (x = y)) := by
      intro x
      induction x with
      | nil => rintro (_ | _) h <;> simp_all <;> rfl
      | cons a x ih =>
        rintro (_ | ⟨b, y⟩) h
        · cases h
        · have := ih y (by simpa using h)
          by_cases e : a = b <;> simp_all [List.anyM, core.cmp.impls.PartialEqU8.ne, liftFun2] <;> rfl
    exact this _ _ (by simpa using ‹_›)
  · rw [decide_eq_false fun e => ‹¬ _› (by simp [e])]; rfl
theorem from_bool (k : Bool) : (core.convert.num.FromUsizeBool.from k).val = k.toNat := by cases k <;> rfl

theorem no_swap {α : Type} {a b : α} : ∀ {l : List α}, l.Nodup → [a, b].Sublist l → [b, a].Sublist l → False
  | [], _, h, _ => by cases h
  | x :: l, n, h, h' => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 n
    rcases List.sublist_cons_iff.1 h with p | ⟨r, e, p⟩ <;> rcases List.sublist_cons_iff.1 h' with q | ⟨r', e', q⟩
    · exact no_swap n2 p q
    · cases e'; exact n1 (p.subset (a := b) (by simp))
    · cases e; exact n1 (q.subset (a := a) (by simp))
    · cases e; cases e'; exact n1 (p.subset (by simp))

/-- Fewer strikes first, and the lower number among equals. -/
def Before (l : List ℕ) (i j : ℕ) : Prop := l[i - 1]! < l[j - 1]! ∨ l[i - 1]! = l[j - 1]! ∧ i ≤ j
theorem order_before (l : List ℕ) : (order l).Pairwise (Before l) := by
  have tr : ∀ a b c : ℕ, decide (l[a - 1]! ≤ l[b - 1]!) = true → decide (l[b - 1]! ≤ l[c - 1]!) = true →
    decide (l[a - 1]! ≤ l[c - 1]!) = true := by intro a b c; simp only [decide_eq_true_eq]; omega
  have tot : ∀ a b : ℕ, (decide (l[a - 1]! ≤ l[b - 1]!) || decide (l[b - 1]! ≤ l[a - 1]!)) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have p := List.mergeSort_perm (List.range' 1 l.length) fun i j => decide (l[i - 1]! ≤ l[j - 1]!)
  refine List.pairwise_iff_forall_sublist.2 fun {a b} h => ?_
  have le := List.pairwise_iff_forall_sublist.1 (List.pairwise_mergeSort tr tot _) h
  simp only [decide_eq_true_eq] at le
  by_contra c
  have hb : b < a := by unfold Before at c; omega
  have ma : a ∈ List.range' 1 l.length := p.subset (h.subset (by simp))
  have mb : b ∈ List.range' 1 l.length := p.subset (h.subset (by simp))
  refine no_swap (p.nodup_iff.2 List.nodup_range') h (List.pair_sublist_mergeSort tr tot (by unfold Before at c; rw [decide_eq_true_eq]; omega) ?_)
  exact List.sublist_of_subperm_of_pairwise (r := (· < ·))
    (List.subperm_of_subset (by simp; omega) (by simp only [List.cons_subset, ma, mb]; simp))
    (by simpa using hb) List.pairwise_lt_range'

@[step] theorem ranks_spec (l : Slice U32) (h : l.val.length ≤ 128) :
    held.ranks l ⦃ r => nats r.val = (List.range l.val.length).map fun i => 256 * (nats l.val)[i]! + i ⦄ := by
  unfold held.ranks held.ranks_loop
  refine index_loop _ (fun i (z : alloc.vec.Vec U64) => nats z.val = (List.range i).map fun i => 256 * (nats l.val)[i]! + i)
    _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro i it it' z hi e hI
    have hl : i.val < l.val.length := by simpa using hi
    have lz : z.val.length = i.val := by simpa using congrArg List.length hI
    simp only [held.ranks_loop.body, e, bind_tc_ok, lift]
    step as ⟨v, hv⟩
    have cv : (UScalar.cast .U64 v).val = v.val := by scalar_tac
    have ci := usize_cast_u64 i
    have := v.hBounds
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho, nats_append, hI, List.range_succ, List.map_append, List.map_singleton, Refine.RangeKeys.nats_get, ← hv]
    simp [nats, hb, ha, cv, ci]
  · intro it it' z e hI
    simp only [held.ranks_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩

@[step] theorem order_spec (l : Slice U32) (h : l.val.length ≤ 128) : held.order l ⦃ r => nats r.val = order (nats l.val) ⦄ := by
  unfold held.order held.order_loop
  step as ⟨k, hk⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  step as ⟨s, hs⟩
  have p : (nats s.val).Perm (nats k.val) := by rw [hs]; exact (List.perm_insertionSort _ _).map _
  have up : (nats s.val).Pairwise (· ≤ ·) := by
    rw [hs, nats, List.pairwise_map]; exact List.pairwise_insertionSort (fun a b : U64 => key a ≤ key b) _
  have ls : s.val.length ≤ 128 := by have := p.length_eq; rw [hk] at this; simp at this; omega
  refine index_loop _ (fun i (z : alloc.vec.Vec Usize) => nats z.val = ((nats s.val).take i).map (· % 256 + 1))
    _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro i it it' z hi e hI
    have hl : i.val < s.val.length := by simpa using hi
    have lz : z.val.length ≤ i.val := by have := congrArg List.length hI; simp at this; omega
    simp only [held.order_loop.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    rw [at_vec (v := ⟨s⟩) (List.getElem?_eq_getElem hl), bind_tc_ok]
    step as ⟨a, ha⟩
    have ca : (UScalar.cast .Usize a).val = a.val := by
      rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; have := System.Platform.numBits_eq; rcases this with e | e <;> simp [e] <;> omega
    have := usize_big
    step as ⟨b, hb⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho, nats_append, hI, List.take_add_one, List.map_append]
    simp [nats, hb, ha, ca, hl]
  · intro it it' z e hI
    simp only [held.order_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hI, List.take_of_length_le (by simp)]
    refine List.Perm.eq_of_pairwise (le := Before (nats l.val)) (fun a b _ _ x y => by unfold Before at x y; omega) ?_
      (order_before _) ?_
    · rw [List.pairwise_map]
      refine up.imp_of_mem fun {a b} ma mb le => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (hk ▸ p.subset ma)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (hk ▸ p.subset mb)
      rw [List.mem_range] at hi hj
      have ei : (256 * (nats l.val)[i]! + i) % 256 = i := by omega
      have ej : (256 * (nats l.val)[j]! + j) % 256 = j := by omega
      simp only [Before, ei, ej, Nat.add_sub_cancel]
      omega
    · refine (p.map _).trans (.trans (.of_eq ?_) (List.mergeSort_perm _ _).symm)
      rw [hk, List.map_map, List.range'_eq_map_range, nats_length]
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      simp only [Function.comp]; omega

end Refine.ChainLocked.Holder
