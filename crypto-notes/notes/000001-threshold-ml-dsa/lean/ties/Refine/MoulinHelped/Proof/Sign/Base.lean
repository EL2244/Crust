import Refine.MoulinHelped.Core.Proof.Fips.Base
import Refine.MoulinHelped.Core.Proof.Pick.Base
import Refine.MoulinHelped.Core.Proof.Statistic.Factors
import Refine.MoulinHelped.Proof.Reads
import Rust.MoulinMajority.Funs.Sign
import MoulinHelped.Proof.Packed.Base
open Common Moulin MoulinMajority
/-! # Lists of residues, place by place -/
noncomputable section
namespace Refine.Helped.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core
open Moulin.Engine (nth)
variable {ty : UScalarTy} {m n : ℕ} {l l' : List (UScalar ty)} {f g : ℕ → ZMod m}

/-- The list has n words, and word i is the least residue of f i. -/
def Tab (l : List (UScalar ty)) (n : ℕ) (f : ℕ → ZMod m) : Prop := l.length = n ∧ ∀ i (h : i < l.length), l[i].val = (f i).val
theorem tab_iff : Tab l n f ↔ nats l = (List.range n).map fun i => (f i).val := by
  refine ⟨fun h => List.ext_getElem (by simp [h.1]) fun i a b => ?_, fun h => ⟨by simpa using congrArg List.length h, fun i hi => ?_⟩⟩
  · simp only [nats, List.getElem_map, List.getElem_range]; exact h.2 i _
  · have e := List.getElem_of_eq h (i := i) (by simpa using hi)
    simpa only [nats, List.getElem_map, List.getElem_range] using e
theorem holdsP_tab {l : List U64} {x : Vals} : HoldsP l n x ↔ Tab l n fun i => (x i).1 := tab_iff.symm
theorem holdsQ_tab {l : List U32} {x : Vals} : HoldsQ l n x ↔ Tab l n fun i => (x i).2 := tab_iff.symm
theorem below_tab {v : Fin n → ZMod m} : Rust.Below m l v ↔ Tab l n (nth v) := by
  rw [tab_iff, Rust.Below, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  exact iff_of_eq (congrArg _ (List.map_congr_left fun i _ => by simp [nth]))
theorem Tab.below (h : Tab l n f) : Rust.Below m l fun i : Fin n => f i :=
  below_tab.2 ⟨h.1, fun i hi => by rw [h.2 i hi, nth, dif_pos (h.1 ▸ hi)]⟩
theorem Tab.congr (h : Tab l n f) (e : ∀ i < n, f i = g i) : Tab l n g := ⟨h.1, fun i hi => e i (h.1 ▸ hi) ▸ h.2 i hi⟩
theorem tab_nil (f : ℕ → ZMod m) : Tab ([] : List (UScalar ty)) 0 f := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Tab.append {k : ℕ} (h : Tab l n f) (h' : Tab l' k fun i => f (n + i)) : Tab (l ++ l') (n + k) f := by
  refine ⟨by simp [h.1, h'.1], fun i hi => ?_⟩
  rw [List.getElem_append]; split
  · exact h.2 i _
  · rename_i c; rw [h'.2]; dsimp only; rw [show n + (i - l.length) = i by have := h.1; omega]
theorem Tab.push (h : Tab l n f) {y : UScalar ty} (e : y.val = (f n).val) : Tab (l ++ [y]) (n + 1) f :=
  h.append ⟨rfl, fun i hi => by obtain rfl : i = 0 := by simpa using hi
                                exact e⟩
theorem Tab.slice (h : Tab l n f) {a b : ℕ} (hb : b ≤ n) : Tab (l.slice a b) (b - a) fun i => f (a + i) := by
  have := h.1
  refine ⟨by simp [List.slice]; omega, fun i hi => ?_⟩
  simp only [List.slice, List.getElem_take, List.getElem_drop]; exact h.2 _ _
theorem Tab.set (h : Tab l n f) {i : ℕ} {y : UScalar ty} (e : y.val = (g i).val) (r : ∀ j < n, j ≠ i → f j = g j) :
    Tab (l.set i y) n g := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  rw [List.getElem_set]; split
  · subst j; exact e
  · rw [h.2, r j (by have := h.1; simp at hj; omega) (by omega)]
theorem Tab.vec {v : alloc.vec.Vec (UScalar ty)} (h : Tab v.val n f) (i : Usize) (hi : i.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v i ⦃ x => x.val = (f i.val).val ⦄ := by
  have := h.1
  step as ⟨x, e⟩
  rw [e, ← h.2 i.val (by omega)]
theorem Tab.at {v : Slice (UScalar ty)} (h : Tab v.val n f) (i : Usize) (hi : i.val < n) :
    v.index_usize i ⦃ x => x.val = (f i.val).val ⦄ := by
  have := h.1
  step as ⟨x, e⟩
  rw [e, ← h.2 i.val (by omega)]
theorem add_q {a b : U32} {x y : Fq} (ha : a.val = x.val) (hb : b.val = y.val) :
    field.Fq.Insts.CoreOpsArithAddFqFq.add a b ⦃ r => r.val = (x + y).val ⦄ :=
  spec_mono (fq_add_spec a b (Fips.ok_of ha).1 (Fips.ok_of hb).1) fun r e => by
    rw [← (Fips.ok_of ha).2, ← (Fips.ok_of hb).2, ← e.2, fqOf, ZMod.val_cast_of_lt e.1]
theorem add_p {a b : U64} {x y : Fp} (ha : a.val = x.val) (hb : b.val = y.val) :
    field.Fp.Insts.CoreOpsArithAddFpFp.add a b ⦃ r => r.val = (x + y).val ⦄ :=
  spec_mono (fp_add_spec a b (Fips.okp_of ha).1 (Fips.okp_of hb).1) fun _ e =>
    Fips.of_okp ((Fips.okp_of ha).2 ▸ (Fips.okp_of hb).2 ▸ e)
theorem dot_tab {a b : Slice U64} {f g : ℕ → Fp} (ha : Tab a.val n f) (hb : Tab b.val n g) (hn : n < 2 ^ 32) :
    field.Fp.dot a b ⦃ r => r.val = (∑ i ∈ Finset.range n, f i * g i).val ⦄ := by
  have ok {l : List U64} {f : ℕ → Fp} (h : Tab l n f) : ∀ x ∈ l, FpOk x := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (Fips.okp_of (h.2 i hi)).1
  refine spec_mono (fp_dot_spec a b (ok ha) (ok hb) (by rw [ha.1, hb.1]; simpa using hn)) fun r e => Fips.of_okp ⟨e.1, ?_⟩
  rw [e.2, dotOf, ha.1, hb.1, min_self]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [List.getD_eq_getElem _ _ (by simp [ha.1, hi]), List.getD_eq_getElem _ _ (by simp [hb.1, hi]), List.getElem_map, List.getElem_map,
    (Fips.okp_of (ha.2 i _)).2, (Fips.okp_of (hb.2 i _)).2]
theorem extend_secret {T : Type} (z : zeroize.DefaultIsZeroes T) (hc : ∀ x, z.coremarkerCopyInst.cloneInst.clone x = ok x)
    (v : alloc.vec.Vec T) (s : Slice T) (h : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice z v s ⦃ r => (show alloc.vec.Vec T from r).val = v.val ++ s.val ⦄ := by
  simp only [secret.SecretVec.extend_from_slice, secret.SecretVec.room, bind_tc_ok]
  exact spec_bind (Gate.extend_spec _ hc v s h) fun r e => (spec_ok _).2 e
end Refine.Helped.Sign
