import Refine.Gyre.Proof.CheckParts
/-! # Rows of challenge values, unreduced sums, and interpolation at whole numbers -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Finset
open _root_.Gyre _root_.Gyre.Engine

abbrev Word16 := Array U32 16#usize
theorem ExtIs.of_eq {a : Word16} {x y : Engine.Ext Fq} (h : ExtIs a x) (e : x = y) : ExtIs a y := e ▸ h
theorem ExtIs.eq_iff {a b : Word16} {x y : Engine.Ext Fq} (ha : ExtIs a x) (hb : ExtIs b y) : a = b ↔ x = y := by
  refine ⟨fun e => funext fun k => ((ha.at k).eq_iff (hb.at k)).1 (by rw [e]), fun e => ?_⟩
  subst e
  exact Aeneas.Std.Array.ext _ _ (List.map_injective_iff.2 (fun _ _ h => UScalar.eq_of_val_eq h) (ha.trans hb.symm))
theorem word16_eq (a b : Word16) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a.to_slice b.to_slice
    fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  rw [← e', ← e]
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]

/-- The list is the `n` values of `V`. -/
def Row (l : List Word16) (n : ℕ) (V : ℕ → Engine.Ext Fq) : Prop := l.length = n ∧ ∀ i < n, ExtIs l[i]! (V i)
section Rows
variable {l : List Word16} {n : ℕ} {V W : ℕ → Engine.Ext Fq} {a : Word16} {x : Engine.Ext Fq}
theorem Row.congr (h : Row l n V) (e : ∀ i < n, V i = W i) : Row l n W := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem Row.push (h : Row l n V) (ha : ExtIs a (V n)) : Row (l ++ [a]) (n + 1) V := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
  · have := h.2 i c
    rwa [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (h.1 ▸ c), ← List.getElem!_eq_getElem?_getD]
  · rw [List.getElem!_eq_getElem?_getD, ← h.1, List.getElem?_concat_length]; exact h.1 ▸ ha
theorem Row.set (h : Row l n V) {i : ℕ} (ha : ExtIs a (W i)) (e : ∀ j < n, j ≠ i → V j = W j) : Row (l.set i a) n W := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  by_cases c : j = i
  · subst c; rw [getElem!_pos _ j (by simp [h.1, hj]), List.getElem_set_self]; exact ha
  · have := h.2 j hj
    rwa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, ← e j hj c]
theorem row_replicate (ha : ExtIs a x) (n : ℕ) : Row (List.replicate n a) n fun _ => x :=
  ⟨by simp, fun i hi => by rw [getElem!_pos _ i (by simpa using hi), List.getElem_replicate]; exact ha⟩
theorem row_slice {s : Slice Word16} (h : Row s.val n V) {i : Usize} {k : ℕ} (e : i.val = k) (hi : k < n) :
    Slice.index_usize s i ⦃ r => ExtIs r (V k) ⦄ := by
  subst e
  have hl : i.val < s.val.length := h.1 ▸ hi
  refine spec_mono (Slice.index_usize_spec s i hl) fun x hx => ?_
  have := h.2 _ hi
  rwa [hx, ← getElem!_pos s.val i.val hl]
theorem row_vec {s : alloc.vec.Vec Word16} (h : Row s.val n V) {i : Usize} {k : ℕ} (e : i.val = k) (hi : k < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Word16) s i ⦃ r => ExtIs r (V k) ⦄ := by
  subst e
  have hl : i.val < s.val.length := h.1 ▸ hi
  step as ⟨x, hx⟩
  have := h.2 _ hi
  rwa [hx, ← getElem!_pos s.val i.val hl]
theorem row_array {N : Usize} {s : Array Word16 N} (h : Row s.val n V) {i : Usize} {k : ℕ} (e : i.val = k) (hi : k < n) :
    Array.index_usize s i ⦃ r => ExtIs r (V k) ⦄ := by
  subst e
  have hl : i.val < s.val.length := h.1 ▸ hi
  step as ⟨x, hx⟩
  have := h.2 _ hi
  rwa [hx, ← getElem!_pos s.val i.val hl]
theorem row_push {s : alloc.vec.Vec Word16} (h : Row s.val n V) (ha : ExtIs a (V n)) (hn : n < 2 ^ 31) :
    alloc.vec.Vec.push s a ⦃ r => Row r.val (n + 1) V ⦄ := by
  have := h.1
  step as ⟨r, hr⟩
  rw [hr]; exact h.push ha
end Rows

/-- Sixteen unreduced sums, each at most `B`, whose residues are `x`. -/
def Acc (s : Array U64 16#usize) (x : Engine.Ext Fq) (B : ℕ) : Prop :=
  ∀ k : Fin 16, (s.val[k.val]!).val ≤ B ∧ ((s.val[k.val]!).val : Fq) = x k
theorem Acc.mono {s x y B C} (h : Acc s x B) (e : x = y) (hB : B ≤ C) : Acc s y C := fun k => ⟨(h k).1.trans hB, e ▸ (h k).2⟩
theorem acc_zero : Acc (Array.repeat 16#usize 0#u64) 0 0 := fun k => by
  rw [getElem!_pos _ _ (by rw [Array.repeat_val, List.length_replicate]; simp)]
  simp only [Array.repeat_val, List.getElem_replicate]
  exact ⟨le_rfl, rfl⟩
theorem acc_gather [gyre.Ext] {s x B} {c : U32} {v : Fq} {a : Word16} {y} (h : Acc s x B) (hc : Is c v) (ha : ExtIs a y)
    (hB : B < 2 ^ 60) : extension.gather s c a ⦃ r => Acc r (x + v • y) (B + 2 ^ 46) ⦄ := by
  have hq : (q - 1) ^ 2 ≤ 2 ^ 46 := by norm_num [q]
  refine spec_mono (gather_spec (n := fun k => (s.val[k.val]!).val) (fun _ => rfl) hc.1 ha.lt
    fun k => by have := (h k).1; omega) fun r hr k => ?_
  have h1 : c.val * (a.val[k.val]!).val ≤ (q - 1) ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul (by have := hc.1; omega) (by have := ha.lt k.val k.isLt; omega)
  rw [hr k]
  beta_reduce
  refine ⟨by have := (h k).1; omega, ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, (h k).2, hc.2, (ha.at k).2]; rfl
theorem acc_settle [gyre.Ext] {s x B} (h : Acc s x B) (hB : B < 2 ^ 52) : extension.settle s ⦃ r => ExtIs r x ⦄ :=
  spec_mono (settle_spec (n := fun k => (s.val[k.val]!).val) (fun _ => rfl) fun k => (h k).1.trans_lt hB) fun _ hr =>
    hr.of_eq (funext fun k => (h k).2)

/-! ## Wiping returns -/
theorem each_ok {Z : Type} {f : Z → Result Z} (hf : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih =>
    unfold zeroize.each
    exact spec_bind (hf x) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
theorem wipe_array {Z : Type} {N : Usize} {inst : zeroize.Zeroize Z} (h : ∀ x, inst.zeroize x ⦃ _ => True ⦄) (a : Array Z N) :
    Array.Insts.ZeroizeZeroize.zeroize inst a ⦃ _ => True ⦄ :=
  spec_bind (each_ok h _) fun _ _ => (spec_ok _).2 trivial
theorem wipe_vec {Z : Type} {inst : zeroize.Zeroize Z} (h : ∀ x, inst.zeroize x ⦃ _ => True ⦄) (a : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst a ⦃ _ => True ⦄ :=
  spec_bind (each_ok h _) fun _ _ => (spec_ok _).2 trivial

/-! ## Interpolation on the nodes 0 to 15 -/
/-- The weight of node `j` at the whole number `u`. -/
def lw (u j : ℕ) : Fq := Party.weight (List.range 16) u j
theorem lagrange_nat (u j : ℕ) : lagrange 16 j (.of (u : Fq)) = .of (lw u j) := by
  apply Engine.Ext.ev_injective
  rw [ev_lagrange, Engine.Ext.ev_of, Engine.Ext.ev_of, lw, Party.weight, map_list_prod, List.map_map, Finset.prod_eq_multiset_prod,
    Finset.erase_val, Finset.range_val, Multiset.range, Multiset.coe_erase, Multiset.map_coe, Multiset.prod_coe]
  have hl : ∀ l : List ℕ, (l >>= fun a => pure (a : Fq)) = l.map (Nat.cast : ℕ → Fq) := fun l => by induction l <;> simp_all
  rw [hl, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [mul_comm]
/-- The value at `u` of the polynomial through `g 0, …, g 15`. -/
def ip (g : ℕ → Fq) (u : ℕ) : Fq := if u < 16 then g u else ∑ j ∈ range 16, lw u j * g j
theorem interpolate_nat (V : ℕ → Engine.Ext Fq) (u : ℕ) :
    interpolate 16 V (.of (u : Fq)) = if u < 16 then V u else ∑ j ∈ range 16, lw u j • V j := by
  split_ifs with h
  · exact interpolate_node (by norm_num [q]) h V
  · refine Finset.sum_congr rfl fun j _ => Engine.Ext.ev_injective ?_
    rw [lagrange_nat]; simp
theorem interpolate_scaled (c : Engine.Ext Fq) (g : ℕ → Fq) (u : ℕ) :
    interpolate 16 (fun j => c.act (.of (g j))) (.of (u : Fq)) = ip g u • c := by
  rw [interpolate_nat, ip]
  apply Engine.Ext.ev_injective
  split_ifs <;> simp [Finset.sum_mul, mul_comm, mul_left_comm, mul_assoc, Finset.mul_sum]
theorem interpolate_of (g : ℕ → Fq) (u : ℕ) : interpolate 16 (fun j => .of (g j)) (.of (u : Fq)) = .of (ip g u) := by
  rw [interpolate_nat, ip]
  apply Engine.Ext.ev_injective
  split_ifs <;> simp
/-- The values of a fold: each block of 16 at a point, and the inner product at a whole number. -/
def at16 (W : ℕ → Engine.Ext Fq) (r : Engine.Ext Fq) (s : ℕ) : Engine.Ext Fq := interpolate 16 (fun j => W (j + 16 * s)) r
def hAt (m : ℕ) (X Y : ℕ → Engine.Ext Fq) (u : ℕ) : Engine.Ext Fq := ∑ s ∈ range m, (at16 X (.of u) s).mul (at16 Y (.of u) s)
theorem at16_zero {W : ℕ → Engine.Ext Fq} {M : ℕ} (h : ∀ i, M ≤ i → W i = 0) (r) (s : ℕ) (hs : (M + 15) / 16 ≤ s) : at16 W r s = 0 := by
  unfold at16 interpolate
  refine Finset.sum_eq_zero fun j _ => Engine.Ext.ev_injective ?_
  have e : W (j + 16 * s) = 0 := h _ (by omega)
  simp only [e, Engine.Ext.ev_act, Engine.Ext.ev_zero, mul_zero]
end Refine.Gyre
