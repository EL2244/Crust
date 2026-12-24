import Refine.MoulinCore.Proof.Secret
import Refine.MoulinMajority.Proof.Engine.FoldDefs
import Refine.MoulinMajority.Proof.Engine.Round
open Moulin MoulinMajority.Check
/-! # Tables of values, and the calls on fields in their terms -/
noncomputable section
namespace Refine.Moulin.Fold
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Refine.Moulin.Check Refine.Moulin.Eng
open Moulin.Engine (nth)
/-! ## Loops -/
abbrev Span := core.ops.range.Range Usize
abbrev nextOf (it : Span) := core.iter.range.IteratorRange.next core.iter.range.StepUsize it
/-- A loop on a range a..b with a state. I k s holds before the turn k. -/
theorem span_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (a b : Usize) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, a.val ≤ i.val → i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val)
    (fun x => x.1.end = b ∧ a.val ≤ x.1.start.val ∧ x.1.start.val ≤ b.val ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨rfl, le_rfl, hab, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' s h2 ‹_› e h4) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨e2, by dsimp only; omega, by dsimp only; omega, e1 ▸ h⟩, by dsimp only; omega⟩
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' s e (by rwa [show b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h

/-! ## Tables -/
section
variable {α β : Type} {R : α → β → Prop} {l : List α} {n : ℕ} {f g : ℕ → β}
/-- The list has n entries, and entry i stands for f i. -/
def Tab (R : α → β → Prop) (l : List α) (n : ℕ) (f : ℕ → β) : Prop := l.length = n ∧ ∀ i (h : i < l.length), R l[i] (f i)
theorem Tab.len (h : Tab R l n f) : l.length = n := h.1
theorem Tab.get (h : Tab R l n f) (i : ℕ) (hi : i < l.length) : R l[i] (f i) := h.2 i hi
theorem Tab.nil (f : ℕ → β) : Tab R [] 0 f := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Tab.congr (h : Tab R l n f) (e : ∀ i < n, f i = g i) : Tab R l n g :=
  ⟨h.1, fun i hi => e i (h.1 ▸ hi) ▸ h.2 i hi⟩
theorem Tab.mono {S : α → β → Prop} (h : Tab R l n f) (e : ∀ x v, R x v → S x v) : Tab S l n f :=
  ⟨h.1, fun i hi => e _ _ (h.2 i hi)⟩
theorem Tab.push (h : Tab R l n f) {x : α} (hx : R x (f n)) : Tab R (l ++ [x]) (n + 1) f := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases c : i < l.length
  · rw [List.getElem_append_left c]; exact h i c
  · obtain rfl : i = l.length := by simp at hi; omega
    simpa using hx
theorem Tab.append {l' : List α} {m : ℕ} (h : Tab R l n f) (h' : Tab R l' m fun i => f (n + i)) :
    Tab R (l ++ l') (n + m) f := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨by simp [h'.1], fun i hi => ?_⟩
  by_cases c : i < l.length
  · rw [List.getElem_append_left c]; exact h i c
  · rw [List.getElem_append_right (by omega)]
    have := h'.2 (i - l.length) (by simp at hi; omega)
    simpa only [show l.length + (i - l.length) = i by omega] using this
/-- Entry i is replaced, and all others keep their values. -/
theorem Tab.set (h : Tab R l n f) {i : ℕ} {x : α} (hx : R x (g i)) (e : ∀ j < n, j ≠ i → f j = g j) :
    Tab R (l.set i x) n g := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  rw [List.getElem_set]
  have hj' : j < l.length := by simpa using hj
  split_ifs with c
  · exact c ▸ hx
  · exact e j (h.1 ▸ hj') (Ne.symm c) ▸ h.2 j hj'
theorem Tab.replicate {x : α} (hx : ∀ i < n, R x (f i)) : Tab R (List.replicate n x) n f :=
  ⟨by simp, fun i hi => by simpa using hx i (by simpa using hi)⟩
theorem Tab.take (h : Tab R l n f) {m : ℕ} (hm : m ≤ n) : Tab R (l.take m) m f :=
  ⟨by simp [h.1, hm], fun i hi => by rw [List.getElem_take]; exact h.2 i _⟩
theorem Tab.drop (h : Tab R l n f) (m : ℕ) : Tab R (l.drop m) (n - m) fun i => f (m + i) :=
  ⟨by simp [h.1], fun i hi => by rw [List.getElem_drop]; exact h.2 _ _⟩
theorem Tab.slice (h : Tab R l n f) {a b : ℕ} (hb : b ≤ n) : Tab R (l.slice a b) (b - a) fun i => f (a + i) :=
  (h.drop a).take (by omega)

theorem deref_val (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
theorem Tab.deref {v : alloc.vec.Vec α} (h : Tab R v.val n f) : Tab R (alloc.vec.Vec.deref v).val n f := by rwa [deref_val]
theorem hcast_small (i : Usize) (h : i.val < 2 ^ 63) : (UScalar.hcast .I64 i).val = i.val := by
  rw [UScalar.hcast_val_eq, show IScalarTy.I64.numBits = 64 from rfl]; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem tab_slice (s : Slice α) (i : Usize) (h : Tab R s.val n f) (hi : i.val < n) : s.index_usize i ⦃ x => R x (f i.val) ⦄ := by
  have := h.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _
theorem tab_vec (s : alloc.vec.Vec α) (i : Usize) (h : Tab R s.val n f) (hi : i.val < n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) s i ⦃ x => R x (f i.val) ⦄ := by
  have := h.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _
theorem tab_array {N : Usize} (s : Array α N) (i : Usize) (h : Tab R s.val n f) (hi : i.val < n) :
    s.index_usize i ⦃ x => R x (f i.val) ⦄ := by
  have := h.1; step as ⟨x, e⟩; exact e ▸ h.2 _ _
theorem tab_slice_mut (s : Slice α) (i : Usize) (h : Tab R s.val n f) (hi : i.val < n) :
    s.index_mut_usize i ⦃ x back => R x (f i.val) ∧ ∀ y, (back y).val = s.val.set i.val y ⦄ := by
  have := h.1; step as ⟨x, back, e, e'⟩; exact ⟨e ▸ h.2 _ _, fun y => by simp [e']⟩
end

/-! ## Values -/
abbrev K := extension.Ext field.Fp 8#usize
abbrev FP := field.Fp.Insts.Moulin_coreFieldScalar
/-- A word in range that holds v. -/
def IsP (x : U64) (v : Fp) : Prop := FpOk x ∧ fpOf x = v
/-- Value c of an element. -/
def part (v : Kp) (c : ℕ) : Fp := nth (MoulinMajority.Check.coords v) c
theorem part_fin (v : Kp) (c : Fin 8) : part v c = MoulinMajority.Check.coords v c := by simp [part, nth]
theorem part_add (s t : Kp) (c : ℕ) : part (s + t) c = part s c + part t c := by
  unfold part nth; split <;> simp
theorem part_smul (u : Fp) (s : Kp) (c : ℕ) : part (u • s) c = u * part s c := by
  unfold part nth; split <;> simp
theorem part_zero (c : ℕ) : part 0 c = 0 := by unfold part nth; split <;> simp
theorem part_sum {ι : Type} (S : Finset ι) (f : ι → Kp) (c : ℕ) : part (∑ i ∈ S, f i) c = ∑ i ∈ S, part (f i) c := by
  unfold part nth; split <;> simp
theorem kis_iff {x : K} {v : Kp} : KIs x v ↔ Tab IsP x.val 8 (part v) := by
  have hl : x.val.length = 8 := x.property
  refine ⟨fun h => ⟨hl, fun i hi => ?_⟩, fun h c => ?_⟩
  · have := h ⟨i, show i < 8 by omega⟩
    exact ⟨this.1, this.2.trans (part_fin v ⟨i, by omega⟩).symm⟩
  · have := h.2 c (by have : c.val < 8 := c.isLt; omega)
    exact ⟨this.1, this.2.trans (part_fin v c)⟩
/-- A point and the inverse of its product of differences, as weights_at reads them. -/
def IsPoint (a : Array U64 2#usize) (v : Fp × Fp) : Prop := Tab IsP a.val 2 fun i => if i = 0 then v.1 else v.2
def Pts (l : List (Array U64 2#usize)) (n : ℕ) (x : ℕ → Fp) : Prop := Tab IsPoint l n fun a => (x a, apart n x a)
/-- The root of order 2 k. -/
def root (k : ℕ) : Fp := 7 ^ ((Moulin.P - 1) / (2 * k))
theorem second_root {j : ℕ} (hj : j ≤ 16) : IsPrimitiveRoot (root (2 ^ j)) (2 * 2 ^ j) := by
  have h := IsPrimitiveRoot.orderOf ((7 : Fp) ^ ((Moulin.P - 1) / (2 * 2 ^ j)))
  rwa [orderOf_second hj] at h
theorem bounds {P : MoulinMajority.Plan} (h : Sized P) : 0 < P.k1 ∧ 0 < P.k2 ∧ P.k1 + P.k2 ≤ 2 ^ 13 ∧ P.k1 * P.k2 ≤ 2 ^ 25 := by
  have h1 := P.k1_pos
  have h3 : P.k1 * P.k2 ≤ P.products + P.k1 - 1 := Nat.mul_div_le _ _
  have := h.2
  have least : P.k1 + P.k2 ≤ 2 ^ 12 + ceilDiv P.products (2 ^ 12) := by
    cases e : (List.range 17).argmin fun j => 2 ^ j + ceilDiv P.products (2 ^ j) with
    | none => exact absurd (List.argmin_eq_none.1 e) (by simp)
    | some j =>
      have k : P.k1 = 2 ^ j := by rw [← best_k1, best, e]; rfl
      have := List.le_of_mem_argmin (List.mem_range.2 (show 12 < 17 by decide)) e
      rwa [← k] at this
  have : ceilDiv P.products (2 ^ 12) ≤ 2 ^ 12 := by unfold ceilDiv; omega
  exact ⟨h1, P.k2_pos h.1, by omega, by omega⟩
theorem d_val : suite.D.val = 8 := by unfold suite.D; rfl
theorem columns_val : fold.COLUMNS.val = 8 := by unfold fold.COLUMNS; rfl
@[step] theorem row_spec : fold.ROW ⦃ r => r.val = 72 ⦄ := by
  unfold fold.ROW; have := d_val; have := columns_val; step*
theorem row_eq : fold.ROW = ok 72#usize := by
  obtain ⟨r, e, h⟩ := spec_imp_exists row_spec
  rw [e, show r = 72#usize from UScalar.eq_of_val_eq h]
section
variable {T : Type}
@[step] theorem secret_push (z : _root_.zeroize.DefaultIsZeroes T) (v : secret.Secret (alloc.vec.Vec T)) (x : T)
    (h : v.val.length < Usize.max) : secret.SecretVec.push z v x ⦃ r => r.val = v.val ++ [x] ⦄ := by
  simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]; step as ⟨r, e⟩; exact e
@[step] theorem div_ceil_spec (x y : Usize) (hy : 0 < y.val) :
    core.num.Usize.div_ceil x y ⦃ r => r.val = ceilDiv x.val y.val ⦄ := by
  exact Rust.roundUp_spec x y hy
end
variable {a b : U64} {u v : Fp} {x y : K} {s t : Kp}
/-! ## Fp -/
theorem isP_zero : IsP field.Fp.ZERO 0 := by unfold field.Fp.ZERO; exact ⟨by unfold FpOk; decide, by simp [fpOf]⟩
theorem isP_one : IsP field.Fp.ONE 1 := by unfold field.Fp.ONE; exact ⟨by unfold FpOk; decide, by simp [fpOf]⟩
@[step] theorem p_spec : field.P ⦃ r => r.val = Moulin.P ⦄ :=
  P_spec
@[step] theorem fp_add (ha : IsP a u) (hb : IsP b v) : field.Fp.Insts.CoreOpsArithAddFpFp.add a b ⦃ r => IsP r (u + v) ⦄ :=
  ha.2 ▸ hb.2 ▸ fp_add_spec a b ha.1 hb.1
@[step] theorem fp_sub (ha : IsP a u) (hb : IsP b v) : field.Fp.Insts.CoreOpsArithSubFpFp.sub a b ⦃ r => IsP r (u - v) ⦄ :=
  ha.2 ▸ hb.2 ▸ fp_sub_spec a b ha.1 hb.1
@[step] theorem fp_mul (ha : IsP a u) (hb : IsP b v) : field.Fp.Insts.CoreOpsArithMulFpFp.mul a b ⦃ r => IsP r (u * v) ⦄ :=
  ha.2 ▸ hb.2 ▸ fp_mul_spec a b ha.1 hb.1
@[step] theorem fp_neg (ha : IsP a u) : field.Fp.Insts.CoreOpsArithNegFp.neg a ⦃ r => IsP r (-u) ⦄ :=
  ha.2 ▸ fp_neg_spec a ha.1
@[step] theorem fp_from (i : I64) : field.Fp.from_i64 i ⦃ r => IsP r (i.val : Fp) ⦄ :=
  fp_from_i64_spec i
@[step] theorem fp_reduce (i : U64) : field.Fp.reduce i ⦃ r => IsP r (i.val : Fp) ⦄ :=
  fp_reduce_spec i
@[step] theorem fp_reduce_sum (i : U128) (h : i.val < 2 ^ 120) : field.Fp.reduce_sum i ⦃ r => IsP r (i.val : Fp) ⦄ :=
  fp_reduce_sum_spec i h
@[step] theorem fp_pow (ha : IsP a u) (e : U64) : field.Fp.pow a e ⦃ r => IsP r (u ^ e.val) ⦄ :=
  ha.2 ▸ fp_pow_spec a e ha.1
@[step] theorem fp_inv (ha : IsP a u) : field.Fp.inv a ⦃ r => IsP r u⁻¹ ⦄ :=
  ha.2 ▸ fp_inv_spec a ha.1
@[step] theorem fp_value (a : U64) : field.Fp.value a ⦃ r => r = a ⦄ := by simp [field.Fp.value]
@[step] theorem fp_times (ha : IsP a u) (hb : IsP b v) : field.Fp.times a b ⦃ r => r.val ≤ 2 ^ 88 ∧ (r.val : Fp) = u * v ⦄ := by
  refine spec_mono (fp_times_spec a b) fun r e => ?_
  have h1 : a.val ≤ 2 ^ 44 := ha.1.le.trans (by decide)
  have h2 : b.val ≤ 2 ^ 44 := hb.1.le.trans (by decide)
  exact ⟨e ▸ (Nat.mul_le_mul h1 h2).trans (by norm_num), by rw [e, Nat.cast_mul, ← ha.2, ← hb.2]; rfl⟩

/-! ## K -/
theorem names : Ext.Names (7 : Fp) := if_pos rfl
@[step] theorem k_zero : extension.Ext.ZERO 8#usize FP ⦃ r => KIs r 0 ⦄ := Ext.zero_spec fpLaws 7
@[step] theorem k_one : extension.Ext.ONE 8#usize FP ⦃ r => KIs r 1 ⦄ := Ext.one_spec fpLaws 7
@[step] theorem k_of (ha : IsP a u) : extension.Ext.of 8#usize FP a ⦃ r => KIs r (algebraMap Fp Kp u) ⦄ :=
  ha.2 ▸ Ext.of_spec fpLaws 7 a ha.1
@[step] theorem k_add (hx : KIs x s) (hy : KIs y t) : extension.Ext.Insts.CoreOpsArithAddExtExt.add FP x y ⦃ r => KIs r (s + t) ⦄ :=
  Ext.add_spec fpLaws 7 hx hy
@[step] theorem k_sub (hx : KIs x s) (hy : KIs y t) : extension.Ext.Insts.CoreOpsArithSubExtExt.sub FP x y ⦃ r => KIs r (s - t) ⦄ :=
  Ext.sub_spec fpLaws 7 hx hy
@[step] theorem k_mul (hx : KIs x s) (hy : KIs y t) : extension.Ext.Insts.CoreOpsArithMulExtExt.mul FP x y ⦃ r => KIs r (s * t) ⦄ :=
  Ext.mul_spec fpLaws 7 names (by decide) hx hy
@[step] theorem k_scale (hx : KIs x s) (ha : IsP a u) : extension.Ext.scale FP x a ⦃ r => KIs r (u • s) ⦄ :=
  ha.2 ▸ Ext.scale_spec fpLaws 7 hx a ha.1
theorem k_ne (hx : KIs x s) (hy : KIs y t) : core.cmp.PartialEq.ne.trait_default
    (extension.Ext.Insts.CoreCmpPartialEqExt 8#usize field.Fp.Insts.CoreCmpPartialEqFp) x y ⦃ r => (r = true ↔ s ≠ t) ⦄ := by
  obtain ⟨b, e, h⟩ := spec_imp_exists (Ext.eq_spec fpLaws 7 hx hy)
  have e' : extension.Ext.Insts.CoreCmpPartialEqExt.eq field.Fp.Insts.CoreCmpPartialEqFp x y = ok b := e
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, e', bind_tc_ok, spec_ok]
  cases b
  · exact ⟨fun _ c => absurd (h.2 c) (by simp), fun _ => rfl⟩
  · exact ⟨fun c => absurd c (by simp), fun c => absurd (h.1 rfl) c⟩
theorem k_elem (x : K) (n : Usize) : alloc.vec.from_elem (extension.Ext.Insts.CoreCloneClone 8#usize field.Fp.Insts.CoreCloneClone) x n
    ⦃ v => v.val = List.replicate n.val x ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ x n (Ext.clone_eq fpLaws x)) fun _ h => h.1
end Refine.Moulin.Fold
