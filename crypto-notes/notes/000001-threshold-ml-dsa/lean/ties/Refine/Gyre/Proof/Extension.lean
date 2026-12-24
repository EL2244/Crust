import Refine.Gyre.Proof.Basic
import Refine.Gyre.Proof.Defs
import Rust.Gyre.Funs.Extension
import Gyre.Engine.Proof.Field
import Refine.Mldsa.Proof.Basic
/-! # The field of challenges: `F_q[X]/(X^16 - 10)` on arrays of sixteen words -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre.Engine (Ext)
open _root_.Gyre.Circuit (nth)

/-- Sixteen sums that are not reduced, as numbers. -/
def Sums (s : Array U64 16#usize) (n : Fin 16 → ℕ) : Prop := ∀ k : Fin 16, (s.val[k.val]!).val = n k

theorem extIs_iff {a : Array U32 16#usize} {x : Ext Fq} : ExtIs a x ↔ ∀ j < 16, Is a.val[j]! (nth x j) := by
  rw [ExtIs, holds_ofFn]
  exact ⟨fun h => h.2, fun h => ⟨by simpa using a.property, h⟩⟩
theorem ExtIs.at {a : Array U32 16#usize} {x : Ext Fq} (h : ExtIs a x) (k : Fin 16) : Is a.val[k.val]! (x k) := by
  have := extIs_iff.1 h k.val k.isLt
  simpa [nth] using this
theorem ExtIs.lt {a : Array U32 16#usize} {x : Ext Fq} (h : ExtIs a x) (j : ℕ) (hj : j < 16) : (a.val[j]!).val < q :=
  (extIs_iff.1 h j hj).1
theorem extIs_of {a : Array U32 16#usize} {x : Ext Fq} (h : ∀ k : Fin 16, Is a.val[k.val]! (x k)) : ExtIs a x :=
  extIs_iff.2 fun j hj => by simpa [nth, hj] using h ⟨j, hj⟩

/-- A loop over `0..16` that writes place `i` of an array of words with a value that `y` gives. -/
theorem ext_map {body : Span × Array U32 16#usize → Result (ControlFlow (Span × Array U32 16#usize) (Array U32 16#usize))}
    {s : Array U32 16#usize} {y : Ext Fq}
    (hs : ∀ (i : Usize) it it' (x : Array U32 16#usize), i.val < 16 → nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ v, Is v (nth y i.val) ∧ r = cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, 16#usize⟩, s) ⦃ r => ExtIs r y ⦄ := by
  refine spec_mono (fill_loop body (fun j v => Is v (nth y j)) _ _ s (by simp) (by simp) ?_ hd) ?_
  · intro i it it' x _ hi e _ _
    exact hs i it it' x (by simpa using hi) e
  · rintro r ⟨h, -⟩
    exact extIs_iff.2 fun j hj => h j (Nat.zero_le _) (by simpa using hj)

theorem zero_is : ExtIs extension.ZERO 0 := by
  refine extIs_iff.2 fun j hj => ?_
  have e : extension.ZERO.val[j]! = 0#u32 := by
    rw [getElem!_pos _ _ (by rw [extension.ZERO, Array.repeat_val, List.length_replicate]; simpa using hj)]
    simp only [extension.ZERO, Array.repeat_val, List.getElem_replicate]
  rw [e]; simpa [nth, hj] using is_zero

@[step] theorem constant_spec [Ext] {a : U32} {v : Fq} (h : Is a v) : extension.constant a ⦃ r => ExtIs r (Ext.of v) ⦄ := by
  unfold extension.constant
  step as ⟨r, hr⟩
  refine extIs_iff.2 fun j hj => ?_
  rw [hr, Array.set_val_eq]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp only [extension.ZERO, Array.repeat_val]
    simp_lists
    simpa [nth, Ext.of] using h
  · simp only [extension.ZERO, Array.repeat_val]
    simp_lists
    have : (⟨j, hj⟩ : Fin 16) ≠ 0 := fun e => by simp [Fin.ext_iff] at e; omega
    simpa [nth, hj, Ext.of, this] using is_zero

@[step] theorem read_spec [Ext] {v : Slice U32} {at' : Usize} {n : ℕ} {f : ℕ → Fq} (h : Reads v.val n f) (hn : at'.val + 16 ≤ n) :
    extension.read v at' ⦃ r => ExtIs r (Ext.read f at'.val) ⦄ := by
  unfold extension.read extension.read_loop
  refine ext_map (fun i it it' x hi e => ?_) (fun it it' x e => ?_)
  · simp only [extension.read_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    refine spec_bind (read_slice h hk (by omega)) fun w hw => ?_
    step as ⟨y, hy⟩
    exact ⟨w, by simpa [nth, hi, Ext.read] using hw, by rw [hy]⟩
  · simp [extension.read_loop.body, e]

@[step] theorem plus_spec [Ext] {a b : Array U32 16#usize} {x y : Ext Fq} (ha : ExtIs a x) (hb : ExtIs b y) :
    extension.plus a b ⦃ r => ExtIs r (x + y) ⦄ := by
  unfold extension.plus extension.plus_loop
  refine ext_map (fun i it it' z hi e => ?_) (fun it it' z e => ?_)
  · simp only [extension.plus_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨w, hw⟩
    have iu := extIs_iff.1 ha i.val hi; have iw := extIs_iff.1 hb i.val hi
    rw [← getElem!_pos a.val i.val (by simpa using hi)] at hu
    rw [← getElem!_pos b.val i.val (by simpa using hi)] at hw
    rw [← hu] at iu; rw [← hw] at iw
    refine spec_bind (add_is iu iw) fun s hs => ?_
    step as ⟨y', hy⟩
    exact ⟨s, by simpa [nth, hi] using hs, by rw [hy]⟩
  · simp [extension.plus_loop.body, e]

@[step] theorem minus_spec [Ext] {a b : Array U32 16#usize} {x y : Ext Fq} (ha : ExtIs a x) (hb : ExtIs b y) :
    extension.minus a b ⦃ r => ExtIs r (x - y) ⦄ := by
  unfold extension.minus extension.minus_loop
  refine ext_map (fun i it it' z hi e => ?_) (fun it it' z e => ?_)
  · simp only [extension.minus_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨w, hw⟩
    have iu := extIs_iff.1 ha i.val hi; have iw := extIs_iff.1 hb i.val hi
    rw [← getElem!_pos a.val i.val (by simpa using hi)] at hu
    rw [← getElem!_pos b.val i.val (by simpa using hi)] at hw
    rw [← hu] at iu; rw [← hw] at iw
    refine spec_bind (sub_is iu iw) fun s hs => ?_
    step as ⟨y', hy⟩
    exact ⟨s, by simpa [nth, hi] using hs, by rw [hy]⟩
  · simp [extension.minus_loop.body, e]

@[step] theorem scaled_spec [Ext] {s : U32} {v : Fq} {a : Array U32 16#usize} {x : Ext Fq} (hs : Is s v) (ha : ExtIs a x) :
    extension.scaled s a ⦃ r => ExtIs r (v • x) ⦄ := by
  unfold extension.scaled extension.scaled_loop
  refine ext_map (fun i it it' z hi e => ?_) (fun it it' z e => ?_)
  · simp only [extension.scaled_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    have iu := extIs_iff.1 ha i.val hi
    rw [← getElem!_pos a.val i.val (by simpa using hi)] at hu
    rw [← hu] at iu
    refine spec_bind (mul_is hs iu) fun w hw => ?_
    step as ⟨y', hy⟩
    exact ⟨w, by simpa [nth, hi] using hw, by rw [hy]⟩
  · simp [extension.scaled_loop.body, e]

@[step] theorem settle_spec [Ext] {sum : Array U64 16#usize} {n : Fin 16 → ℕ} (h : Sums sum n) (hb : ∀ k, n k < 2 ^ 52) :
    extension.settle sum ⦃ r => ExtIs r fun k => (n k : Fq) ⦄ := by
  unfold extension.settle extension.settle_loop
  refine ext_map (fun i it it' z hi e => ?_) (fun it it' z e => ?_)
  · simp only [extension.settle_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    have hn : (sum.val[i.val]!).val = n ⟨i.val, hi⟩ := h ⟨i.val, hi⟩
    rw [getElem!_pos sum.val i.val (by simpa using hi), ← hu] at hn
    refine spec_bind (Mldsa.reduce_spec u (by rw [hn]; exact hb _)) fun w hw => ?_
    step as ⟨y', hy⟩
    refine ⟨w, ?_, by rw [hy]⟩
    refine ⟨by rw [hw]; exact Nat.mod_lt _ (by norm_num [q]), ?_⟩
    simp only [nth, hi, dif_pos]
    rw [hw, hn, ZMod.natCast_mod]
  · simp [extension.settle_loop.body, e]

@[step] theorem gather_spec [Ext] {sum : Array U64 16#usize} {n : Fin 16 → ℕ} {s : U32} {a : Array U32 16#usize}
    (h : Sums sum n) (hs : s.val < q) (ha : ∀ k < 16, (a.val[k]!).val < q) (hb : ∀ k, n k + (q - 1) ^ 2 < 2 ^ 64) :
    extension.gather sum s a ⦃ r => Sums r fun k => n k + s.val * (a.val[k.val]!).val ⦄ := by
  unfold extension.gather extension.gather_loop
  refine spec_mono (fill_loop _ (fun j v => (v.val : ℕ) = n ⟨j % 16, Nat.mod_lt _ (by norm_num)⟩ + s.val * (a.val[j]!).val)
    _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e hw hx
    have hi' : i.val < 16 := by simpa using hi
    simp only [extension.gather_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    have hu' : u.val = n ⟨i.val, hi'⟩ := by
      have := hx i.val (Or.inr le_rfl)
      rw [← getElem!_pos x.val i.val (by simpa using hi'), this] at hu
      rw [hu]; exact h ⟨i.val, hi'⟩
    simp only [lift, bind_tc_ok]
    step as ⟨w, hw'⟩
    rw [← getElem!_pos a.val i.val (by simpa using hi')] at hw'
    have sq : s.val * (a.val[i.val]!).val ≤ (q - 1) ^ 2 := by
      have := ha i.val hi'; rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    step as ⟨y', hy⟩
    refine ⟨_, ?_, by rw [hy]⟩
    have hq : q < 2 ^ 32 := by norm_num [q]
    have hs64 : s.val < 2 ^ 64 := by omega
    have ha64 : (a.val[i.val]!).val < 2 ^ 64 := by have := ha i.val hi'; omega
    have hsum : n ⟨i.val, hi'⟩ + s.val * (a.val[i.val]!).val < 2 ^ 64 := by have := hb ⟨i.val, hi'⟩; omega
    have hprod : s.val * (a.val[i.val]!).val < 2 ^ 64 := by omega
    simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, UScalar.cast_val_eq, hu', hw',
      UScalar.size, UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt hs64, Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt hsum]
    simp [Nat.mod_eq_of_lt hi']
  · intro it it' x e
    simp [extension.gather_loop.body, e]
  · rintro r ⟨h1, -⟩ k
    have := h1 k.val (Nat.zero_le _) (by simpa using k.isLt)
    rw [this]; simp [Nat.mod_eq_of_lt k.isLt]

/-! ## Products -/
/-- The sum of the products `A i * B j` with `i + j = k`, for `i, j < 16`. -/
def conv (A B : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 16, if i + j = k then A i * B j else 0
/-- The same over the pairs before `(i₀, j₀)` in the order of the loops. -/
def convTo (A B : ℕ → ℕ) (i₀ j₀ k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 16, if (i < i₀ ∨ i = i₀ ∧ j < j₀) ∧ i + j = k then A i * B j else 0

theorem inner_sum {M : Type} [AddCommMonoid M] (f : ℕ → M) (i k : ℕ) :
    ∑ j ∈ Finset.range 16, (if i + j = k then f j else 0) = if i ≤ k ∧ k - i < 16 then f (k - i) else 0 := by
  have : ∀ j ∈ Finset.range 16, (if i + j = k then f j else 0) = if k - i = j then (if i ≤ k then f j else 0) else 0 := by
    intro j _; by_cases h1 : i + j = k
    · rw [if_pos h1, if_pos (by omega), if_pos (by omega)]
    · rw [if_neg h1]; split_ifs <;> first | rfl | omega
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  by_cases h : k - i < 16 <;> by_cases h' : i ≤ k <;> simp [h, h']

theorem convTo_zero (A B : ℕ → ℕ) (k : ℕ) : convTo A B 0 0 k = 0 := by
  simp [convTo]
theorem convTo_sixteen (A B : ℕ → ℕ) (i k : ℕ) : convTo A B i 16 k = convTo A B (i + 1) 0 k := by
  unfold convTo
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
  have := Finset.mem_range.1 hb
  congr 1; apply propext; omega
theorem convTo_all (A B : ℕ → ℕ) (k : ℕ) : convTo A B 16 0 k = conv A B k := by
  unfold convTo conv
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => ?_
  have := Finset.mem_range.1 ha
  congr 1; apply propext; omega
theorem convTo_succ (A B : ℕ → ℕ) (i j k : ℕ) (hi : i < 16) (hj : j < 16) :
    convTo A B i (j + 1) k = convTo A B i j k + if i + j = k then A i * B j else 0 := by
  unfold convTo
  have e : ∀ a ∈ Finset.range 16, ∀ b ∈ Finset.range 16,
      (if (a < i ∨ a = i ∧ b < j + 1) ∧ a + b = k then A a * B b else 0) =
      (if (a < i ∨ a = i ∧ b < j) ∧ a + b = k then A a * B b else 0) + (if b = j then (if a = i then (if i + j = k then A i * B j else 0) else 0) else 0) := by
    intro a _ b _
    by_cases h1 : a = i
    · subst h1
      by_cases h2 : b = j
      · subst h2
        rw [if_pos rfl, if_pos rfl]
        by_cases h3 : a + b = k
        · rw [if_pos ⟨Or.inr ⟨rfl, by omega⟩, h3⟩, if_neg (by omega), if_pos h3, zero_add]
        · rw [if_neg (by tauto), if_neg (by tauto), if_neg h3, add_zero]
      · rw [if_neg h2, add_zero]; exact if_congr (by constructor <;> intro h <;> omega) rfl rfl
    · rw [if_neg h1, ite_self, add_zero]; exact if_congr (by constructor <;> intro h <;> omega) rfl rfl
  have h2 : ∑ a ∈ Finset.range 16, ∑ b ∈ Finset.range 16,
      (if b = j then (if a = i then (if i + j = k then A i * B j else 0) else 0) else 0) = if i + j = k then A i * B j else 0 := by
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_ite_eq' (Finset.range 16) j fun _ => _]
    simp only [Finset.mem_range, hj, if_true]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range, hi, if_true]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (e a ha), Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib,
    Finset.sum_add_distrib, h2]
theorem convTo_le (A B : ℕ → ℕ) (i j k : ℕ) : convTo A B i j k ≤ conv A B k := by
  unfold convTo conv
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | exact Nat.zero_le _ | exact absurd h1.2 h2
theorem conv_le (A B : ℕ → ℕ) (hA : ∀ i < 16, A i < q) (hB : ∀ j < 16, B j < q) (k : ℕ) :
    conv A B k ≤ 16 * (q - 1) ^ 2 := by
  unfold conv
  have : ∀ i ∈ Finset.range 16, (∑ j ∈ Finset.range 16, if i + j = k then A i * B j else 0) ≤ (q - 1) ^ 2 := by
    intro i hi
    rw [inner_sum (fun j => A i * B j)]
    split_ifs with h
    · have := Finset.mem_range.1 hi
      rw [pow_two]; exact Nat.mul_le_mul (by have := hA i this; omega) (by have := hB (k - i) h.2; omega)
    · exact Nat.zero_le _
  calc _ ≤ ∑ _i ∈ Finset.range 16, (q - 1) ^ 2 := Finset.sum_le_sum this
    _ = 16 * (q - 1) ^ 2 := by simp
/-- The two halves of the wide product give the product in the field of challenges. -/
theorem conv_mul (A B : ℕ → ℕ) (x y : Ext Fq) (hx : ∀ i : Fin 16, (A i : Fq) = x i) (hy : ∀ j : Fin 16, (B j : Fq) = y j)
    (k : Fin 16) : ((conv A B k.val : ℕ) : Fq) + 10 * ((conv A B (k.val + 16) : ℕ) : Fq) = x.mul y k := by
  have key : ∀ kk, ((conv A B kk : ℕ) : Fq) =
      ∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 16, if i + j = kk then (A i : Fq) * B j else 0 := by
    intro kk; unfold conv; push_cast; rfl
  rw [key, key, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_range]
  unfold Ext.mul
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum (M := Fq) (fun j => (A i : Fq) * B j), inner_sum (M := Fq) (fun j => (A i : Fq) * B j)]
  have hi := i.isLt; have hk := k.isLt
  have hsub : ((k - i : Fin 16) : ℕ) = if i.val ≤ k.val then k.val - i.val else k.val + 16 - i.val := by
    rw [Fin.sub_def]; split_ifs with h <;> simp <;> omega
  by_cases h : i.val ≤ k.val
  · have h' : i ≤ k := h
    rw [if_pos ⟨h, by omega⟩, if_neg (by omega), if_pos h', one_mul, mul_zero, add_zero, hx i]
    congr 1
    rw [← hy]; congr 1; rw [hsub, if_pos h]
  · have h' : ¬ i ≤ k := h
    rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_neg h', zero_add, hx i]
    rw [← hy (k - i), hsub, if_neg h]

/-- The wide array holds the sums over the pairs before `(i, j)`. -/
def WideAt (A B : ℕ → ℕ) (i j : ℕ) (w : Array U64 32#usize) : Prop := ∀ k < 32, (w.val[k]!).val = convTo A B i j k

theorem times_row [Ext] {a b : Array U32 16#usize} (ha : ∀ i < 16, (a.val[i]!).val < q) (hb : ∀ j < 16, (b.val[j]!).val < q)
    (i : Usize) (hi' : i.val < 16) (w : Array U64 32#usize)
    (hw : WideAt (fun i => (a.val[i]!).val) (fun j => (b.val[j]!).val) i.val 0 w) :
    extension.times_loop0_loop0 { start := 0#usize, «end» := 16#usize } a b w i ⦃ w' =>
      WideAt (fun i => (a.val[i]!).val) (fun j => (b.val[j]!).val) i.val 16 w' ⦄ := by
  unfold extension.times_loop0_loop0
  set A : ℕ → ℕ := fun i => (a.val[i]!).val
  set B : ℕ → ℕ := fun j => (b.val[j]!).val
  refine index_loop _ (fun j w => WideAt A B i.val j w) (fun w => WideAt A B i.val 16 w) _ _ _ (by simp) hw ?_ ?_
  · rintro j it2 it2' w2 hj e2 hw2
    have hj' : j.val < 16 := by simpa using hj
    simp only [extension.times_loop0_loop0.body, e2, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨u, hu⟩
    step as ⟨c1, hc1⟩
    simp only [lift, bind_tc_ok]
    step as ⟨c2, hc2⟩
    step as ⟨p2, hp2⟩
    step as ⟨w3, hw3⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    have hpv : p.val = i.val + j.val := by scalar_tac
    have hp2v : p2.val = i.val + j.val := by scalar_tac
    rw [hw3, Mldsa.set_get w2 p2 _ k (by scalar_tac)]
    have e3 : c1 = a.val[i.val]! := by rw [hc1, getElem!_pos a.val i.val (by simpa using hi')]
    have e4 : c2 = b.val[j.val]! := by rw [hc2, getElem!_pos b.val j.val (by simpa using hj')]
    have eu : u.val = convTo A B i.val j.val (i.val + j.val) := by
      rw [hu, ← getElem!_pos w2.val p.val (by scalar_tac), hpv]; exact hw2 _ (by omega)
    by_cases c : k = i.val + j.val
    · subst c
      rw [if_pos hp2v.symm, convTo_succ A B _ _ _ hi' hj', if_pos rfl, ← eu]
      have hq2 : (q - 1) ^ 2 < 2 ^ 47 := by norm_num [q]
      have hc1' : c1.val < q := by rw [e3]; exact ha _ hi'
      have hc2' : c2.val < q := by rw [e4]; exact hb _ hj'
      have hu' : u.val ≤ 16 * (q - 1) ^ 2 :=
        eu ▸ (convTo_le A B i.val j.val (i.val + j.val)).trans (conv_le A B ha hb _)
      have hprod : c1.val * c2.val ≤ (q - 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, UScalar.cast_val_eq, UScalar.size,
        UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (show c1.val < 2 ^ 64 by norm_num [q] at hc1'; omega),
        Nat.mod_eq_of_lt (show c2.val < 2 ^ 64 by norm_num [q] at hc2'; omega),
        Nat.mod_eq_of_lt (show c1.val * c2.val < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show u.val + c1.val * c2.val < 2 ^ 64 by omega)]
      rw [e3, e4]
    · rw [if_neg (by rw [hp2v]; exact c), hw2 k hk, convTo_succ A B _ _ _ hi' hj', if_neg (Ne.symm c), add_zero]
  · rintro it2 it2' w2 e2 hw2
    simp only [extension.times_loop0_loop0.body, e2, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hw2⟩

theorem times_wide [Ext] {a b : Array U32 16#usize} (ha : ∀ i < 16, (a.val[i]!).val < q) (hb : ∀ j < 16, (b.val[j]!).val < q) :
    extension.times_loop0 { start := 0#usize, «end» := 16#usize } a b (Array.repeat 32#usize 0#u64) ⦃ w =>
      WideAt (fun i => (a.val[i]!).val) (fun j => (b.val[j]!).val) 16 0 w ⦄ := by
  unfold extension.times_loop0
  set A : ℕ → ℕ := fun i => (a.val[i]!).val
  set B : ℕ → ℕ := fun j => (b.val[j]!).val
  have w0 : WideAt A B 0 0 (Array.repeat 32#usize 0#u64) := by
    intro k hk
    rw [convTo_zero, getElem!_pos _ _ (by rw [Array.repeat_val, List.length_replicate]; simpa using hk)]
    simp only [Array.repeat_val, List.getElem_replicate]; rfl
  refine index_loop _ (fun i w => WideAt A B i 0 w) (fun w => WideAt A B 16 0 w) _ _ _ (by simp) w0 ?_ ?_
  · rintro i it it' w hi e hw
    simp only [extension.times_loop0.body, e, bind_tc_ok]
    have hi' : i.val < 16 := by simpa using hi
    exact spec_bind (times_row ha hb i hi' w hw) fun w' hw' =>
      (spec_ok _).2 ⟨_, rfl, fun k hk => (hw' k hk).trans (convTo_sixteen A B i.val k)⟩
  · rintro it it' w e hw
    simp only [extension.times_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hw⟩

theorem times_fold [Ext] {a b : Array U32 16#usize} {x y : Ext Fq} (ha : ExtIs a x) (hb : ExtIs b y) (w : Array U64 32#usize)
    (hw : WideAt (fun i => (a.val[i]!).val) (fun j => (b.val[j]!).val) 16 0 w) :
    extension.times_loop1 { start := 0#usize, «end» := 16#usize } w extension.ZERO ⦃ r => ExtIs r (x.mul y) ⦄ := by
  unfold extension.times_loop1
  set A : ℕ → ℕ := fun i => (a.val[i]!).val
  set B : ℕ → ℕ := fun j => (b.val[j]!).val
  have hA : ∀ i < 16, A i < q := fun i hi => ha.lt i hi
  have hB : ∀ j < 16, B j < q := fun j hj => hb.lt j hj
  have hconv : ∀ k < 32, (w.val[k]!).val = conv A B k := fun k hk => (hw k hk).trans (convTo_all A B k)
  refine ext_map (fun i it it' z hi e => ?_) (fun it it' z e => ?_)
  · simp only [extension.times_loop1.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨p, hp⟩
    step as ⟨u2, hu2⟩
    have eu : u.val = conv A B i.val := by
      rw [hu, ← getElem!_pos w.val i.val (by simpa using (show i.val < 32 by omega))]; exact hconv _ (by omega)
    have hpv : p.val = i.val + 16 := by scalar_tac
    have eu2 : u2.val = conv A B (i.val + 16) := by
      rw [hu2, ← getElem!_pos w.val p.val (by simpa using (show p.val < 32 by omega)), hpv]; exact hconv _ (by omega)
    have b1 := conv_le A B hA hB i.val; have b2 := conv_le A B hA hB (i.val + 16)
    have hq2 : (q - 1) ^ 2 < 2 ^ 47 := by norm_num [q]
    have hq : q < 2 ^ 24 := by norm_num [q]
    refine spec_bind (Mldsa.reduce_spec u2 (by omega)) fun r4 hr4 => ?_
    simp only [lift, bind_tc_ok]
    have hr4' : r4.val < q := by rw [hr4]; exact Nat.mod_lt _ (by norm_num [q])
    have e7 : (core.num.U64.wrapping_add u (core.num.U64.wrapping_mul 10#u64 (UScalar.cast UScalarTy.U64 r4))).val =
        u.val + 10 * r4.val := by
      simp only [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, UScalar.cast_val_eq, UScalar.size,
        UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (show r4.val < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show (10#u64).val * r4.val < 2 ^ 64 by simp; omega),
        Nat.mod_eq_of_lt (show u.val + (10#u64).val * r4.val < 2 ^ 64 by simp; omega)]
      simp
    refine spec_bind (Mldsa.reduce_spec _ (by rw [e7]; omega)) fun r8 hr8 => ?_
    step as ⟨y', hy⟩
    refine ⟨r8, ⟨by rw [hr8]; exact Nat.mod_lt _ (by norm_num [q]), ?_⟩, by rw [hy]⟩
    rw [hr8, e7, eu, hr4, eu2]
    simp only [_root_.Gyre.Circuit.nth, dif_pos hi]
    rw [← conv_mul A B x y (fun k => (ha.at k).2) (fun k => (hb.at k).2) ⟨i.val, hi⟩]
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_ofNat]
  · simp only [extension.times_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

@[step] theorem times_spec [Ext] {a b : Array U32 16#usize} {x y : Ext Fq} (ha : ExtIs a x) (hb : ExtIs b y) :
    extension.times a b ⦃ r => ExtIs r (x.mul y) ⦄ := by
  unfold extension.times
  exact spec_bind (times_wide (fun i hi => ha.lt i hi) (fun j hj => hb.lt j hj)) fun w hw => times_fold ha hb w hw
end Refine.Gyre
