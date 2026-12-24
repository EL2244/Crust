import Refine.GraupelKeygen.Proof.Program.Defs
import Refine.GraupelKeygen.Proof.Program.MatricesAlgebra
/-! # Powers, products and remainders in src/slots.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout graupel_keygen
open Polynomial (X C cyclotomic monomial)
open Refine.MoulinUnaided.Prog.Pl (push_is add_is mul_is sub_is rem_is array_at)

/-- The rows v hold the m by n numbers f. -/
def Grid (v : List (alloc.vec.Vec U64)) (m n : ℕ) (f : ℕ → ℕ → Fp) : Prop := v.length = m ∧ ∀ i < m, Fps v[i]!.val n (f i)
theorem Grid.congr {v m n f g} (h : Grid v m n f) (e : ∀ i < m, ∀ j < n, f i j = g i j) : Grid v m n g :=
  ⟨h.1, fun i hi => (h.2 i hi).congr (e i hi)⟩
theorem Grid.mat {v} {m n : ℕ} {f} {M : Matrix (Fin m) (Fin n) Fp} (h : Grid v m n f) (e : ∀ (i : Fin m) (j : Fin n), f i j = M i j) :
    Mat v M := h.congr fun i hi j hj => by rw [entry, dif_pos ⟨hi, hj⟩]; exact e ⟨i, hi⟩ ⟨j, hj⟩
theorem Grid.set {v m n f} (h : Grid v m n f) {i j : ℕ} (hi : i < m) (hj : j < n) {a y} (ha : Word a y) {w : alloc.vec.Vec U64}
    (hw : w.val = v[i]!.val.set j a) : Grid (v.set i w) m n fun i' j' => if i' = i ∧ j' = j then y else f i' j' := by
  refine ⟨by simp [h.1], fun k hk => ?_⟩
  rw [get_set]
  by_cases e : i = k
  · subst e
    rw [if_pos ⟨rfl, h.1 ▸ hi⟩, hw]
    exact ((h.2 i hi).set hj ha).congr fun t _ => by by_cases c : t = j <;> simp [c, Function.update]
  · rw [if_neg fun c => e c.1]
    exact (h.2 k hk).congr fun t _ => (if_neg fun c => e c.1.symm).symm
/-- A loop over 0..n that pushes one value a turn. -/
theorem pushes {α : Type} [Inhabited α] (Q : ℕ → α → Prop) {n : ℕ}
    (body : Span × alloc.vec.Vec α → Result (ControlFlow (Span × alloc.vec.Vec α) (alloc.vec.Vec α))) {b : Usize} (hb : b.val = n)
    {s : alloc.vec.Vec α} (h0 : s.val = [])
    (hs : ∀ (i : Usize) it it' s, i.val < n → nextOf it = ok (some i, it') → s.val.length = i.val →
      body (it, s) ⦃ t => ∃ s' a, t = cont (it', s') ∧ s'.val = s.val ++ [a] ∧ Q i.val a ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (done s)) :
    loop body (⟨0#usize, b⟩, s) ⦃ v => v.val.length = n ∧ ∀ k < n, Q k v.val[k]! ⦄ :=
  spec_mono (push_loop (fun a (x : ℕ) => Q x a) (·.val) (fun i : Fin n => i.val) body hb h0 hs hd) fun _ h =>
    ⟨h.1, fun k hk => h.2 ⟨k, hk⟩ hk⟩
theorem parts_val : slots.PARTS.val = 4 := by unfold slots.PARTS; rfl
theorem points_val : slots.POINTS.val = 119 := by unfold slots.POINTS; rfl
theorem units_val : slots.UNITS.val = 60 := by unfold slots.UNITS; rfl
theorem cast64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  have := x.hBounds
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (this.trans_le (Nat.pow_le_pow_right (by norm_num) ?_))
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]

variable [Ext]
theorem root_spec {n : U64} (hn : 0 < n.val) : slots.root n ⦃ r => Word r (rootOf n.val) ⦄ := by
  have hP : moulin_core.field.P ⦃ r => r.val = 16476570255361 ⦄ := by
    unfold moulin_core.field.P moulin_core.field.Q
    simp only [Std.lift, bind_tc_ok]
    step*
  unfold slots.root
  refine spec_bind (fp_from_i64 _) fun g hg => spec_bind hP fun p hp => ?_
  have g7 : Word g (7 : Fp) := by
    have : slots.GENERATOR.val = 7 := by unfold slots.GENERATOR; rfl
    rw [this] at hg; exact_mod_cast hg
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine spec_mono (fp_pow g7 b) fun r hr => ?_
  rw [rootOf, show (Moulin.P - 1) / n.val = b.val by rw [hb, ha, hp]]; exact hr
theorem fifth_spec {w : U64} {x : Fp} (hw : Word w x) :
    slots.fifth_roots w ⦃ v => Grid v.val 4 4 fun r a => x ^ (2 ^ (r + a) % 5) ⦄ := by
  unfold slots.fifth_roots slots.fifth_roots_loop0
  refine pushes (fun r (row : alloc.vec.Vec U64) => Fps row.val 4 fun a => x ^ (2 ^ (r + a) % 5)) _ parts_val rfl
    (fun r it it' s hr e l => ?_) fun it it' s e => ?_
  · simp only [slots.fifth_roots_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, slots.fifth_roots_loop0_loop0]
    refine spec_bind (pushes (fun a (y : U64) => Word y (x ^ (2 ^ (r.val + a) % 5))) _ parts_val rfl
      (fun a it it' s ha e l => ?_) fun it it' s e => ?_) fun row h => ?_
    · simp only [slots.fifth_roots_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      step as ⟨k, hk⟩
      refine spec_bind (fp_pow hw k) fun y hy => spec_bind (push_is _ _ (by omega)) fun s' h' => spec.ret ⟨s', y, rfl, h', ?_⟩
      have : k.val = 2 ^ (r.val + a.val) % 5 := by
        have : 2 ^ (r.val + a.val) < 2 ^ 7 := Nat.pow_lt_pow_right (by norm_num) (by omega)
        rw [hk, hj, hi, Nat.one_shiftLeft, Nat.mod_eq_of_lt (a := 2 ^ _) (b := U64.size) (by simp [U64.size, U64.numBits]; omega)]
      exact this ▸ hy
    · simp only [slots.fifth_roots_loop0_loop0.body, e, bind_tc_ok]; rfl
    · exact spec_bind (push_is _ _ (by omega)) fun s' h' => spec.ret ⟨s', row, rfl, h', h⟩
  · simp only [slots.fifth_roots_loop0.body, e, bind_tc_ok]; rfl
theorem vandermonde_spec {w : U64} {x : Fp} (hw : Word w x) {d : Usize} {n : ℕ} (hd : d.val = n) (hn : n ≤ 119) :
    slots.vandermonde w d ⦃ v => Grid v.val 119 n fun k t => (x ^ k) ^ t ⦄ := by
  unfold slots.vandermonde slots.vandermonde_loop0
  refine pushes (fun k (row : alloc.vec.Vec U64) => Fps row.val n fun t => (x ^ k) ^ t) _ points_val rfl
    (fun k it it' s hr e l => ?_) fun it it' s e => ?_
  · simp only [slots.vandermonde_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, slots.vandermonde_loop0_loop0, Std.lift]
    refine spec_bind (fp_pow hw _) fun z hz => ?_
    rw [cast64] at hz
    refine spec_bind (pushes (fun t (y : U64) => Word y ((x ^ k.val) ^ t)) _ hd rfl
      (fun a it it' s ha e l => ?_) fun it it' s e => ?_) fun row h => ?_
    · simp only [slots.vandermonde_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      refine spec_bind (fp_pow hz _) fun y hy => spec_bind (push_is _ _ (by omega)) fun s' h' => spec.ret ⟨s', y, rfl, h', ?_⟩
      rwa [cast64] at hy
    · simp only [slots.vandermonde_loop0_loop0.body, e, bind_tc_ok]; rfl
    · exact spec_bind (push_is _ _ (by omega)) fun s' h' => spec.ret ⟨s', row, rfl, h', h⟩
  · simp only [slots.vandermonde_loop0.body, e, bind_tc_ok]; rfl
section
variable {a b : Slice (alloc.vec.Vec U64)} {m k n : ℕ} {f g : ℕ → ℕ → Fp} (ha : Grid a.val m k f) (hb : Grid b.val k n g)
include ha hb
theorem entry_spec {i j : Usize} (hi : i.val < m) (hj : j.val < n) :
    slots.entry a b i j ⦃ y => Word y (∑ l ∈ range k, f i l * g l j) ⦄ := by
  unfold slots.entry slots.entry_loop
  have len : b.len.val = k := by simpa using hb.1
  refine index_loop _ (fun t (y : U64) => Word y (∑ l ∈ range t, f i l * g l j)) _ _ _ _ (by simp) (by simpa using fp_zero)
    (fun l it it' s hl e h => ?_) fun it it' s e h => ?_
  · rw [len] at hl
    simp only [slots.entry_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (slice_read a (ha.1 ▸ hi)) ?_
    rintro _ rfl
    refine spec_bind (vec_read _ ((ha.2 i hi).1 ▸ hl)) ?_
    rintro _ rfl
    refine spec_bind (slice_read b (hb.1 ▸ hl)) ?_
    rintro _ rfl
    refine spec_bind (vec_read _ ((hb.2 l hl).1 ▸ hj)) ?_
    rintro _ rfl
    refine spec_bind (fp_mul ((ha.2 i hi).2 l hl) ((hb.2 l hl).2 j hj)) fun y hy => spec_bind (fp_add h hy) fun z hz => ?_
    exact spec.ret ⟨z, rfl, by rwa [sum_range_succ]⟩
  · simp only [slots.entry_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨s, rfl, len ▸ h⟩
theorem product_grid (hk : 0 < k) (small : m ≤ 119 ∧ n ≤ 119) :
    slots.product a b ⦃ v => Grid v.val m n fun i j => ∑ l ∈ range k, f i l * g l j ⦄ := by
  unfold slots.product slots.product_loop0
  refine pushes (fun i (row : alloc.vec.Vec U64) => Fps row.val n fun j => ∑ l ∈ range k, f i l * g l j) _
    (by simpa using ha.1) rfl (fun i it it' s hi e l => ?_) fun it it' s e => ?_
  · simp only [slots.product_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, slots.product_loop0_loop0]
    refine spec_bind (slice_read b (i := 0#usize) (hb.1 ▸ hk)) ?_
    rintro _ rfl
    refine spec_bind (slice_read b (i := 0#usize) (hb.1 ▸ hk)) ?_
    rintro _ rfl
    refine spec_bind (pushes (fun j (y : U64) => Word y (∑ l ∈ range k, f i l * g l j)) _
      (by simpa using (hb.2 0 hk).1) rfl (fun j it it' s hj e l => ?_) fun it it' s e => ?_) fun row h => ?_
    · simp only [slots.product_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec_bind (entry_spec ha hb hi hj) fun y hy => spec_bind (push_is _ _ (by omega)) fun s' h' => spec.ret ⟨s', y, rfl, h', hy⟩
    · simp only [slots.product_loop0_loop0.body, e, bind_tc_ok]; rfl
    · exact spec_bind (push_is _ _ (by omega)) fun s' h' => spec.ret ⟨s', row, rfl, h', h⟩
  · simp only [slots.product_loop0.body, e, bind_tc_ok]; rfl
end
theorem product_spec {a b : Slice (alloc.vec.Vec U64)} {m k n : ℕ} {A : Matrix (Fin m) (Fin k) Fp} {B : Matrix (Fin k) (Fin n) Fp}
    (ha : Mat a.val A) (hb : Mat b.val B) (hk : 0 < k) (small : m ≤ 119 ∧ n ≤ 119) : slots.product a b ⦃ v => Mat v.val (A * B) ⦄ :=
  spec_mono (product_grid ha hb hk small) fun v h => h.mat fun i j => by
    rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range (fun l => entry A i l * entry B l j)]
    exact sum_congr rfl fun l _ => by rw [entry, entry, dif_pos ⟨i.2, l.2⟩, dif_pos ⟨l.2, j.2⟩]
theorem exponent_spec {j : Usize} (hj : j.val < 60) : slots.unit_exponent j ⦃ e => e.val = exponent j.val ⦄ := by
  have three : ∀ t < 6, slots.THREES.val[t]!.val = 3 ^ t := by unfold slots.THREES; decide
  unfold slots.unit_exponent
  step as ⟨a, ha⟩
  refine spec_bind (array_at _ (by simp; omega)) ?_
  rintro _ rfl
  have h3 := three a.val (by omega)
  have l3 : 3 ^ a.val ≤ 3 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine spec_bind (mul_is (n := 11 * 3 ^ a.val) (by rw [h3]; rfl) (by omega)) fun b hb => ?_
  step as ⟨c, hc⟩
  have l2 : 2 ^ c.val ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
  step as ⟨d, hd⟩
  · rcases System.Platform.numBits_eq with h | h <;> omega
  have hd : d.val = 2 ^ c.val := by
    rw [hd, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h] <;> omega
  refine spec_bind (mul_is (n := 7 * 2 ^ c.val) (by rw [hd]; rfl) (by omega)) fun e he => ?_
  refine spec_bind (add_is (n := 11 * 3 ^ a.val + 7 * 2 ^ c.val) (by rw [hb, he]) (by omega)) fun f hf => ?_
  refine spec_mono (rem_is (d := 77) rfl (by norm_num)) fun g hg => ?_
  rw [hg, hf, exponent, ha, hc]
end Refine.GraupelKeygen.Program
