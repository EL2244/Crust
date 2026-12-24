import Refine.GraupelKeygen.Proof.ProjectionBase
/-! # src/projection.rs: the matrix and its transpose -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
omit X
open Proj
namespace Proj
/-- The code of row k at column i, and the byte of four rows. -/
def code (row : ℕ → Stream) (k i : ℕ) : ℕ := (row k (i / 4)).val / 4 ^ (i % 4) % 4
def upto4 (c : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, c k * 4 ^ k
theorem upto4_lt {c : ℕ → ℕ} (h : ∀ k, c k < 4) : ∀ n, upto4 c n < 4 ^ n
  | 0 => by simp [upto4]
  | n + 1 => by
    have := upto4_lt h n
    have := Nat.mul_le_mul_right (4 ^ n) (show c n ≤ 3 by have := h n; omega)
    rw [upto4, Finset.sum_range_succ, pow_succ]; unfold upto4 at *; omega
theorem upto4_digit {c : ℕ → ℕ} (h : ∀ k, c k < 4) {k} (hk : k < 4) : upto4 c 4 / 4 ^ k % 4 = c k := by
  have := h 0; have := h 1; have := h 2; have := h 3
  simp only [upto4, Finset.sum_range_succ, Finset.sum_range_zero]
  interval_cases k <;> omega
theorem code_lt (row k i) : code row k i < 4 := Nat.mod_lt _ (by norm_num)
theorem columns_iff (l : List U8) (row : ℕ → Stream) : nats l = ((List.range 128).flatMap fun a =>
    upTo 61440 fun i => ∑ k ∈ Finset.range 4, (row (4 * a + k) (i / 4)).val / 4 ^ (i % 4) % 4 * 4 ^ k) ↔
    nats l = upTo (128 * 61440) fun t => upto4 (fun k => code row (4 * (t / 61440) + k) (t % 61440)) 4 := by
  rw [flat_upTo]; rfl
/-- The signed sum of four values under a code. -/
def four (b : ℕ → ℕ) (a c n : ℕ) : ℤ := ∑ k ∈ Finset.range n, hter (c / 4 ^ k) * b (4 * a + k)
theorem four_bound {b : ℕ → ℕ} (small : ∀ k < 512, b k < 2 ^ 44) {a} (ha : a < 128) (c) {n} (hn : n ≤ 4) : |four b a c n| ≤ n * 2 ^ 44 :=
  sum_bound fun k hk => by
    have := small (4 * a + k) (by omega)
    rw [abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (tern_abs _)).trans (by omega)
theorem sums_spec (beta : Slice U64) (b : ℕ → ℕ) (hb : nats beta.val = upTo 512 b) (small : ∀ k < 512, b k < 2 ^ 44) (a : Usize) (ha : a.val < 128) :
    projection.Projection.transposed_loop0_loop0 ⟨0#usize, 256#usize⟩ beta a (Array.repeat 256#usize 0#i64) ⦃ s =>
      ints s.val = upTo 256 fun c => four b a.val c 4 ⦄ := by
  have l1 := len hb
  have := usize_big
  unfold projection.Projection.transposed_loop0_loop0
  refine index_loop _ (fun c (s : Array I64 256#usize) => ints s.val = upTo 256 fun j => if j < c then four b a.val j 4 else 0) _ _ _ _
    (by simp) (by rw [Array.repeat_val, ints, replicate]; rfl) ?_ ?_
  · intro c it it' s hc en hs
    have hc : c.val < 256 := hc
    unfold projection.Projection.transposed_loop0_loop0.body
    simp only [en, bind_tc_ok]
    refine spec_bind (Pₘ := fun s : Array I64 256#usize => ints s.val = upTo 256 fun j => if j < c + 1 then four b a.val j 4 else 0) ?_
      fun s' hs' => (spec_ok _).2 ⟨_, rfl, hs'⟩
    unfold projection.Projection.transposed_loop0_loop0_loop0
    refine index_loop _ (fun k (s : Array I64 256#usize) => ints s.val = upTo 256 fun j =>
      if j < c then four b a.val j 4 else if j = c then four b a.val j k else 0) _ _ _ _ (by simp)
      (hs.trans (upTo_congr fun j _ => by simp [four])) ?_ ?_
    · intro k it it' s hk en hs
      have hk : k.val < 4 := hk
      unfold projection.Projection.transposed_loop0_loop0_loop0.body
      simp only [en, bind_tc_ok, Std.lift]
      step as ⟨i, hi⟩
      have : i.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
      step as ⟨i1, hi1⟩
      step with entry_spec as ⟨i3, hi3⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      have e7 : i7.val = b (4 * a + k) := by rw [hi7, ← hi5, ← hi6]; exact get hb _
      have s7 := small (4 * a + k) (by omega)
      have e8 : (UScalar.hcast .I64 i7).val = b (4 * a + k) := by
        rw [UScalar.hcast_val_eq, e7]; exact bmod_small (k := 63) (by rw [Nat.abs_cast]; omega)
      have e4 : (IScalar.cast .I64 i3).val = hter (c / 4 ^ k.val) := by
        rw [wide _ (by decide), hi3, UScalar.cast_val_eq, hi1, hi, Nat.shiftRight_eq_div_pow, pow_mul]
        exact tern_congr (by simp only [UScalarTy.numBits, show 2 ^ 2 = 4 from rfl]; omega)
      have b1 := abs_le.1 (four_bound small ha c (n := k) (by omega))
      have b2 := abs_le.1 (four_bound small ha c (n := k + 1) (by omega))
      have e : four b a c (k + 1) = four b a c k + (IScalar.cast .I64 i3).val * (UScalar.hcast .I64 i7).val := by
        rw [e4, e8, four, Finset.sum_range_succ]; rfl
      push_cast at b2
      have : (k.val : ℤ) < 4 := by omega
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      have e10 : i10.val = four b a c k := by rw [hi10]; exact (get hs _).trans (by simp)
      step as ⟨i11, hi11⟩
      step as ⟨s', hs'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hs', Array.set_val_eq]
      exact put hs _ _ (by simp [hi11, e10, hi9, e]) fun j _ ne => by simp [ne]
    · intro it it' s en hs
      unfold projection.Projection.transposed_loop0_loop0_loop0.body
      simp only [en, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, hs.trans (upTo_congr fun j _ => ?_)⟩
      split_ifs <;> first | rfl | omega
  · intro it it' s en hs
    unfold projection.Projection.transposed_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs.trans (upTo_congr fun j hj => if_pos hj)⟩
end Proj

section
variable {m : projection.Projection} {row : ℕ → Stream} (hm : MatrixIs m row)
include hm
theorem transposed_spec (beta : Slice U64) (n : Usize) (hn : n.val ≤ 61440) (b : ℕ → ℕ) (hb : nats beta.val = upTo 512 b)
    (small : ∀ k < 512, b k < 2 ^ 44) : projection.Projection.transposed m beta n ⦃ v =>
      ints v.val = upTo n.val fun i => ∑ k ∈ Finset.range 512, entryOf row k i * b k ⦄ := by
  have hc := (columns_iff _ _).1 hm.2
  have l1 := len hc
  have := usize_big
  have hM := main_val
  have hP := projection_val
  generalize hF : (fun (a i : ℕ) => ∑ k ∈ Finset.range (4 * a), entryOf row k i * (b k : ℤ)) = F
  have bF (a) (ha : a ≤ 128) (i) : |F a i| < 2 ^ 63 := by
    rw [← hF]
    refine (sum_bound (B := 2 ^ 44) fun k hk => (term_bound ..).trans ?_).trans_lt ?_
    · have := small k (by omega); rw [Nat.abs_cast]; omega
    · have : ((4 * a : ℕ) : ℤ) ≤ 512 := by exact_mod_cast (by omega)
      nlinarith
  unfold projection.Projection.transposed
  step as ⟨o, ho⟩
  step as ⟨q4, hq⟩
  rw [hP] at hq
  unfold projection.Projection.transposed_loop0
  refine index_loop _ (fun a (s : alloc.vec.Vec I64) => ints s.val = upTo n.val (F a)) _ _ _ _ (by simp)
    (by rw [ho, ints, replicate, ← hF]; simp) ?_ ?_
  · intro a it it' s ha en hs
    have ha : a.val < 128 := by omega
    unfold projection.Projection.transposed_loop0.body
    simp only [en, bind_tc_ok]
    refine spec_bind (sums_spec beta b hb small a ha) fun sums hsums => ?_
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [hM] at hi hi1
    step as ⟨y, hy⟩
    have ey : nats y.val = upTo n.val fun j => upto4 (fun k => code row (4 * a + k) j) 4 := by
      rw [hy, nats, part_of hc (by omega), show i2.val - i.val = n by omega]
      refine upTo_congr fun j hj => ?_
      rw [show (i.val + j) / 61440 = a by omega, show (i.val + j) % 61440 = j by omega]
    have l2 := len ey
    refine spec_bind (Pₘ := fun s : alloc.vec.Vec I64 => ints s.val = upTo n.val (F (a + 1))) ?_ fun s' hs' => (spec_ok _).2 ⟨_, rfl, hs'⟩
    unfold projection.Projection.transposed_loop0_loop1
    refine index_loop _ (fun k (s : alloc.vec.Vec I64) => ints s.val = upTo n.val fun j => if j < k then F (a + 1) j else F a j) _ _ _ _
      (by simp) (by simpa using hs) ?_ ?_
    · intro j it it' s hj en hs
      have l3 := len hs
      unfold projection.Projection.transposed_loop0_loop1.body
      simp only [en, bind_tc_ok, Std.lift]
      step as ⟨x, hx⟩
      step as ⟨c, hc'⟩
      have ec : (UScalar.cast .Usize c).val = c.val := by scalar_tac
      step as ⟨z, hz⟩
      step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq]
      refine put hs _ _ ?_ fun i _ ne => if_congr (by omega) rfl rfl
      have ex : x.val = F a j := by rw [hx]; exact (get hs _).trans (by simp)
      have ez : z.val = four b a c 4 := by rw [hz]; exact (get hsums _).trans (by rw [ec])
      have e : F (a + 1) j = F a j + four b a c 4 := by
        rw [← hF]
        simp only [Nat.mul_succ, Finset.sum_range_add, four]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [entryOf_eq, tern_congr (a := c / 4 ^ k) (b := (row (4 * a + k) (j / 4)).val / 4 ^ (j.val % 4))]
        rw [show c.val = _ from hc' ▸ get ey _, upto4_digit (fun _ => code_lt ..) (Finset.mem_range.1 hk)]; rfl
      rw [if_pos (by omega), core.num.I64.wrapping_add_val_eq, ex, ez, ← e]
      exact bmod_small (k := 63) (bF _ (by omega) _)
    · intro it it' s en hs
      unfold projection.Projection.transposed_loop0_loop1.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs.trans (upTo_congr fun j hj => if_pos hj)⟩
  · intro it it' s en hs
    unfold projection.Projection.transposed_loop0.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hs, ← hF, hq]
theorem transposed_wide_spec (beta : Slice moulin_core.field.F3) (n : ℕ) (c : Usize) (hc : c.val = n) (hn : n ≤ 61440) (b : Fin 512 → F)
    (hb : Elts beta.val b) : projection.Projection.transposed_wide m beta c ⦃ v =>
      Elts v.val fun i : Fin n => ∑ k : Fin 512, b k * MoulinUnaided.el (entryOf row k i) ⦄ := by
  subst hc
  have := usize_big
  have l0 := hb.length
  generalize hG : (fun (i l : ℕ) => (∑ k : Fin 512, coords (b k) (.ofNat 3 l) * (entryOf row k i : Fp)).val) = G
  unfold projection.Projection.transposed_wide
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun o ho => ?_
  unfold projection.Projection.transposed_wide_loop0
  refine index_loop _ (fun l (s : alloc.vec.Vec moulin_core.field.F3) => s.val.map (nats ·.val) = upTo c.val fun i =>
    upTo 3 fun j => if j < l then G i j else 0) _ _ _ _ (by simp) (by
      rw [ho.1, replicate]; refine upTo_congr fun _ _ => ?_
      unfold moulin_core.field.F3.ZERO moulin_core.field.Fp.ZERO; rfl) ?_ ?_
  · intro l it it' s hl en hs
    have hl : l.val < 3 := hl
    unfold projection.Projection.transposed_wide_loop0.body
    simp only [en, bind_tc_ok]
    refine spec_bind (Pₘ := fun v : alloc.vec.Vec U64 => nats v.val = upTo 512 fun k => (coords (b (.ofNat 512 k)) ⟨l, hl⟩).val) ?_ fun v hv => ?_
    · unfold projection.coordinate projection.coordinate_loop
      refine spec_mono (push_loop (·.val) (fun k => (coords (b (.ofNat 512 k)) ⟨l, hl⟩).val) _ _ _ rfl ?_
        fun it it' s en => by unfold projection.coordinate_loop.body; simp [en]) fun v hv => by
          rwa [show (Slice.len beta).val = 512 by simp [l0]] at hv
      intro k it it' s hk en hs
      have hk : k.val < 512 := by simpa [l0] using hk
      unfold projection.coordinate_loop.body
      simp only [en, bind_tc_ok, fp_value]
      refine spec_bind (hb.upto.slice_index hk) fun f hf => ?_
      refine spec_bind (hf.index hl) fun w hw => ?_
      step as ⟨o, ho⟩
      refine ⟨_, _, rfl, ho, hw.trans ?_⟩
      rw [show Fin.ofNat 512 k.val = ⟨k, hk⟩ from Fin.ext (Nat.mod_eq_of_lt hk)]
    refine spec_bind (transposed_spec hm _ c hn _ (by rw [deref_val]; exact hv) fun k _ => (ZMod.val_lt _).trans (by decide)) fun sums hsums => ?_
    have l1 := len hsums
    refine spec_bind (Pₘ := fun s : alloc.vec.Vec moulin_core.field.F3 => s.val.map (nats ·.val) = upTo c.val fun i =>
      upTo 3 fun j => if j < l + 1 then G i j else 0) ?_ fun s' hs' => (spec_ok _).2 ⟨_, rfl, hs'⟩
    unfold projection.Projection.transposed_wide_loop0_loop0
    refine index_loop _ (fun k (s : alloc.vec.Vec moulin_core.field.F3) => s.val.map (nats ·.val) = upTo c.val fun i =>
      upTo 3 fun j => if j < l ∨ j = l ∧ i < k then G i j else 0) _ _ _ _ (by simp) (by simpa using hs) ?_ ?_
    · intro i it it' s hi en hs
      have l2 := len hs
      unfold projection.Projection.transposed_wide_loop0_loop0.body
      simp only [en, bind_tc_ok]
      step as ⟨x, hx⟩
      refine spec_bind (fp_from_i64 x) fun f hf => ?_
      step as ⟨y, back, hy, hback⟩
      step as ⟨a, ha⟩
      refine ⟨_, rfl, ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq]
      refine put hs _ _ ?_ fun j _ ne => upTo_congr fun _ _ => if_congr (by omega) rfl rfl
      have ey := get hs (i := i.val) (by omega)
      rw [← hy] at ey
      rw [ha, Array.set_val_eq]
      refine put ey _ _ ?_ fun j _ ne => if_congr (by omega) rfl rfl
      rw [if_pos (by omega), hf, hx, get hsums, ← hG]
      refine congrArg ZMod.val ?_
      rw [Int.cast_sum]
      simp only [Int.cast_mul, Int.cast_natCast]
      rw [← Fin.sum_univ_eq_sum_range (fun k => (entryOf row k i : Fp) * ((coords (b (.ofNat 512 k)) ⟨l, hl⟩).val : Fp)) 512]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ZMod.natCast_zmod_val, mul_comm, Fin.ofNat_val_eq_self, show Fin.ofNat 3 l.val = ⟨l, hl⟩ from Fin.ext (Nat.mod_eq_of_lt hl)]
    · intro it it' s en hs
      unfold projection.Projection.transposed_wide_loop0_loop0.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs.trans (upTo_congr fun j hj => upTo_congr fun _ _ => if_congr (by omega) rfl rfl)⟩
  · intro it it' s en hs
    unfold projection.Projection.transposed_wide_loop0.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Upto.elts ⟨len hs, fun i _ => ?_⟩⟩
    have l2 := len hs
    rw [getElem!_pos _ _ (by omega)]
    refine (get hs _).trans (ofFn_eq _ _ fun j => ?_).symm
    rw [if_pos (show j.val < (3#usize).val from j.2), ← hG, map_sum, Finset.sum_apply]
    simp only [coords_mul_algebraMap, Fin.ofNat_val_eq_self]
end
end Refine.GraupelKeygen
