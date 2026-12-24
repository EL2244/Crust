import Refine.MoulinUnaided.Proof.Program.Defs
import Refine.MoulinUnaided.Proof.Program.Each
/-! # src/maps.rs: the map to one-hot bits and its transpose -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Maps
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset

/-- The set i lies in j, and they differ in bits below t alone. -/
def within (t i j : ℕ) : Bool := Nat.beq (i &&& j) i && Nat.blt (j - i) (2 ^ t)
/-- The matrix after the passes on the bits below t. -/
def hot (t i j : ℕ) : ℤ := if within t i j then (-1) ^ ones (j - i) 7 else 0
def each3 (f : ℕ → ℕ → ℕ → Bool) : Bool := (List.range 7).all fun t => (List.range 128).all fun i => (List.range 128).all (f t i)
theorem each3_at {f} (h : each3 f = true) {t i j : ℕ} (ht : t < 7) (hi : i < 128) (hj : j < 128) : f t i j = true := by
  simp only [each3, List.all_eq_true, List.mem_range] at h; exact h t ht i hi j hj
/-- a holds just if one of b and c does, and these exclude each other. -/
def split3 (a b c : Bool) : Bool := (a == (b || c)) && !(b && c)
theorem row_check : each3 (fun t i j => split3 (within (t + 1) i j) (within t i j)
    (Nat.beq (i &&& 2 ^ t) 0 && within t (i + 2 ^ t) j)) = true := by decide +kernel
theorem col_check : each3 (fun t i j => split3 (within (t + 1) i j) (within t i j)
    (!Nat.beq (j &&& 2 ^ t) 0 && within t i (j - 2 ^ t))) = true := by decide +kernel
theorem ones_top : ∀ t < 7, ∀ d < 2 ^ t, ones (d + 2 ^ t) 7 = ones d 7 + 1 := by decide +kernel
theorem within_le {t i j : ℕ} (h : within t i j) : i ≤ j ∧ j - i < 2 ^ t := by
  simp only [within, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  exact ⟨h.1 ▸ Nat.and_le_right, h.2⟩
theorem hot_row (t) (ht : t < 7) (i) (hi : i < 128) (j) (hj : j < 128) :
    hot (t + 1) i j = if i &&& 2 ^ t = 0 then hot t i j - hot t (i + 2 ^ t) j else hot t i j := by
  have h := each3_at row_check ht hi hj
  have s (c : within t (i + 2 ^ t) j) : ones (j - i) 7 = ones (j - (i + 2 ^ t)) 7 + 1 := by
    have := within_le c; rw [← ones_top t ht _ this.2]; congr 1; omega
  by_cases c0 : i &&& 2 ^ t = 0 <;> by_cases c1 : within t i j <;> by_cases c2 : within t (i + 2 ^ t) j <;>
    simp_all [split3, hot, pow_succ (-1 : ℤ)]
theorem hot_zero (i) (j) : hot 0 i j = if i = j then 1 else 0 := by
  by_cases e : i = j
  · simp [hot, within, e, show ones 0 7 = 0 by decide]
  · rw [hot, if_neg e, if_neg fun c => by have := within_le c; omega]
theorem hot_bits : ∀ t < 7, ∀ k < 128, (k &&& 2 ^ t = 0 → k ||| 2 ^ t = k + 2 ^ t ∧ k + 2 ^ t < 128 ∧ (k + 2 ^ t) &&& 2 ^ t ≠ 0) ∧
    (k &&& 2 ^ t ≠ 0 → 2 ^ t ≤ k ∧ (k - 2 ^ t) &&& 2 ^ t = 0) := by decide +kernel
theorem hot_col (t) (ht : t < 7) (j) (hj : j < 128) (i) (hi : i < 128) :
    hot (t + 1) i j = if j &&& 2 ^ t = 0 then hot t i j else hot t i j - hot t i (j - 2 ^ t) := by
  have h := each3_at col_check ht hi hj
  have s (c0 : j &&& 2 ^ t ≠ 0) (c : within t i (j - 2 ^ t)) : ones (j - i) 7 = ones (j - 2 ^ t - i) 7 + 1 := by
    have := within_le c; have := ((hot_bits t ht j hj).2 c0).1; rw [← ones_top t ht _ (within_le c).2]; congr 1; omega
  by_cases c0 : j &&& 2 ^ t = 0 <;> by_cases c1 : within t i j <;> by_cases c2 : within t i (j - 2 ^ t) <;>
    simp_all [split3, hot, pow_succ (-1 : ℤ)]
theorem hot_full {i j : ℕ} (hj : j < 128) : (hot 7 i j : Fp) = mat .OneHot i j := by
  simp only [hot, within, mat, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, show j - i < 2 ^ 7 by omega, and_true]
  split <;> simp

theorem eq_ok {ty} {m : Result (UScalar ty)} {c : UScalar ty} (h : m ⦃ r => r.val = c.val ⦄) : m = ok c := by
  obtain ⟨r, e, h⟩ := spec_imp_exists h
  rw [e, UScalar.eq_of_val_eq h]
theorem top_bits : moulin_core.dist.TOP_BITS = ok 7#usize := eq_ok <| by
  unfold moulin_core.dist.TOP_BITS moulin_core.dist.CELL_LOG moulin_core.dist.CANDIDATE_BITS
  step*
theorem bit_spec {t : Usize} (ht : t.val ≤ 7) : (1#usize <<< t : Result Usize) ⦃ b => b.val = 2 ^ t.val ⦄ := by
  have : 2 ^ t.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) ht
  have := usize_big
  have := System.Platform.numBits_eq
  step as ⟨b, hb⟩
  · omega
  rw [hb, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by scalar_tac)]
theorem sets_eq : maps.SETS = ok 128#usize := eq_ok <| by
  unfold maps.SETS; rw [top_bits, bind_tc_ok]; exact bit_spec (by simp)

variable {s : Slice U64} {y : ℕ → Fp} {bit : Usize} {t : ℕ}
theorem hot_pass (h : Each Word s.val 128 y) (ht : t < 7) (hb : bit.val = 2 ^ t) :
    maps.one_hot_loop0_loop0 ⟨0#usize, 128#usize⟩ s bit ⦃ r =>
      Each Word r.val 128 fun i => if i &&& 2 ^ t = 0 then y i - y (i + 2 ^ t) else y i ⦄ := by
  unfold maps.one_hot_loop0_loop0
  refine range_loop _ 128 (fun k (x : Slice U64) => Each Word x.val 128 fun i =>
    if i < k ∧ i &&& 2 ^ t = 0 then y i - y (i + 2 ^ t) else y i) _ _ _ rfl (by simp) (by simpa) ?_ ?_
  · intro k it it' x hk e hx
    have f := hot_bits t ht k hk
    simp only [maps.one_hot_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := (· = k &&& bit)) ((spec_ok _).2 rfl) ?_
    rintro _ rfl
    simp only [Std.lift, bind_tc_ok]
    split
    · rename_i c
      replace c : k.val &&& 2 ^ t = 0 := by simpa [hb] using congrArg UScalar.val c
      obtain ⟨f1, f2, f3⟩ := f.1 c
      have eo : (k ||| bit).val = k.val + 2 ^ t := by simp [hb, f1]
      refine spec_bind (hx.read hk) fun a ha => ?_
      refine spec_bind (hx.read (eo ▸ f2)) fun b hb' => ?_
      simp only [eo, f3, and_false, lt_irrefl, false_and, if_false] at ha hb'
      refine spec_bind (fp_sub ha hb') fun d hd => ?_
      refine spec_bind (hx.write hk (by simpa [c] using hd) fun i _ ne => ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
      simp only [show i < k.val + 1 ↔ i < k.val by omega]
    · rename_i c
      replace c : k.val &&& 2 ^ t ≠ 0 := fun d => c (UScalar.eq_of_val_eq (by simpa [hb] using d))
      refine (spec_ok _).2 ⟨_, rfl, hx.congr fun i _ => ?_⟩
      by_cases d : i = k.val
      · simp [d, c]
      · simp only [show i < k.val + 1 ↔ i < k.val by omega]
  · intro it x e hx
    simp only [maps.one_hot_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr fun i hi => by simp [hi]⟩
theorem hot_pass' (h : Each Word s.val 128 y) (ht : t < 7) (hb : bit.val = 2 ^ t) :
    maps.one_hot_transposed_loop0_loop0 ⟨0#usize, 128#usize⟩ s bit ⦃ r =>
      Each Word r.val 128 fun i => if i &&& 2 ^ t = 0 then y i else y i - y (i - 2 ^ t) ⦄ := by
  have pos : 0 < 2 ^ t := by positivity
  unfold maps.one_hot_transposed_loop0_loop0
  refine range_loop _ 128 (fun k (x : Slice U64) => Each Word x.val 128 fun i =>
    if i &&& 2 ^ t ≠ 0 ∧ i - 2 ^ t < k then y i - y (i - 2 ^ t) else y i) _ _ _ rfl (by simp) (by simpa) ?_ ?_
  · intro k it it' x hk e hx
    have f := hot_bits t ht k hk
    simp only [maps.one_hot_transposed_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := (· = k &&& bit)) ((spec_ok _).2 rfl) ?_
    rintro _ rfl
    simp only [Std.lift, bind_tc_ok]
    split
    · rename_i c
      replace c : k.val &&& 2 ^ t = 0 := by simpa [hb] using congrArg UScalar.val c
      obtain ⟨f1, f2, f3⟩ := f.1 c
      have eo : (k ||| bit).val = k.val + 2 ^ t := by simp [hb, f1]
      refine spec_bind (hx.read (eo ▸ f2)) fun a ha => ?_
      refine spec_bind (hx.read hk) fun b hb' => ?_
      simp only [eo, c, Nat.add_sub_cancel, and_false, lt_irrefl, ne_eq, not_true, false_and, if_false] at ha hb'
      refine spec_bind (fp_sub ha hb') fun d hd => ?_
      refine spec_bind (hx.write (eo ▸ f2) (by simpa [eo, f3] using hd) fun i hi ne => ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
      refine if_congr (and_congr_right fun d => ?_) rfl rfl
      have := ((hot_bits t ht i hi).2 d).1; omega
    · rename_i c
      replace c : k.val &&& 2 ^ t ≠ 0 := fun d => c (UScalar.eq_of_val_eq (by simpa [hb] using d))
      refine (spec_ok _).2 ⟨_, rfl, hx.congr fun i hi => if_congr (and_congr_right fun d => ?_) rfl rfl⟩
      have := ((hot_bits t ht i hi).2 d).2
      have : i - 2 ^ t ≠ k.val := fun e => c (e ▸ this)
      omega
  · intro it x e hx
    simp only [maps.one_hot_transposed_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr fun i hi => by simp [show i - 2 ^ t < 128 by omega]⟩

theorem one_hot_spec (h : Each Word s.val 128 y) :
    maps.one_hot s ⦃ r => Each Word r.val 128 fun i => ∑ j ∈ range 128, mat .OneHot i j * y j ⦄ := by
  unfold maps.one_hot maps.one_hot_loop0
  simp only [sets_eq, top_bits, bind_tc_ok, massert, show s.len = 128#usize from UScalar.eq_of_val_eq (by simp [h.1]), if_true]
  refine range_loop _ 7 (fun t (x : Slice U64) => Each Word x.val 128 fun i => ∑ j ∈ range 128, (hot t i j : Fp) * y j)
    _ _ _ rfl (by simp) (h.congr fun i hi => ?_) ?_ ?_
  · show _ = ∑ j ∈ range 128, (hot 0 i j : Fp) * y j
    rw [sum_congr rfl fun j hj => congrArg (fun z : ℤ => (z : Fp) * y j) (hot_zero i j)]
    simp [hi]
  · intro t it it' x ht e hx
    simp only [maps.one_hot_loop0.body, e, sets_eq, bind_tc_ok]
    refine spec_bind (bit_spec ht.le) fun b hb => ?_
    refine spec_bind (hot_pass hx ht hb) fun r hr => (spec_ok _).2 ⟨_, rfl, hr.congr fun i hi => ?_⟩
    rw [sum_congr rfl fun j hj => congrArg (fun z : ℤ => (z : Fp) * y j) (hot_row _ ht i hi j (mem_range.1 hj))]
    split <;> simp [sub_mul]
  · intro it x e hx
    simp only [maps.one_hot_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr fun i _ => sum_congr rfl fun j hj => by rw [hot_full (mem_range.1 hj)]⟩
theorem one_hot_transposed_spec (h : Each Word s.val 128 y) :
    maps.one_hot_transposed s ⦃ r => Each Word r.val 128 fun j => ∑ i ∈ range 128, mat .OneHot i j * y i ⦄ := by
  unfold maps.one_hot_transposed maps.one_hot_transposed_loop0
  simp only [sets_eq, top_bits, bind_tc_ok, massert, show s.len = 128#usize from UScalar.eq_of_val_eq (by simp [h.1]), if_true]
  refine range_loop _ 7 (fun t (x : Slice U64) => Each Word x.val 128 fun j => ∑ i ∈ range 128, (hot t i j : Fp) * y i)
    _ _ _ rfl (by simp) (h.congr fun j hj => ?_) ?_ ?_
  · show _ = ∑ i ∈ range 128, (hot 0 i j : Fp) * y i
    rw [sum_congr rfl fun i hi => congrArg (fun z : ℤ => (z : Fp) * y i) (hot_zero i j)]
    simp [hj]
  · intro t it it' x ht e hx
    simp only [maps.one_hot_transposed_loop0.body, e, sets_eq, bind_tc_ok]
    refine spec_bind (bit_spec ht.le) fun b hb => ?_
    refine spec_bind (hot_pass' hx ht hb) fun r hr => (spec_ok _).2 ⟨_, rfl, hr.congr fun j hj => ?_⟩
    rw [sum_congr rfl fun i hi => congrArg (fun z : ℤ => (z : Fp) * y i) (hot_col _ ht j hj i (mem_range.1 hi))]
    split <;> simp [sub_mul]
  · intro it x e hx
    simp only [maps.one_hot_transposed_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr fun j hj => sum_congr rfl fun i _ => by rw [hot_full hj]⟩
end Refine.MoulinUnaided.Prog.Maps
