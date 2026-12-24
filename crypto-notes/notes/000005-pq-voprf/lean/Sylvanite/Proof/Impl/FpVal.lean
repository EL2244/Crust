import Sylvanite.Spec.Lemmas.Code.FpVal
import Mathlib.Tactic
import Sylvanite.Gen.Fp
import Sylvanite.Proof.Impl.FpDefs
import Sylvanite.Proof.Impl.Zq
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize} {p : ℕ}

theorem val29_succ (f : ℕ → ℕ) (n : ℕ) : val29 f (n + 1) = val29 f n + f n * 2 ^ (29 * n) :=
  Finset.sum_range_succ _ _
theorem val29_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) : val29 f n = val29 g n :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]
theorem val29_succ' (f : ℕ → ℕ) (n : ℕ) :
    val29 f (n + 1) = f 0 + 2 ^ 29 * val29 (fun j => f (j + 1)) n := by
  simp only [val29, Finset.sum_range_succ', Finset.mul_sum]
  rw [add_comm]
  exact congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ => by ring)
theorem val29_peel {f : ℕ → ℕ} {n : ℕ} (h : f n = 0) :
    val29 f n = f 0 + 2 ^ 29 * val29 (fun j => f (j + 1)) n := by
  have := val29_succ' f n
  rwa [val29_succ, h, zero_mul, add_zero] at this
theorem val29_add (f g : ℕ → ℕ) (n : ℕ) : val29 (fun j => f j + g j) n = val29 f n + val29 g n := by
  simp [val29, add_mul, Finset.sum_add_distrib]
theorem val29_mul (x : ℕ) (f : ℕ → ℕ) (n : ℕ) : val29 (fun j => x * f j) n = x * val29 f n := by
  simp [val29, Finset.mul_sum, mul_assoc]
theorem pow29_succ (n : ℕ) : 2 ^ (29 * (n + 1)) = 2 ^ 29 * 2 ^ (29 * n) := by ring
theorem val29_lt {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i < 2 ^ 29) : val29 f n < 2 ^ (29 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 : f n + 1 ≤ 2 ^ 29 := h n (by omega)
    rw [val29_succ, pow29_succ]
    nlinarith [Nat.mul_le_mul_right (2 ^ (29 * n)) h2]
theorem get_set' {α} [Inhabited α] (l : List α) {i : ℕ} (x : α) (hi : i < l.length) (j : ℕ) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with h
  · subst h; simp [hi]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem g32_of_le (a : Array U32 L) {i : ℕ} (h : L.val ≤ i) : g32 a i = 0 := by
  unfold g32; rw [getElem!_neg a.val i (by simpa using h)]; rfl
theorem g64_of_le (a : Array U64 L) {i : ℕ} (h : L.val ≤ i) : g64 a i = 0 := by
  unfold g64; rw [getElem!_neg a.val i (by simpa using h)]; rfl
theorem g32_repeat (i : ℕ) : g32 (Array.repeat L 0#u32) i = 0 := by
  by_cases h : i < L.val
  · unfold g32; rw [Array.repeat_val, getElem!_pos _ _ (by simpa using h)]; simp
  · exact g32_of_le _ (by omega)
theorem g64_repeat (i : ℕ) : g64 (Array.repeat L 0#u64) i = 0 := by
  by_cases h : i < L.val
  · unfold g64; rw [Array.repeat_val, getElem!_pos _ _ (by simpa using h)]; simp
  · exact g64_of_le _ (by omega)

theorem idx32 (a : Array U32 L) (i : Usize) (hi : i.val < L.val) :
    a.index_usize i ⦃ x => x.val = g32 a i.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, g32, getElem!_pos]
theorem idx29 (a : Array U32 L) (i : Usize) (h : Norm a) (hi : i.val < L.val) :
    a.index_usize i ⦃ x => x.val = g32 a i.val ∧ x.val < 2 ^ 29 ⦄ :=
  WP.spec_mono (idx32 a i hi) fun _ e => ⟨e, e ▸ h _ hi⟩
theorem idx64 (a : Array U64 L) (i : Usize) (hi : i.val < L.val) :
    a.index_usize i ⦃ x => x.val = g64 a i.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, g64, getElem!_pos]
theorem upd32 (a : Array U32 L) (i : Usize) (x : U32) (hi : i.val < L.val) :
    a.update i x ⦃ r => ∀ j, g32 r j = if j = i.val then x.val else g32 a j ⦄ := by
  step as ⟨r, hr⟩
  subst hr
  simp only [g32, Array.set_val_eq]
  rw [get_set' _ _ (by simpa using hi)]; split_ifs <;> rfl
theorem upd64 (a : Array U64 L) (i : Usize) (x : U64) (hi : i.val < L.val) :
    a.update i x ⦃ r => ∀ j, g64 r j = if j = i.val then x.val else g64 a j ⦄ := by
  step as ⟨r, hr⟩
  subst hr
  simp only [g64, Array.set_val_eq]
  rw [get_set' _ _ (by simpa using hi)]; split_ifs <;> rfl
theorem up64 (x : U32) : lift (UScalar.cast .U64 x) ⦃ y => y.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok]
  exact UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide)
theorem down32 (x : U64) (h : x.val < 2 ^ 32) : lift (UScalar.cast .U32 x) ⦃ y => y.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok]
  exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ h
theorem m29_spec (x : U64) : lift (x &&& fp.M29) ⦃ r => r.val = x.val % 2 ^ 29 ⦄ := by
  simp only [lift, WP.spec_ok, UScalar.val_and]
  unfold fp.M29
  exact Nat.and_two_pow_sub_one_eq_mod x.val 29
theorem and32_spec (n : ℕ) (x m : U32) (h : m.val = 2 ^ n - 1) :
    lift (x &&& m) ⦃ r => r.val = x.val % 2 ^ n ⦄ := by
  simp only [lift, WP.spec_ok, UScalar.val_and, h, Nat.and_two_pow_sub_one_eq_mod]
theorem shr32_spec (n : ℕ) (x : U32) (k : I32) (h0 : k.val = n) (h1 : n < 32) :
    x >>> k ⦃ r => r.val = x.val / 2 ^ n ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftRight_eq_div_pow]; congr 2; scalar_tac
theorem mul29 (x y : U64) (hx : x.val < 2 ^ 29) (hy : y.val < 2 ^ 29) :
    x * y ⦃ r => r.val = x.val * y.val ∧ r.val ≤ 2 ^ 58 ⦄ :=
  mul_spec' x y (2 ^ 29) (2 ^ 29) hx.le hy.le (by norm_num)
theorem add64 (x y : U64) (h : x.val + y.val < 2 ^ 64) : x + y ⦃ r => r.val = x.val + y.val ⦄ := by
  have := u64_max
  step as ⟨r, hr⟩
  exact hr

theorem ext32 {a b : Array U32 L} (h : ∀ i < L.val, g32 a i = g32 b i) : a = b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have := h i (by simpa using h1)
  unfold g32 at this
  rw [getElem!_pos a.val i h1, getElem!_pos b.val i h2] at this
  exact UScalar.eq_of_val_eq this

theorem lv_lt {a : Array U32 L} (h : Norm a) : lv a < 2 ^ (29 * L.val) := val29_lt h
theorem lv_mod {a : Array U32 L} (h : Norm a) (hL : 0 < L.val) : lv a % 2 ^ 29 = g32 a 0 := by
  have := h 0 hL
  rw [lv, val29_peel (g32_of_le a le_rfl)]; omega
theorem norm_zero : Norm (Array.repeat L 0#u32) := fun i _ => by rw [g32_repeat]; norm_num
theorem lv_zero : lv (Array.repeat L 0#u32) = 0 := by simp [lv, val29, g32_repeat]
theorem cv_zero : cv (Array.repeat L 0#u64) = 0 := by simp [cv, val29, g64_repeat]
theorem POk.cancel {n : ℕ} (h : POk n p) (k : ℕ) {a b : ZMod p} (e : a * 2 ^ k = b * 2 ^ k) : a = b := by
  have : IsUnit ((2 : ℕ) : ZMod p) := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_two_left, Nat.odd_iff]; exact h.odd
  exact ((this.pow k).mul_left_inj).1 (by simpa using e)

/-- One more limb written at position i. -/
theorem val29_write {f g : ℕ → ℕ} {i x : ℕ} (h : ∀ j, g j = if j = i then x else f j) :
    val29 g (i + 1) = val29 f i + x * 2 ^ (29 * i) := by
  rw [val29_succ, h i, if_pos rfl, val29_congr fun j hj => (h j).trans (if_neg (by omega))]
theorem lt_write {f g : ℕ → ℕ} {i x B : ℕ} (h : ∀ j, g j = if j = i then x else f j)
    (hf : ∀ j < i, f j < B) (hx : x < B) : ∀ j < i + 1, g j < B := fun j hj => by
  rw [h j]; split_ifs; exacts [hx, hf j (by omega)]

end Sylvanite.Impl
