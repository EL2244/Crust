import Refine.Frazil.Proof.Tables.Pure.Base
/-! # The normal form -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil
open frazil.tables (Gates Value Terms Table)
variable {B : Type} [Inhabited B] (inst : core.marker.Copy B)

/-- The numbers that agree with a from bit i on and lie under it on the lower bits. -/
def under : ℕ → ℕ → List ℕ
  | 0, a => [a]
  | i + 1, a => if a.testBit i then under i a ++ under i (a ^^^ 2 ^ i) else under i a
/-- The form after i passes. -/
def part (f : ℕ → Bool) (i a : ℕ) : Bool := ((under i a).filter f).length % 2 = 1
theorem part_zero (f : ℕ → Bool) (a : ℕ) : part f 0 a = f a := by
  cases h : f a <;> simp [part, under, h]
theorem part_succ (f : ℕ → Bool) (i a : ℕ) :
    part f (i + 1) a = if a.testBit i then part f i a ^^ part f i (a ^^^ 2 ^ i) else part f i a := by
  unfold part
  rw [under]
  split
  · rw [List.filter_append, List.length_append]
    generalize ((under i a).filter f).length = x
    generalize ((under i (a ^^^ 2 ^ i)).filter f).length = y
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
      simp [Nat.add_mod, hx, hy]
  · rfl
theorem under_all : ∀ n < 8, ∀ a < 2 ^ n, (under n a).Perm ((List.range (a + 1)).filter fun j => j &&& a = j) := by decide +kernel
theorem part_all (f : ℕ → Bool) {n a : ℕ} (hn : n ≤ 7) (ha : a < 2 ^ n) : part f n a = coeff f a := by
  unfold part coeff
  rw [((under_all n (by omega) a ha).filter f).length_eq, List.filter_filter]
  rw [List.filter_congr (q := fun j => decide (j &&& a = j ∧ f j = true)) fun j _ => by simp [Bool.and_comm]]
theorem flip_facts : ∀ i < 7, ∀ j < 128, j.testBit i → j ^^^ 2 ^ i < j ∧ (j ^^^ 2 ^ i).testBit i = false := by decide +kernel

theorem pass_spec (f : ℕ → Bool) (n i e : Usize) (x : U128) (hn : n.val ≤ 7) (hi : i.val < n.val) (he : e.val = 2 ^ n.val)
    (hx : ∀ a < 2 ^ n.val, x.val.testBit a = part f i.val a) :
    tables.normal_loop0_loop0 ⟨0#usize, e⟩ x i ⦃ r => ∀ a < 2 ^ n.val, r.val.testBit a = part f (i.val + 1) a ⦄ := by
  have p : 2 ^ n.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) hn
  have pi : 2 ^ i.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have m := small_max
  have nb := System.Platform.le_numBits
  unfold tables.normal_loop0_loop0
  refine index_loop _ (fun k (y : U128) => ∀ a < 2 ^ n.val, y.val.testBit a = if a < k then part f (i.val + 1) a else part f i.val a)
    _ _ _ _ (by simp) (by simpa using hx) ?_ ?_
  · intro j it it' y hj en hy
    unfold tables.normal_loop0_loop0.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, lift]
    step as ⟨s, hs⟩
    have t : s &&& 1#usize = 1#usize ↔ j.val.testBit i.val = true := by
      rw [UScalar.eq_equiv, UScalar.val_and, hs, Nat.testBit, Nat.and_comm]
      simp [Nat.and_one_is_mod]
    split
    · rename_i b
      have b := t.1 b
      obtain ⟨lt, clear⟩ := flip_facts i.val (by omega) j.val (by omega) b
      step as ⟨o, ho⟩
      have eo : o.val = 2 ^ i.val := by
        rw [ho, Nat.shiftLeft_eq, one_mul]
        exact Nat.mod_eq_of_lt (by have : Usize.max < Usize.size := by scalar_tac
                                   omega)
      have ex : (j ^^^ o).val = j.val ^^^ 2 ^ i.val := by rw [UScalar.val_xor, eo]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      refine ⟨_, rfl, fun a ha => ?_⟩
      rw [UScalar.val_xor, Nat.testBit_xor, hv, UScalar.val_and, show (1#u128).val = 1 from rfl, placed _ _ _ (by omega), hu, ex,
        Nat.testBit_shiftRight, Nat.add_zero, hy a ha, hy _ (by omega), if_pos lt, part_succ f i.val (_ ^^^ _), clear]
      by_cases c : a = j.val
      · subst c; simp [part_succ, b]
      · simp [c, show a < j.val + 1 ↔ a < j.val by omega]
    · rename_i b
      have b : j.val.testBit i.val = false := by simpa using fun h => b (t.2 h)
      simp only [spec_ok]
      refine ⟨_, rfl, fun a ha => ?_⟩
      rw [hy a ha]
      by_cases c : a = j.val
      · subst c; simp [part_succ, b]
      · simp [show a < j.val + 1 ↔ a < j.val by omega]
  · intro it it' y en hy
    unfold tables.normal_loop0_loop0.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun a ha => by rw [hy a ha, if_pos (he ▸ ha)]⟩
/-- 1 << n. -/
theorem one_shl (n : Usize) (hn : n.val ≤ 7) : (1#usize <<< n : Result Usize) ⦃ r => r.val = 2 ^ n.val ⦄ := by
  have p : 2 ^ n.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) hn
  have m := small_max
  have nb := System.Platform.le_numBits
  have : Usize.max < Usize.size := by scalar_tac
  step as ⟨o, ho⟩
  rw [ho, Nat.shiftLeft_eq, one_mul]
  exact Nat.mod_eq_of_lt (by omega)
@[step] theorem normal_spec (x : U128) (n : Usize) (hn : n.val ≤ 7) :
    tables.normal x n ⦃ r => ∀ a < 2 ^ n.val, r.val.testBit a = coeff x.val.testBit a ⦄ := by
  unfold tables.normal tables.normal_loop0
  refine index_loop _ (fun k (y : U128) => ∀ a < 2 ^ n.val, y.val.testBit a = part x.val.testBit k a)
    _ _ _ _ (by simp) (fun a _ => (part_zero _ _).symm) ?_ ?_
  · intro i it it' y hi en hy
    unfold tables.normal_loop0.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok]
    step with one_shl n hn as ⟨e, he⟩
    step with pass_spec x.val.testBit n i e y hn hi he hy as ⟨z, hz⟩
    exact ⟨_, rfl, hz⟩
  · intro it it' y en hy
    unfold tables.normal_loop0.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun a ha => by rw [hy a ha, part_all _ hn ha]⟩

end Refine.Frazil.Tables.Proof
