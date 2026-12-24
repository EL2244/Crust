import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
import Moulin.Proof.Signer.Whole.Prep
open Moulin
namespace Refine.Moulin.Roots
open Rust
open Moulin.Proof

abbrev gen : Fp := 7 ^ 125706255

theorem gen_pow_half : gen ^ 2 ^ 16 = -1 := by
  rw [← pow_mul]
  show (7 : ZMod 16476570255361) ^ (125706255 * 2 ^ 16) = -1
  reduce_mod_char

theorem gen_pow_full : gen ^ 2 ^ 17 = 1 := by
  rw [pow_succ, pow_mul, gen_pow_half]; norm_num

theorem gen_prim : IsPrimitiveRoot gen (2 ^ 17) := by
  have h : orderOf gen = 2 ^ (16 + 1) :=
    orderOf_eq_prime_pow (by rw [gen_pow_half]; decide) gen_pow_full
  exact h ▸ IsPrimitiveRoot.orderOf gen

theorem sq_prim : IsPrimitiveRoot (gen ^ 2) (2 ^ 16) := gen_prim.pow (by positivity) (by norm_num)

def Sq (t : Fp) : Prop := t ^ 2 ^ 16 = 1

theorem sq_iff (t : Fp) : Sq t ↔ ∃ k < 2 ^ 16, (gen ^ 2) ^ k = t := by
  constructor
  · intro h; exact sq_prim.eq_pow_of_pow_eq_one h
  · rintro ⟨k, -, rfl⟩
    rw [Sq, ← pow_mul, mul_comm, pow_mul, sq_prim.pow_eq_one, one_pow]

theorem sq_pow_inj {k k' : ℕ} (hk : k < 2 ^ 16) (hk' : k' < 2 ^ 16) (e : (gen ^ 2) ^ k = (gen ^ 2) ^ k') : k = k' :=
  sq_prim.pow_inj hk hk' e

theorem sq_ne_zero {t : Fp} (h : Sq t) : t ≠ 0 := by
  rintro rfl; simp [Sq] at h

theorem odd_split (x : Fp) : x * (x ^ 62853127) ^ 2 = x ^ 125706255 := by ring

theorem sq_of_square {x : Fp} (h0 : x ≠ 0) (hs : IsSquare x) : Sq (x ^ 125706255) := by
  obtain ⟨y, rfl⟩ := hs
  have hy : y ≠ 0 := by rintro rfl; simp at h0
  have h1 := ZMod.pow_card_sub_one_eq_one hy
  rw [Sq, ← pow_mul, ← sq, ← pow_mul]
  exact (by norm_num : 2 * (125706255 * 2 ^ 16) = 16476570255361 - 1) ▸ h1

theorem odd_eq_zero {x : Fp} : x ^ 125706255 = 0 ↔ x = 0 := pow_eq_zero_iff (by norm_num)

theorem unit_of_c {x w c : Fp} (hc : c ^ 2 * (x * w ^ 2) = 1) : (w * c) ^ 2 * x = 1 := by linear_combination hc

theorem root_eq {a s : Fp} (h1 : 2 * s.val < P) (h2 : s * s = a) : sqrtLow a = s := by
  have hr := Classical.epsilon_spec (p := fun s : Fp => 2 * s.val < P ∧ s * s = a) ⟨s, h1, h2⟩
  change 2 * (sqrtLow a).val < P ∧ sqrtLow a * sqrtLow a = a at hr
  obtain ⟨r1, r2⟩ := hr
  have e : (sqrtLow a - s) * (sqrtLow a + s) = 0 := by linear_combination r2 - h2
  rcases mul_eq_zero.1 e with e | e
  · exact sub_eq_zero.1 e
  · have hn : sqrtLow a = -s := eq_neg_of_add_eq_zero_left e
    by_cases hs : s = 0
    · rw [hn, hs, neg_zero]
    · rw [hn, ZMod.neg_val, if_neg hs] at r1
      have := ZMod.val_lt s
      simp only [P] at *; omega

def pick (u x : Fp) : Fp := if P / 2 < (u * x).val then -u else u

theorem pick_root {u x : Fp} (h : u ^ 2 * x = 1) : pick u x * x = sqrtLow x ∧ pick u x = (sqrtLow x)⁻¹ := by
  have hp : pick u x ^ 2 * x = 1 := by unfold pick; split_ifs <;> simpa using h
  have hx : pick u x * x ≠ 0 := by
    intro e; have : pick u x * (pick u x * x) = 1 := by linear_combination hp
    rw [e, mul_zero] at this; exact zero_ne_one this
  have hsmall : 2 * (pick u x * x).val < P := by
    unfold pick at hx ⊢
    have := ZMod.val_lt (u * x)
    split_ifs with hc
    · have h0 : u * x ≠ 0 := by simpa [hc] using hx
      rw [neg_mul, ZMod.neg_val, if_neg h0]; simp only [P] at *; omega
    · simp only [P] at *; omega
  have hroot : sqrtLow x = pick u x * x := root_eq hsmall (by linear_combination x * hp)
  refine ⟨hroot.symm, ?_⟩
  rw [hroot]; exact (inv_eq_of_mul_eq_one_right (by linear_combination hp)).symm
end Refine.Moulin.Roots
