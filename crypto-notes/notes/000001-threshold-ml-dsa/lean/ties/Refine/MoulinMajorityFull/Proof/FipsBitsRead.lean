import Refine.MoulinMajorityFull.Proof.FipsBitsMath
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Bits
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full

theorem shift_fits {x h a n : ℕ} (hx : x < 2 ^ a) (hn : a + h ≤ n) : x <<< h % 2 ^ n = x <<< h := by
  refine Nat.mod_eq_of_lt ?_
  rw [Nat.shiftLeft_eq]
  calc x * 2 ^ h < 2 ^ a * 2 ^ h := Nat.mul_lt_mul_of_pos_right hx (by positivity)
    _ ≤ 2 ^ n := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos hn
theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem size128 : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]

theorem word_at (b : Slice U8) (a : Usize) (h : a.val + 8 ≤ Usize.max) :
    wire.word b a ⦃ r => r.val = win (num (bytes b.val)) (8 * a.val) 64 ⦄ := by
  unfold wire.word wire.word_loop
  refine loop.spec_decr_nat (fun x => 8 - x.2.val) (fun x => x.2.val ≤ 8 ∧
    x.1.val = win (num (bytes b.val)) (8 * a.val) (8 * x.2.val)) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨w, k⟩ ⟨a1, a2⟩
  unfold wire.word_loop.body
  dsimp only at *
  by_cases hk : k < 8#usize
  · have hk' : k.val < 8 := hk
    rw [if_pos hk]
    step as ⟨i, hi⟩
    have e := win_num (bytes b.val) i.val
    refine spec_bind (Pₘ := fun r => r.val = win (num (bytes b.val)) (8 * a.val) (8 * (k.val + 1))) ?_ fun w' hw => ?_
    · rw [Nat.mul_succ, ← win_or, ← a2, ← Nat.mul_add, ← hi, e]
      split
      · rename_i hl
        have hl' : i.val < b.val.length := hl
        step as ⟨j, hj⟩
        step as ⟨y, hy⟩
        step as ⟨z, hz⟩
        step as ⟨s, hs⟩
        step as ⟨u, hu, _⟩
        have ez : z.val = y.val := by scalar_tac
        rw [UScalar.val_or, hu, size64, shift_fits (a := 8) (by scalar_tac) (by omega), hs, ez, hy]
        simp [bytes, List.getD_eq_getElem?_getD, hl', show j.val = i.val by omega]
      · rename_i hl
        have hl' : b.val.length ≤ i.val := not_lt.1 hl
        simp [List.getD_eq_getElem?_getD, hl']
    · step as ⟨k', hk⟩
      exact ⟨by omega, hk ▸ hw, by omega⟩
  · have e : k.val = 8 := by scalar_tac
    simp only [hk, if_false, spec_ok, a2, e]

def ReaderIs (N n : ℕ) (r : wire.Reader) : Prop :=
  r.start.val = n ∧ r.held.val < 64 ∧ r.held.val + n = 8 * r.at.val ∧ r.pending.val = win N n r.held.val
theorem reader_new (N : ℕ) : wire.Reader.new ⦃ r => ReaderIs N 0 r ⦄ := (spec_ok _).2 ⟨rfl, by simp, by simp, by simp⟩
theorem take_spec {r : wire.Reader} {n : ℕ} (y : Slice U8) (h : ReaderIs (num (bytes y.val)) n r) (b : U32) (hb : b.val ≤ 64)
    (inside : n / 8 ≤ y.val.length) (fits : n + 64 ≤ Usize.max) :
    r.take y b ⦃ x => x.1.val = win (num (bytes y.val)) n b.val ∧ ReaderIs (num (bytes y.val)) (n + b.val) x.2 ⦄ := by
  obtain ⟨a1, a3, a4, a5⟩ := h
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold wire.Reader.take
  set N := num (bytes y.val)
  step as ⟨i, hi⟩
  step
  step as ⟨c, hc⟩
  have ec : c.val = b.val := by scalar_tac
  step as ⟨st, hst⟩
  refine spec_bind (Pₘ := fun s => b.val ≤ s.2.1.val ∧ s.2.1.val < 64 + b.val ∧
    s.2.1.val + n = 8 * s.2.2.val ∧ s.1.val = win N n s.2.1.val) ?_ ?_
  · split
    · rename_i hh
      have hh' : r.held.val < b.val := hh
      step with word_at as ⟨w, hw⟩
      step as ⟨u, hu⟩
      step as ⟨s, hs, _⟩
      step as ⟨p', hp', _⟩
      step as ⟨h', eh⟩
      step as ⟨a', ea⟩
      refine ⟨by omega, by omega, by omega, ?_⟩
      have eu : u.val = win N (n + r.held.val) 64 := by
        rw [Nat.add_comm, a4, ← hw]; scalar_tac
      rw [hp', UScalar.val_or, hs, size128, shift_fits (eu ▸ win_lt ..) (by omega), a5, eu, win_or, eh]
    · rename_i hh
      exact (spec_ok _).2 ⟨not_lt.1 hh, by dsimp only; omega, a4, a5⟩
  · rintro ⟨p', h', a'⟩ ⟨b1, b2, b3, b4⟩
    dsimp only at *
    step as ⟨o, ho, _⟩
    rw [size128, shift_fits (a := 1) (by simp) (by omega), Nat.shiftLeft_eq] at ho
    have hp : 0 < 2 ^ b.val := by positivity
    step as ⟨low, hlow⟩
    step as ⟨m, hm', _⟩
    step as ⟨x, hx⟩
    step as ⟨p2, hp2, _⟩
    step as ⟨h2, eh⟩
    have em : m.val = win N n b.val := by
      rw [hm', UScalar.val_and, hlow, ho, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, b4, win_mod _ _ b1]
    refine ⟨?_, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_⟩
    · have := (em ▸ win_lt .. : m.val < 2 ^ b.val).trans_le (Nat.pow_le_pow_right two_pos hb)
      rw [← em, hx]; simpa using this
    · dsimp only
      rw [hp2, Nat.shiftRight_eq_div_pow, b4, win_div _ _ b1, eh]

theorem read_words_spec (v : wire.Vector) (y : Slice U8) (hb : v.bits.val ≤ 64)
    (inside : v.bits.val * (v.count.val - 1) / 8 ≤ y.val.length) (fits : v.count.val * v.bits.val + 64 ≤ Usize.max) :
    v.read_words y ⦃ r => nats r.val = taken v.bits.val v.count.val (bytes y.val) ⦄ := by
  unfold wire.Vector.read_words
  refine spec_bind (reader_new (num (bytes y.val))) fun r hr => ?_
  unfold wire.Vector.read_words_loop
  refine loop.spec_decr_nat (fun s => v.count.val - s.2.2.val) (fun s => s.2.2.val ≤ v.count.val ∧
    ReaderIs (num (bytes y.val)) (v.bits.val * s.2.2.val) s.1 ∧
    nats s.2.1.val = (List.range s.2.2.val).map fun i => win (num (bytes y.val)) (v.bits.val * i) v.bits.val) _ _ _ ?_
    ⟨by simp, hr, rfl⟩
  rintro ⟨r, x, i⟩ ⟨a1, a2, a3⟩
  have hl : x.val.length = i.val := by simpa using congrArg List.length a3
  unfold wire.Vector.read_words_loop.body
  dsimp only at *
  by_cases hi : i < v.count
  · have hi' : i.val < v.count.val := hi
    have hm : v.bits.val * i.val ≤ v.bits.val * (v.count.val - 1) := Nat.mul_le_mul_left _ (by omega)
    have hm' : v.bits.val * i.val ≤ v.count.val * v.bits.val := by rw [Nat.mul_comm v.count.val]; exact Nat.mul_le_mul_left _ hi'.le
    rw [if_pos hi]
    refine spec_bind (take_spec y a2 v.bits hb (by omega) (by omega)) ?_
    rintro ⟨z, r'⟩ ⟨h1, h2⟩
    step as ⟨x', ex⟩
    step as ⟨i', ei⟩
    refine ⟨by omega, by rw [ei, Nat.mul_succ]; exact h2, ?_, by omega⟩
    rw [ei, ex, List.range_succ, List.map_append, nats_append, a3]
    exact congrArg _ (congrArg (· :: []) h1)
  · have e : i.val = v.count.val := by scalar_tac
    simp only [hi, if_false, spec_ok]
    rw [a3, e, taken]
    exact List.ext_getElem (by simp) fun k _ _ => by simp
end Refine.MoulinMajorityFull.Bits
