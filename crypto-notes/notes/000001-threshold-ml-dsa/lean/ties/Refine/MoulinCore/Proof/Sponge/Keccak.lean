import Refine.MoulinCore.Proof.Encode.Loop
import Refine.MoulinCore.Proof.Sponge.Round
open Fips204.Keccak Refine.Moulin.Turns
namespace Refine.MoulinCore.Keccak
open Refine.Moulin
open Rust
open moulin_core (Xof encoded laneInput wordOfFour)
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core_hash Refine.Moulin.Turns
open Fips204.Keccak

def shifted (s : List Lane × BitVec 8) (i : ℕ) : List Lane × BitVec 8 :=
  (s.1.set (i / 7) (s.1[i / 7]! ||| (s.2.setWidth 64 &&& 1) <<< (2 ^ (i % 7) - 1)), s.2 <<< 1 ^^^ (s.2 >>> 7) * 113)
def walked (n : ℕ) : List Lane × BitVec 8 := (List.range n).foldl shifted (List.replicate 24 0, 1)
theorem walked_end : (walked 168).1 = (List.range 24).map constant := by decide +kernel
theorem constants_spec : hash.CONSTANTS ⦃ a => a.val.map U64.bv = (List.range 24).map constant ⦄ := by
  unfold hash.CONSTANTS hash.CONSTANTS_loop
  refine loop.spec_decr_nat (fun x => 168 - x.2.2.val)
    (fun x => x.2.2.val ≤ 168 ∧ (x.1.val.map U64.bv, x.2.1.bv) = walked x.2.2.val) _ _ _ ?_ ⟨Nat.zero_le _, by decide⟩
  rintro ⟨c, r, i⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  unfold hash.CONSTANTS_loop.body
  step as ⟨n, hn⟩
  split
  · have : i.val < 168 := by scalar_tac
    simp only [Std.lift, bind_tc_ok]
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    have p : (2 : ℤ) ^ i4.val ≤ 2 ^ 6 := pow_le_pow_right₀ one_le_two (by omega)
    have p' : (0 : ℤ) < 2 ^ i4.val := by positivity
    rw [Int.shiftLeft_eq, one_mul, show I32.size = 2 ^ 32 by simp [I32.size, I32.numBits],
      Int.bmod_eq_of_le (by omega) (by omega)] at h5
    step as ⟨i6, h6⟩
    step as ⟨i7, _, h7⟩
    step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    step as ⟨a, ha⟩
    step as ⟨i11, _, h11⟩
    step as ⟨i12, h12, h12'⟩
    have : i12.val < 2 := by have : r.val < 2 ^ 8 := r.hBounds; rw [h12, Nat.shiftRight_eq_div_pow]; omega
    step with U8.mul_bv_spec as ⟨i13, _, h13⟩
    step as ⟨i14, h14⟩
    refine ⟨by omega, ?_, by omega⟩
    have e6 : i6.toNat = 2 ^ (i.val % 7) - 1 := by
      rw [← h4]; show i6.val.toNat = _; rw [h6, h5]; exact_mod_cast Int.toNat_sub (2 ^ i4.val) 1
    rw [h14, walked, List.range_succ, List.foldl_append, ← walked, ← h2, ha, Array.set_val_eq, List.map_set, h8]
    have a9 : (c.val.map U64.bv)[i.val / 7]! = i9.bv := by
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_map, h9]; congr 2; exact h8.symm
    have a7 : i7.bv = (r.bv.setWidth 64 &&& 1) <<< (2 ^ (i.val % 7) - 1) := h7.trans (congrArg₂ _ rfl e6)
    obtain ⟨f, hf, h13⟩ : ∃ f : BitVec 8, f = 113 ∧ i13.bv = i12.bv * f := ⟨_, by decide, h13⟩
    have a13 : U8.bv (i11 ^^^ i13) = r.bv <<< 1 ^^^ (r.bv >>> 7) * 113 :=
      congrArg₂ (fun a b : BitVec 8 => a ^^^ b) h11 (h13.trans (congrArg₂ (fun a b : BitVec 8 => a * b) h12' hf))
    simp only [List.foldl_cons, List.foldl_nil, shifted, a9, ← a7]
    exact Prod.ext rfl a13
  · have : i.val = 168 := by scalar_tac
    rw [spec_ok, ← walked_end, ← this, ← h2]

theorem eq_lit (x : Usize) (h : x.val < 2 ^ 32) : x = lit x.val := UScalar.eq_of_val_eq (lit_val h).symm
theorem round_spec (S : Usize) (hS : S.val ≤ 4) (a next : Slice U64) (c : U64) (ha : a.val.length = 25 * S.val)
    (hn : next.val.length = 25 * S.val) : hash.round S a next c ⦃ r => r.val.length = 25 * S.val ∧
      ∀ l < S.val, stateOf S.val l r.val = _root_.Fips204.Keccak.round (stateOf S.val l a.val) c.bv ⦄ := by
  unfold hash.round hash.round_loop
  refine Moulin.Turns.span_loop _ (fun k (r : Slice U64) => r.val.length = 25 * S.val ∧
    ∀ l < k, stateOf S.val l r.val = _root_.Fips204.Keccak.round (stateOf S.val l a.val) c.bv) _ _ _ _ (Nat.zero_le _) ⟨hn, nofun⟩ ?_ ?_
  · rintro i it it' n hi e ⟨h1, h2⟩
    simp only [hash.round_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have := turn_spec hS hi a n c ha h1
    rw [← eq_lit S (by omega), ← eq_lit i (by omega)] at this
    refine spec_bind this fun r ⟨t1, t2, t3⟩ => (spec_ok _).2 ⟨_, rfl, t1, fun l hl => ?_⟩
    by_cases c : i.val = l
    · exact c ▸ t2
    · rw [t3 l (by omega) c, h2 l (by omega)]
  · rintro it it' n e h
    simp only [hash.round_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩
theorem permute_spec (S : Usize) (hS : S.val ≤ 4) (s t : Slice U64) (hs : s.val.length = 25 * S.val) (ht : t.val.length = 25 * S.val) :
    hash.permute S s t ⦃ r => r.1.val.length = 25 * S.val ∧ r.2.val.length = 25 * S.val ∧
      ∀ l < S.val, stateOf S.val l r.1.val = keccakF (stateOf S.val l s.val) ⦄ := by
  unfold hash.permute hash.permute_loop
  step as ⟨n, hn⟩
  step
  step as ⟨n', hn'⟩
  step
  obtain ⟨k, ek, hk⟩ := spec_imp_exists constants_spec
  have at_ (i : Usize) (h : i.val < 24) : k.index_usize i ⦃ x => x.bv = constant i.val ⦄ := by
    step as ⟨x, hx⟩
    have := congrArg (·[i.val]?) hk
    simpa [hx, h] using this
  with_reducible refine Moulin.Turns.span_loop _ (fun n (x : Slice U64 × Slice U64) => x.1.val.length = 25 * S.val ∧ x.2.val.length = 25 * S.val ∧
    ∀ l < S.val, stateOf S.val l x.1.val = ((List.range (2 * n)).map constant).foldl _root_.Fips204.Keccak.round (stateOf S.val l s.val)) _ 0#usize 12#usize _ ?_ ?_ ?_ ?_
  · decide
  · exact ⟨hs, ht, fun _ _ => rfl⟩
  · rintro i it it' ⟨a, b⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < 12 := hi
    simp only [hash.permute_loop.body, e, ek, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step with at_ as ⟨c, hc⟩
    step with round_spec S hS a b c h1 h2 as ⟨b', l1, r1⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step with at_ as ⟨c', hc'⟩
    step with round_spec S hS b' a c' l1 h1 as ⟨a', l2, r2⟩
    refine ⟨_, rfl, l2, l1, fun l hl => ?_⟩
    rw [Nat.mul_add_one, List.range_succ, List.range_succ, List.map_append, List.map_append, List.foldl_append,
      List.foldl_append, ← h3 l hl, r2 l hl, r1 l hl, hc, hc', e4, e3, e1, List.map_singleton, List.map_singleton, List.foldl_cons,
      List.foldl_cons, List.foldl_nil, List.foldl_nil]
  · rintro it it' ⟨a, b⟩ e ⟨h1, h2, h3⟩
    simp only [hash.permute_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, h2, fun l hl => by rw [keccakF]; exact h3 l hl⟩
end Refine.MoulinCore.Keccak
