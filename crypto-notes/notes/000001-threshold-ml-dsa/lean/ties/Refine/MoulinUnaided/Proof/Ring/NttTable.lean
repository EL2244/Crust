import Refine.MoulinUnaided.Proof.Ring.NttBlocks
import Refine.MoulinUnaided.Proof.Ring.NttMath
/-! # src/ring/ntt.rs: the tables, and steps on single values -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open ring.ntt

/-- t holds the number p, a root psi with psi^(2^14) = -1 mod p, and their tables. -/
structure NttIs (t : Ntt) (p : ℕ) (psi : ZMod p) : Prop where
  prime : t.prime.val = p
  range : 2 ^ 33 < p ∧ p < 2 ^ 61 ∧ p % 2 = 1
  root : psi ^ 2 ^ 14 = -1
  inverse : t.inverse.val * p % 2 ^ 64 = 1
  roots : ∀ k < 2 ^ 14, (t.roots.val[k]!).val = (psi ^ brv 14 k).val
  quotients : ∀ k < 2 ^ 14, (t.quotients.val[k]!).val = (psi ^ brv 14 k).val * 2 ^ 64 / p
/-- The first n words lie below b and hold x modulo p. -/
def Loose (p b : ℕ) (l : List U64) (n : ℕ) (x : ℕ → ZMod p) : Prop :=
  l.length = n ∧ ∀ i < n, (l[i]!).val < b ∧ ((l[i]!).val : ZMod p) = x i

theorem n_val : ring.N.val = 16384 := by unfold ring.N; rfl
theorem reversed_spec (k : Usize) : reversed k ⦃ r => r.val = brv 14 k.val ⦄ := by
  have lg : LOG_N.val = 14 := by unfold LOG_N; rfl
  unfold reversed reversed_loop
  refine loop.spec_decr_nat (fun x => 14 - x.2.2.val) (fun x => x.2.2.val ≤ 14 ∧ x.1.val < 2 ^ x.2.2.val ∧
    brv 14 k.val = x.1.val * 2 ^ (14 - x.2.2.val) + brv (14 - x.2.2.val) x.2.1.val) _ _ _ ?_ (by simp)
  rintro ⟨r, rest, i⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [reversed_loop.body]
  split_ifs with c
  · have lt : i.val < 14 := by scalar_tac
    have : 2 ^ i.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) h1
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨r', hr⟩
    step as ⟨rest', hs⟩
    step as ⟨i', hi⟩
    rw [show 14 - i.val = (14 - i'.val) + 1 by omega, show brv (14 - i'.val + 1) rest.val = _ from brv.eq_2 _ _] at h3
    refine ⟨by omega, by rw [hi, pow_succ]; omega, ?_, by omega⟩
    rw [h3, hr, ha, hb, hs]; ring
  · have : i.val = 14 := by scalar_tac
    rw [this] at h3
    exact spec.ret (by rw [h3]; simp [brv])
theorem brv_ne {e a b : ℕ} (ha : a < 2 ^ e) (hb : b < 2 ^ e) (h : a ≠ b) : brv e a ≠ brv e b :=
  fun e' => h (by rw [← brv_brv ha, e', brv_brv hb])
theorem array_set {N : Usize} (a : Array U64 N) (i : Usize) (v : U64) (h : i.val < N.val) (j : ℕ) :
    (a.set i v).val[j]! = if j = i.val then v else a.val[j]! := by
  have := a.property
  split_ifs with e
  · simp [e, List.getElem!_eq_getElem?_getD, List.getElem?_set, this, h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set, Ne.symm e]
theorem tables_loop (p psi : U64) (range : 2 ^ 33 < p.val ∧ p.val < 2 ^ 61) (r q) :
    Ntt.new_loop0 p psi r q 1#u64 0#usize ⦃ y => y.2.2.val = ((psi.val : ZMod p.val) ^ 2 ^ 14).val ∧ ∀ j < 2 ^ 14,
      (y.1.val[brv 14 j]!).val = ((psi.val : ZMod p.val) ^ j).val ∧
      (y.2.1.val[brv 14 j]!).val = ((psi.val : ZMod p.val) ^ j).val * 2 ^ 64 / p.val ⦄ := by
  haveI : Fact (1 < p.val) := ⟨by omega⟩
  have hn := n_val
  unfold Ntt.new_loop0
  refine loop.spec_decr_nat (fun x => 16384 - x.2.2.2.val) (fun x => x.2.2.2.val ≤ 16384 ∧
    x.2.2.1.val = ((psi.val : ZMod p.val) ^ x.2.2.2.val).val ∧ ∀ j < x.2.2.2.val,
      (x.1.val[brv 14 j]!).val = ((psi.val : ZMod p.val) ^ j).val ∧
      (x.2.1.val[brv 14 j]!).val = ((psi.val : ZMod p.val) ^ j).val * 2 ^ 64 / p.val) _ _ _ ?_
    ⟨by simp, by simp [ZMod.val_one], by simp⟩
  rintro ⟨r, q, w, e⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [Ntt.new_loop0.body]
  split_ifs with c
  · have lt : e.val < 16384 := by scalar_tac
    have wl : w.val < p.val := h2 ▸ ZMod.val_lt _
    obtain ⟨i, ei, hi⟩ := spec_imp_exists (reversed_spec e)
    have il : i.val < 16384 := hi ▸ brv_lt 14 _
    simp only [ei, bind_tc_ok, Std.lift]
    step as ⟨a, ha⟩
    refine spec_bind (quotient_spec w p wl) fun u hu => ?_
    step as ⟨b, hb⟩
    have c1 : (UScalar.cast .U128 w).val = w.val := by scalar_tac
    have c2 : (UScalar.cast .U128 psi).val = psi.val := by scalar_tac
    have c3 : (UScalar.cast .U128 p).val = p.val := by scalar_tac
    have big : w.val * psi.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (by scalar_tac) (by scalar_tac)
    refine spec_bind (U128.mul_spec (by rw [c1, c2]; scalar_tac)) fun m hm => ?_
    step as ⟨z, hz⟩
    step as ⟨e', he⟩
    rw [c3, hm, c1, c2] at hz
    have zl : z.val < p.val := hz ▸ Nat.mod_lt _ (by omega)
    refine ⟨by omega, ?_, fun j hj => ?_, by omega⟩
    · rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (zl.trans (by scalar_tac)), hz, he, pow_succ, ZMod.val_mul, ← h2,
        ZMod.val_natCast, Nat.mul_mod_mod]
    · rw [ha, hb, array_set _ _ _ il, array_set _ _ _ il, hi]
      by_cases ej : j = e.val
      · simp [ej, hu, h2]
      · rw [if_neg (brv_ne (by omega) (by omega) ej), if_neg (brv_ne (by omega) (by omega) ej)]
        exact h3 j (by omega)
  · have : e.val = 16384 := by scalar_tac
    rw [this] at h2 h3
    exact spec.ret ⟨h2, h3⟩
theorem inverse_loop (p : U64) (split : p.val % 2 ^ 15 = 1) : Ntt.new_loop1 p p 0#i32 ⦃ r => r.val * p.val % 2 ^ 64 = 1 ⦄ := by
  unfold Ntt.new_loop1
  refine loop.spec_decr_nat (fun x => (5 - x.2.val).toNat) (fun x => 0 ≤ x.2.val ∧ x.2.val ≤ 5 ∧
    (1 - x.1.val * p.val : ZMod (2 ^ 64)) = (1 - p.val * p.val) ^ 2 ^ x.2.val.toNat) _ _ _ ?_ (by simp)
  rintro ⟨v, i⟩ ⟨h0, h1, h2⟩
  dsimp only at h0 h1 h2
  simp only [Ntt.new_loop1.body, Std.lift, bind_tc_ok]
  split_ifs with c
  · have lt : i.val < 5 := by scalar_tac
    step as ⟨j, hj⟩
    refine ⟨by omega, by omega, ?_, by omega⟩
    have cast (n : ℕ) : ((n % 18446744073709551616 : ℕ) : ZMod (2 ^ 64)) = n := ZMod.natCast_mod n (2 ^ 64)
    have le : (core.num.U64.wrapping_mul p v).val ≤ 18446744073709551616 := by scalar_tac
    have zero : ((18446744073709551616 : ℕ) : ZMod (2 ^ 64)) = 0 := ZMod.natCast_self (2 ^ 64)
    rw [show j.val.toNat = i.val.toNat + 1 by omega, show 2 ^ (i.val.toNat + 1) = 2 ^ i.val.toNat * 2 from pow_succ _ _, pow_mul, ← h2, core.num.U64.wrapping_mul_val_eq, size64, cast,
      core.num.U64.wrapping_sub_val_eq, size64, Nat.cast_mul, cast, Nat.cast_add, Nat.cast_sub le, zero,
      core.num.U64.wrapping_mul_val_eq, size64, cast]
    have two : (((2#u64 : U64).val : ℕ) : ZMod (2 ^ 64)) = 2 := rfl
    rw [two]; push_cast; ring
  · have e : i.val = 5 := by scalar_tac
    refine spec.ret ?_
    obtain ⟨t, ht⟩ : ∃ t, p.val = 2 ^ 15 * t + 1 := ⟨p.val / 2 ^ 15, by omega⟩
    have z : (2 : ZMod (2 ^ 64)) ^ 64 = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ 64)
    have : ((v.val * p.val : ℕ) : ZMod (2 ^ 64)) = ((1 : ℕ) : ZMod (2 ^ 64)) := by
      have f : (1 - p.val * p.val : ZMod (2 ^ 64)) = 2 ^ 2 * (-(2 ^ 14 * t * (2 ^ 14 * t + 1))) := by rw [ht]; push_cast; ring
      rw [e, f, mul_pow, ← pow_mul, show 2 * 2 ^ (5 : ℤ).toNat = 64 from rfl, z, zero_mul] at h2
      push_cast; linear_combination -h2
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
theorem ntt_new (p psi : U64) (range : 2 ^ 33 < p.val ∧ p.val < 2 ^ 61) (split : p.val % 2 ^ 15 = 1)
    (root : (psi.val : ZMod p.val) ^ 2 ^ 14 = -1) : Ntt.new p psi ⦃ t => NttIs t p.val psi.val ⦄ := by
  have hn := n_val
  have cn : (UScalar.cast .U64 ring.N).val = 16384 := by rw [usize_cast_u64, hn]
  unfold Ntt.new
  simp only [Std.lift, bind_tc_ok]
  step as ⟨a, ha, _⟩
  have a' : a.val = 2 ^ 61 := by rw [ha]; simp [U64.size, U64.numBits]
  step
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step
  refine spec_bind (tables_loop p psi range _ _) ?_
  rintro ⟨r, q, w⟩ ⟨h1, h2⟩
  simp only [Std.uncurry_apply_pair]
  step as ⟨d, hd⟩
  have e : w = d := UScalar.eq_of_val_eq (by
    obtain ⟨m, hm⟩ : ∃ m, p.val = m + 1 := ⟨p.val - 1, by omega⟩
    dsimp only at h1
    rw [h1, root, hd]; rw [hm]; simp [ZMod.val_neg_one])
  step
  refine spec_bind (inverse_loop p split) fun v hv => spec.ret ⟨rfl, ⟨range.1, range.2, by omega⟩, root, hv, fun k hk => ?_, fun k hk => ?_⟩
  · simpa only [brv_brv hk] using (h2 _ (brv_lt 14 k)).1
  · simpa only [brv_brv hk] using (h2 _ (brv_lt 14 k)).2

variable {t : Ntt} {p : ℕ} {psi : ZMod p} (h : NttIs t p psi)
include h
theorem NttIs.rootAt {k : ℕ} (hk : k < 2 ^ 14) : Root p t.roots.val[k]! t.quotients.val[k]! (rootAt psi k) := by
  haveI : NeZero p := ⟨by have := h.range.1; omega⟩
  refine ⟨h.roots k hk ▸ ZMod.val_lt _, ?_, by rw [h.quotients k hk, h.roots k hk]⟩
  rw [h.roots k hk, ZMod.natCast_zmod_val]; rfl
theorem three_spec (k k0 k1 : Usize) (hk : k.val < 2 ^ 14 ∧ k0.val < 2 ^ 14 ∧ k1.val < 2 ^ 14) :
    Ntt.three ⟨t.prime, t.inverse, t.roots, t.quotients⟩ k k0 k1 ⦃ w => Roots p w (rootAt psi k) (rootAt psi k0) (rootAt psi k1) ⦄ := by
  unfold Ntt.three
  simp only [index_at _ k (N := 16384#usize) hk.1, index_at _ k0 (N := 16384#usize) hk.2.1, index_at _ k1 (N := 16384#usize) hk.2.2,
    bind_tc_ok]
  exact spec.ret ⟨_, _, _, _, _, _, rfl, h.rootAt hk.1, h.rootAt hk.2.1, h.rootAt hk.2.2⟩
theorem ntt_add (a b : U64) (ha : a.val < p) (hb : b.val < p) :
    Ntt.add t a b ⦃ r => r.val < p ∧ (r.val : ZMod p) = a.val + b.val ⦄ := by
  unfold Ntt.add
  simp only [Std.lift, bind_tc_ok]
  have := h.prime
  exact spec_mono (less_near h.prime h.range.2.1 (c := 1) (add_near h.prime h.range.2.1 ⟨ha, rfl⟩ ⟨hb, rfl⟩ (by omega))
    (by omega) (by omega) (by omega)) fun r hr => hr.mono (by omega)
theorem reduce_spec (x : U128) (hx : x.val < 2 ^ 65 * p) :
    Ntt.reduce t x ⦃ r => r.val < p ∧ (r.val : ZMod p) * 2 ^ 64 = x.val ⦄ := by
  have hp := h.prime
  have small := h.range.2.1
  have pos := h.range.1
  unfold Ntt.reduce
  simp only [Std.lift, bind_tc_ok]
  step as ⟨s, hs, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hs
  generalize hm : core.num.U64.wrapping_mul (UScalar.cast .U64 x) t.inverse = m
  have ml : m.val < 2 ^ 64 := by scalar_tac
  have low : m.val * p % 2 ^ 64 = x.val % 2 ^ 64 := by
    rw [← hm, core.num.U64.wrapping_mul_val_eq, size64, UScalar.cast_val_eq, show 18446744073709551616 = 2 ^ 64 from rfl,
      Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, h.inverse, mul_one, Nat.mod_mod]
    exact Nat.mod_mod _ _
  have cs : (UScalar.cast .U64 s).val = x.val / 2 ^ 64 := by
    rw [UScalar.cast_val_eq, hs]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  refine spec_bind (high_spec m t.prime) fun g hg => ?_
  rw [hp] at hg
  have mp : m.val * p < 2 ^ 64 * p := Nat.mul_lt_mul_of_pos_right ml (by omega)
  have e1 := wadd (UScalar.cast .U64 s) t.prime (by omega)
  have e2 := wsub (core.num.U64.wrapping_add (UScalar.cast .U64 s) t.prime) g (by omega)
  generalize core.num.U64.wrapping_sub _ g = u at *
  have key : u.val * 2 ^ 64 + m.val * p = x.val + 2 ^ 64 * p := by omega
  have nu : Near' p (3 * p) u u.val := ⟨by omega, rfl⟩
  refine spec_bind (mul_prime hp small 2#u64 (by decide)) fun m2 h2 => ?_
  refine spec_bind (less_near hp small (c := 2) nu h2 (by omega) (by omega)) fun a ha => ?_
  refine spec_mono (less_near hp small (c := 1) ha (by omega) (by omega) (by omega)) fun r hr => ⟨by have := hr.1; omega, ?_⟩
  have := congrArg (Nat.cast : ℕ → ZMod p) key
  rw [hr.2]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, mul_zero, mul_zero, add_zero, add_zero,
    Nat.cast_pow, Nat.cast_ofNat] at this
  exact this
theorem scale_spec (a : Slice U64) (f : U64) (hf : f.val < p) :
    Ntt.scale t a f ⦃ r => Loose p p r.val a.val.length fun i => (a.val[i]!).val * f.val ⦄ := by
  have hp := h.prime
  unfold Ntt.scale Ntt.scale_loop
  refine spec_bind (quotient_spec f t.prime (by omega)) fun q hq => ?_
  refine range_loop _ a.val.length (fun i (s : Slice U64) => Done (fun n u => Near' p p u ((a.val[n]!).val * f.val)) a.val i s.val)
    _ _ _ (by simp) (by simp) .start ?_ ?_
  · intro i it it' s lt e d
    have := d.1
    simp only [Ntt.scale_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_at s i (by omega), d.2.2 _ le_rfl]
    refine spec_bind (times_spec hp h.range.2.1 rfl ⟨hf, rfl, hp ▸ hq⟩) fun u hu => ?_
    refine spec_bind (less_near hp h.range.2.1 (c := 1) hu (by omega) (by omega) (by omega)) fun v hv => ?_
    rw [slice_put s i _ (by omega), bind_tc_ok]
    exact spec.ret ⟨_, rfl, d.set lt (hv.mono (by omega))⟩
  · intro it s e d
    simp only [Ntt.scale_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ?_
    exact ⟨s, rfl, d.1, d.2.1⟩
end Refine.MoulinUnaided.Ring
