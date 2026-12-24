import Mathlib.FieldTheory.Finite.Basic
import Sylvanite.Proof.Impl.Zq
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {z : zq.Zq} {q : ℕ}

theorem acc0_rep (q : ℕ) : Acc.Rep q zq.ACC0 0 0 := by
  unfold zq.ACC0; constructor <;> simp [accVal]

theorem Acc.Rep.mono {s : zq.Acc} {n m : ℕ} {v : ZMod q} (h : Acc.Rep q s n v) (hn : n ≤ m) :
    Acc.Rep q s m v :=
  have := Nat.mul_le_mul_right (accB q) hn
  ⟨h.lo.trans this, h.mid.trans this, h.hi.trans this, h.val⟩

/-- Adding the two halves of a product when q < 2^32. -/
theorem Acc.Rep.step_small {s : zq.Acc} {n : ℕ} {v : ZMod q} (h : Acc.Rep q s n v) (hs : q < 2 ^ 32)
    {lo mid : U64} {p : ℕ} (hp : p < 2 ^ 64) (h1 : lo.val = s.lo.val + p % 2 ^ 32)
    (h2 : mid.val = s.mid.val + p / 2 ^ 32) : Acc.Rep q ⟨lo, mid, s.hi⟩ (n + 1) (v + p) := by
  obtain ⟨a, b, c, d⟩ := h
  simp only [accB, accVal, hs, if_true] at a b c d
  constructor <;> simp only [accB, accVal, hs, if_true]
  · omega
  · omega
  · exact c.trans (Nat.mul_le_mul_right _ (Nat.le_succ n))
  · rw [← d, ← Nat.cast_add]; congr 1; omega

/-- Adding x + y 2^24 + w 2^48 when q ≥ 2^32. -/
theorem Acc.Rep.step_big {s : zq.Acc} {n : ℕ} {v : ZMod q} (h : Acc.Rep q s n v) (hs : ¬ q < 2 ^ 32)
    {lo mid hi : U64} {x y w : ℕ} (k : ℕ) (hx : x ≤ k * (2 ^ 24 - 1) ^ 2) (hy : y ≤ k * (2 ^ 24 - 1) ^ 2)
    (hw : w ≤ k * (2 ^ 24 - 1) ^ 2) (h1 : lo.val = s.lo.val + x) (h2 : mid.val = s.mid.val + y)
    (h3 : hi.val = s.hi.val + w) :
    Acc.Rep q ⟨lo, mid, hi⟩ (n + k) (v + (x + y * 2 ^ 24 + w * 2 ^ 48 : ℕ)) := by
  obtain ⟨a, b, c, d⟩ := h
  simp only [accB, accVal, hs, if_false] at a b c d
  constructor <;> simp only [accB, accVal, hs, if_false]
  · omega
  · omega
  · omega
  · rw [← d, ← Nat.cast_add]; congr 1; omega

theorem Acc.Rep.small {s : zq.Acc} {n : ℕ} {v : ZMod q} (h : Acc.Rep q s n v) (hs : q < 2 ^ 32) :
    s.lo.val ≤ n * (2 ^ 32 - 1) ∧ s.mid.val ≤ n * (2 ^ 32 - 1) := by
  obtain ⟨a, b, c, d⟩ := h
  simp only [accB, hs, if_true] at a b c d
  exact ⟨a, b⟩

theorem Acc.Rep.big {s : zq.Acc} {n : ℕ} {v : ZMod q} (h : Acc.Rep q s n v) (hs : ¬ q < 2 ^ 32) :
    s.lo.val ≤ n * (2 ^ 24 - 1) ^ 2 ∧ s.mid.val ≤ n * (2 ^ 24 - 1) ^ 2 ∧ s.hi.val ≤ n * (2 ^ 24 - 1) ^ 2 := by
  obtain ⟨a, b, c, d⟩ := h
  simp only [accB, hs, if_false] at a b c d
  exact ⟨a, b, c⟩

@[step]
theorem mac_spec (h : Zq.WF z q) {s : zq.Acc} {n : ℕ} {v : ZMod q} (hs : Acc.Rep q s (2 * n) v)
    (hn : n < 2 ^ 15) (a b : U64) (ha : a.val < q) (hb : b.val < q) :
    z.mac s a b ⦃ r => Acc.Rep q r (2 * (n + 1)) (v + a.val * b.val) ⦄ := by
  unfold zq.Zq.mac sylvanite_ct.wasm_barrier64
  simp only [bind_tc_ok]
  have := h.lt; have := u64_max
  split
  · rename_i hq
    have hq := h.small.1 hq
    have := hs.small hq
    step with m32_spec as ⟨i, hi⟩
    step with m32_spec as ⟨j, hj⟩
    step with mul_spec' i j (2 ^ 32 - 1) (2 ^ 32 - 1) as ⟨p, hp, _⟩
    step with m32_spec as ⟨pl, hpl⟩
    step as ⟨lo, hlo⟩
    step with shr_spec 32 as ⟨ph, hph⟩
    step as ⟨mid, hmid⟩
    have := (hs.step_small hq (u64_lt p) (hpl ▸ hlo) (hph ▸ hmid)).mono (m := 2 * (n + 1)) (by omega)
    rwa [hp, show i.val = a.val by omega, show j.val = b.val by omega, Nat.cast_mul] at this
  · rename_i hq
    have hq : ¬ q < 2 ^ 32 := fun e => hq (h.small.2 e)
    have := hs.big hq
    step with m24_spec as ⟨a0, ha0⟩
    step with shr_spec 24 as ⟨i, hi⟩
    step with m32_spec as ⟨a1, ha1⟩
    step with m24_spec as ⟨b0, hb0⟩
    step with shr_spec 24 as ⟨j, hj⟩
    step with m32_spec as ⟨b1, hb1⟩
    step with mul_spec' a0 b0 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p0, hp0, _⟩
    step as ⟨lo, hlo⟩
    step with mul_spec' a0 b1 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p1, hp1, _⟩
    step as ⟨m, hm⟩
    step with mul_spec' a1 b0 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p2, hp2, _⟩
    step as ⟨mid, hmid⟩
    step with mul_spec' a1 b1 (2 ^ 24 - 1) (2 ^ 24 - 1) as ⟨p3, hp3, _⟩
    step as ⟨hi, hhi⟩
    have := hs.step_big hq (y := p1.val + p2.val) (mid := mid) 2 (by omega) (by omega) (by omega) hlo
      (by omega) hhi
    rw [Nat.mul_succ]
    convert this using 2
    rw [← Nat.cast_mul, show a.val = a0.val + a1.val * 2 ^ 24 by omega,
      show b.val = b0.val + b1.val * 2 ^ 24 by omega, hp0, hp1, hp2, hp3]
    congr 1; ring

theorem shl_spec (n : ℕ) (x : U64) (k : I32) (h0 : k.val = n) (h1 : n < 64) (hx : x.val * 2 ^ n < 2 ^ 64) :
    x <<< k ⦃ r => r.val = x.val * 2 ^ n ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, show k.val.toNat = n by omega, Nat.mod_eq_of_lt]
  simpa [U64.size, U64.numBits] using hx

theorem and_spec' (n : ℕ) (x m : U64) (hm : m.val = 2 ^ n - 1) :
    lift (x &&& m) ⦃ r => r.val = x.val % 2 ^ n ⦄ := by
  simp only [lift, WP.spec_ok, UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod]

@[step]
theorem fin_spec (h : Zq.WF z q) {s : zq.Acc} {n : ℕ} {v : ZMod q} (hs : Acc.Rep q s n v)
    (hn : n ≤ 2 ^ 16) : z.fin s ⦃ r => r.val < q ∧ (r.val : ZMod q) = v ⦄ := by
  unfold zq.Zq.fin
  have := h.lt; have := u64_max; have hv := hs.val
  split
  · rename_i hq
    have hq := h.small.1 hq
    have := hs.small hq
    step with redc_spec h as ⟨i, hi, hi'⟩
    step as ⟨j, hj⟩
    step with mul_tw_spec h h.t32 as ⟨r, hr, hr'⟩
    refine ⟨hr, ?_⟩
    simp only [accVal, hq, if_true] at hv
    rw [hr', hj, ← hv]; push_cast; linear_combination hi'
  · rename_i hq
    have hq : ¬ q < 2 ^ 32 := fun e => hq (h.small.2 e)
    have := hs.big hq
    step with and_spec' 8 as ⟨m0, hm0⟩
    step with shl_spec 24 as ⟨i1, hi1⟩
    step as ⟨l, hl⟩
    step with shr_spec 8 as ⟨m1, hm1⟩
    step with and_spec' 16 as ⟨h0, hh0⟩
    step with shl_spec 16 as ⟨i4, hi4⟩
    step as ⟨m, hm⟩
    step with redc_spec h as ⟨i5, hi5, e5⟩
    step as ⟨u, hu⟩
    step with shr_spec 16 as ⟨h1, hh1⟩
    step with redc_spec h as ⟨i7, hi7, e7⟩
    step as ⟨i8, hi8⟩
    step with mul_tw_spec h h.t64 as ⟨r, hr, hr'⟩
    refine ⟨hr, ?_⟩
    simp only [accVal, hq, if_false] at hv
    rw [show s.lo.val + s.mid.val * 2 ^ 24 + s.hi.val * 2 ^ 48 = l.val + m.val * 2 ^ 32 + h1.val * 2 ^ 64 by
      omega] at hv
    rw [hu] at e7
    rw [hr', hi8, ← hv]; push_cast at *; linear_combination 2 ^ 32 * e7 + e5

@[step]
theorem mul_spec (h : Zq.WF z q) (a b : U64) (ha : a.val < q) (hb : b.val < q) :
    z.mul a b ⦃ r => r.val < q ∧ (r.val : ZMod q) = a.val * b.val ⦄ := by
  unfold zq.Zq.mul
  step with mac_spec h (n := 0) (acc0_rep q) as ⟨s, hs⟩
  step with fin_spec h hs as ⟨r, h1, h2⟩
  exact ⟨h1, by rw [h2, zero_add]⟩

@[step]
theorem pow_spec (h : Zq.WF z q) (a e : U64) (ha : a.val < q) :
    z.pow a e ⦃ r => r.val < q ∧ (r.val : ZMod q) = (a.val : ZMod q) ^ e.val ⦄ := by
  unfold zq.Zq.pow zq.Zq.pow_loop
  apply loop.spec_decr_nat (fun (p : U64 × U64 × U64) => p.2.2.val)
    (fun p => p.1.val < q ∧ p.2.1.val < q ∧
      (p.1.val : ZMod q) * (p.2.1.val : ZMod q) ^ p.2.2.val = (a.val : ZMod q) ^ e.val)
  · rintro ⟨r, x, k⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold zq.Zq.pow_loop.body
    split
    · have hk : 0 < k.val := by scalar_tac
      step with and_spec' 1 as ⟨i, hi⟩
      have : (if i = 1#u64 then z.mul r x else Result.ok r) ⦃ r1 => r1.val < q ∧
          (r1.val : ZMod q) = r.val * (x.val : ZMod q) ^ (k.val % 2) ⦄ := by
        split
        · step with mul_spec h as ⟨r1, a1, a2⟩
          exact ⟨a1, by rw [a2, show k.val % 2 = 1 by scalar_tac, pow_one]⟩
        · simp only [WP.spec_ok]
          exact ⟨h1, by rw [show k.val % 2 = 0 by scalar_tac, pow_zero, mul_one]⟩
      step with this as ⟨r1, a1, a2⟩
      step with mul_spec h as ⟨x1, b1, b2⟩
      step with shr_spec 1 as ⟨k1, hk1⟩
      refine ⟨a1, b1, ?_, by omega⟩
      rw [a2, b2, ← h3, ← sq, ← pow_mul, mul_assoc, ← pow_add]
      congr 2; omega
    · simp only [WP.spec_ok]
      rw [show k.val = 0 by scalar_tac, pow_zero, mul_one] at h3
      exact ⟨h1, h3⟩
  · have := h.gt
    exact ⟨by simp; omega, ha, by simp⟩

/-- For prime q, inv is the field inverse (and maps 0 to 0). -/
@[step]
theorem inv_spec [Fact q.Prime] (h : Zq.WF z q) (a : U64) (ha : a.val < q) :
    z.inv a ⦃ r => r.val < q ∧ (r.val : ZMod q) = (a.val : ZMod q)⁻¹ ⦄ := by
  unfold zq.Zq.inv
  have := h.gt; have := h.q_eq
  step as ⟨i, hi, _⟩
  step with pow_spec h as ⟨r, h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [h2]
  by_cases h0 : (a.val : ZMod q) = 0
  · rw [h0, inv_zero, zero_pow (by omega)]
  · apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show i.val + 1 = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h0

end Sylvanite.Impl
