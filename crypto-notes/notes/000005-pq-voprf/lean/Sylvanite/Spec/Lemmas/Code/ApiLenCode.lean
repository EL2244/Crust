import Sylvanite.Spec.Code.ApiLenCode
/-!
For a `Tame` suite, the code's sizes of ciphertexts, keys, requests and responses do not overflow and are those of the
specification.
-/
open Aeneas Aeneas.Std sylvanite_core Result
namespace Sylvanite.Impl.Api

private theorem mul_spec (a b : Usize) {A B : ℕ} (ha : a.val ≤ A) (hb : b.val ≤ B)
    (h : A * B < 2 ^ 32 := by decide) : (a * b : Result Usize) ⦃ r => r.val = a.val * b.val ∧ r.val ≤ A * B ⦄ := by
  have := Nat.mul_le_mul ha hb
  step as ⟨r, e⟩
  exact ⟨e, by omega⟩

private theorem words_spec (b n : Usize) {N : ℕ} (hb : b.val ≤ 64) (hn : n.val ≤ N)
    (h : N ≤ 2 ^ 25 := by decide) : sizes.words b n ⦃ r => r.val = wordsN b n ∧ r.val ≤ N ⦄ := by
  have := Nat.mul_le_mul hn hb
  unfold sizes.words wordsN
  step as ⟨i, e⟩
  step as ⟨j, e'⟩
  step as ⟨r, e''⟩
  rw [e'', e', e]; exact ⟨rfl, by omega⟩

variable {s : params.Suite} (h : Tame s)
include h

theorem ct_len_spec : sizes.ct_len s ⦃ r => r.val = ctN s ∧ r.val ≤ 2 ^ 23 ⦄ := by
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩, -⟩ := h
  unfold sizes.ct_len ctN
  step with mul_spec _ _ c1 c2 as ⟨a1, e1, l1⟩
  step with mul_spec _ _ l1 c4 as ⟨a2, e2, l2⟩
  step with words_spec _ _ b1 l2 as ⟨a3, e3, l3⟩
  step with mul_spec _ _ c1 c3 as ⟨a4, e4, l4⟩
  step with mul_spec _ _ l4 c4 as ⟨a5, e5, l5⟩
  step with words_spec _ _ b2 l5 as ⟨a6, e6, l6⟩
  step as ⟨a7, e7⟩
  step as ⟨a8, e8⟩
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6]; omega

theorem body_len_spec : sizes.body_len s ⦃ r => r.val = bodyN s ∧ r.val ≤ 2 ^ 24 ⦄ := by
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩, -⟩ := h
  unfold sizes.body_len bodyN params.HW
  step with mul_spec _ _ c5 c3 as ⟨tm, e0, l0⟩
  step with mul_spec _ _ c2 c3 as ⟨a1, e1, l1⟩
  step with mul_spec _ _ l1 c4 as ⟨a2, e2, l2⟩
  step with words_spec _ _ b3 l2 as ⟨a3, e3, l3⟩
  step as ⟨x1, f1⟩
  step with mul_spec _ _ c2 l0 as ⟨a4, e4, l4⟩
  step with mul_spec _ _ l4 c4 as ⟨a5, e5, l5⟩
  step with words_spec _ _ b3 l5 as ⟨a6, e6, l6⟩
  step as ⟨x2, f2⟩
  step with mul_spec _ _ c3 l0 as ⟨a7, e7, l7⟩
  step with mul_spec _ _ l7 c4 as ⟨a8, e8, l8⟩
  step with words_spec _ _ b3 l8 as ⟨a9, e9, l9⟩
  step as ⟨x3, f3⟩
  step as ⟨x4, f4⟩
  rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9]; omega

theorem client_fixed_spec : sizes.client_fixed s ⦃ r => r.val = clientN s ∧ r.val ≤ 2 ^ 24 ⦄ := by
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩,
    ⟨d1, d2, d3, d4, d5, d6⟩, -⟩ := h
  unfold sizes.client_fixed clientN params.HW
  step as ⟨x0, f0⟩
  step as ⟨d, ed⟩
  have ld : d.val ≤ 2048 := by omega
  step with mul_spec _ _ d3 ld as ⟨a1, e1, l1⟩
  step with words_spec _ _ b3 l1 as ⟨a2, e2, l2⟩
  step as ⟨x1, f1⟩
  step with words_spec _ _ b4 c7 as ⟨a3, e3, l3⟩
  step as ⟨x2, f2⟩
  step with words_spec _ _ b5 c8 as ⟨a4, e4, l4⟩
  step as ⟨x3, f3⟩
  step as ⟨y, ey⟩
  have ly : y.val ≤ 32 := by omega
  step with words_spec _ _ b3 ly as ⟨a5, e5, l5⟩
  step with mul_spec _ _ d4 l5 as ⟨a6, e6, l6⟩
  step as ⟨x4, f4⟩
  step with mul_spec _ _ c6 ld as ⟨a7, e7, l7⟩
  step with words_spec _ _ b3 l7 as ⟨a8, e8, l8⟩
  step as ⟨x5, f5⟩
  step as ⟨x6, f6⟩
  step as ⟨z, ez⟩
  have lz : z.val ≤ 8192 := by omega
  step with mul_spec _ _ d2 lz as ⟨a9, e9, l9⟩
  step with words_spec _ _ b3 l9 as ⟨a10, e10, l10⟩
  step as ⟨x7, f7⟩
  step as ⟨x8, f8⟩
  rw [← f0, ← ed, ← e1, ← e2, ← e3, ← e4, ← ey, ← e5, ← e6, ← e7, ← e8, ← ez, ← e9, ← e10]; omega

theorem key_fixed_spec : sizes.key_fixed s ⦃ r => r.val = keyN s ∧ r.val ≤ 2 ^ 28 ⦄ := by
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩, -,
    d0, d1, d2, d3, d4, d5, d6⟩ := h
  unfold sizes.key_fixed keyN params.HW
  step as ⟨x0, f0⟩
  step as ⟨d, ed⟩
  have ld : d.val ≤ 2048 := by omega
  step as ⟨x1, f1⟩
  step as ⟨q, eq⟩
  have lq : q.val ≤ 4096 := by omega
  step as ⟨x2, f2⟩
  step as ⟨x3, f3⟩
  step as ⟨x4, f4⟩
  step as ⟨x5, f5⟩
  have l5 : x5.val ≤ 4096 := by
    have := Nat.div_le_self x4.val s.pk.k.val
    omega
  step with mul_spec _ _ d4 l5 as ⟨a1, e1, l1⟩
  step as ⟨o, eo⟩
  have lo : o.val ≤ 2 ^ 17 := by omega
  step with mul_spec _ _ d3 ld as ⟨a2, e2, l2⟩
  step with words_spec _ _ b3 l2 as ⟨a3, e3, l3⟩
  step as ⟨x6, f6⟩
  step with words_spec _ _ b6 c9 as ⟨a4, e4, l4⟩
  step as ⟨x7, f7⟩
  step with mul_spec _ _ d4 lq as ⟨a5, e5, l5⟩
  step with words_spec _ _ b3 l5 as ⟨a6, e6, l6⟩
  step as ⟨x8, f8⟩
  step as ⟨x9, f9⟩
  step with mul_spec _ _ d2 lo as ⟨a7, e7, l7⟩
  step with words_spec _ _ b3 l7 as ⟨a8, e8, l8⟩
  step as ⟨x10, f10⟩
  step as ⟨x11, f11⟩
  have g : x4.val = q.val - d.val + s.pk.k.val - 1 := by omega
  rw [← f0, ← ed, ← f1, ← eq, ← g, ← f5, ← e1, ← eo, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8]; omega

theorem min_pk_spec : sizes.min_public_key s ⦃ r => r.val = (sizesN s).minPk ∧ r.val ≤ 2 ^ 29 ⦄ := by
  unfold sizes.min_public_key
  step with body_len_spec h as ⟨a, e, l⟩
  step as ⟨x, f⟩
  step with key_fixed_spec h as ⟨b, e', l'⟩
  step as ⟨y, f'⟩
  simp only [sizesN]; omega

theorem max_pk_spec : sizes.max_public_key s ⦃ r => r.val = (sizesN s).maxPk ⦄ := by
  unfold sizes.max_public_key params.DIGEST_BYTES
  step with min_pk_spec h as ⟨a, e, l⟩
  obtain ⟨-, -, -, -, -, d2, -, -, -, d6⟩ := h
  step as ⟨x, f⟩
  have lx : x.val ≤ 8192 := by omega
  step with mul_spec _ _ lx d6 as ⟨b, e', l'⟩
  step as ⟨y, f'⟩
  simp only [sizesN] at *; rw [← f]; omega

theorem min_req_spec : sizes.min_request s ⦃ r => r.val = (sizesN s).minReq ∧ r.val ≤ 2 ^ 28 ⦄ := by
  unfold sizes.min_request
  step with ct_len_spec h as ⟨a, e, l⟩
  step with client_fixed_spec h as ⟨b, e', l'⟩
  step as ⟨y, f'⟩
  simp only [sizesN]; omega

theorem max_req_spec : sizes.max_request s ⦃ r => r.val = (sizesN s).maxReq ⦄ := by
  unfold sizes.max_request params.DIGEST_BYTES
  step with min_req_spec h as ⟨a, e, l⟩
  obtain ⟨-, -, ⟨-, d2, -, -, -, d6⟩, -⟩ := h
  step as ⟨x, f⟩
  have lx : x.val ≤ 8192 := by omega
  step with mul_spec _ _ lx d6 as ⟨b, e', l'⟩
  step as ⟨y, f'⟩
  simp only [sizesN] at *; rw [← f]; omega

theorem resp_spec : sizes.response s ⦃ r => r.val = (sizesN s).resp ⦄ := by
  have := h.2.1.2.2.2.2.2.2.2.2.2
  unfold sizes.response params.DIGEST_BYTES params.FP_BYTES
  step as ⟨x, f⟩
  split <;> step as ⟨y, f'⟩ <;> simp only [sizesN, *, if_true, if_false]

end Sylvanite.Impl.Api
