import Refine.GlazeJoined.Proof.Nonce.Words
/-! # Quotients by a reciprocal -/
noncomputable section
namespace Refine.GlazeJoined.Fast
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec read)
open Glaze (Flow Runs Words64 Ints Vec ip rounded roundedUp)
open Glaze.Fx Glaze.Nm Rust.Scalar

/-- The fraction c / d, with its whole part and 128 bits of the rest. -/
def IsRatio (r : nonce.Ratio) (c d : ℕ) : Prop := r.c.val = c ∧ r.d.val = d ∧ r.whole.val = c / d ∧ r.part.val = c % d * 2 ^ 128 / d
theorem ratio_new (c d : U128) (hd : 0 < d.val) : nonce.Ratio.new c d ⦃ r => IsRatio r c.val d.val ⦄ := by
  unfold nonce.Ratio.new
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  step with Glaze.wide_div_spec j 0#u128 d (by rw [ej]; exact Nat.mod_lt _ hd) as ⟨k, ek⟩
  exact ⟨rfl, rfl, ei, by rw [ek, ej, Nat.add_zero]⟩
theorem guess_near (m c d : ℕ) (hd : 0 < d) (hm : m < 2 ^ 128) : let g := m * (c / d) + m * (c % d * 2 ^ 128 / d) / 2 ^ 128
    g * d ≤ m * c ∧ m * c < g * d + 2 * d := by
  intro g
  obtain ⟨w, r, hr, rfl⟩ : ∃ w r, r < d ∧ c = d * w + r := ⟨c / d, c % d, Nat.mod_lt _ hd, (Nat.div_add_mod c d).symm⟩
  have e1 : (d * w + r) / d = w := by rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hr, Nat.add_zero]
  have e2 : (d * w + r) % d = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simp only [g, e1, e2]
  generalize hp : r * 2 ^ 128 / d = p
  generalize hh : m * p / 2 ^ 128 = h
  have p1 : p * d ≤ r * 2 ^ 128 := hp ▸ Nat.div_mul_le_self _ _
  have p2 : r * 2 ^ 128 < (p + 1) * d := by rw [← hp, Nat.mul_comm _ d]; exact Nat.lt_mul_div_succ _ hd
  have h1 : h * 2 ^ 128 ≤ m * p := hh ▸ Nat.div_mul_le_self _ _
  have h2 : m * p < (h + 1) * 2 ^ 128 := by rw [← hh, Nat.mul_comm _ (2 ^ 128)]; exact Nat.lt_mul_div_succ _ (by positivity)
  generalize 2 ^ 128 = B at *
  have a : h * d ≤ m * r := Nat.le_of_mul_le_mul_right (c := B) (by nlinarith) (by omega)
  have b : m * r < (h + 2) * d := Nat.lt_of_mul_lt_mul_right (a := B) (by nlinarith)
  constructor <;> nlinarith
theorem ratio_of (r : nonce.Ratio) (c d : ℕ) (h : IsRatio r c d) (hd : 0 < d ∧ d < 2 ^ 126) (x : I64) (hx : |(x.val * c).tdiv d| < 2 ^ 126) :
    r.of x ⦃ y => y.val = (x.val * c).tdiv d ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have b : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := x.hBounds
  unfold nonce.Ratio.of
  simp only [lift, bind_tc_ok]
  step with minus_spec as ⟨s, es⟩
  rw [up128] at es
  have es' : (IScalar.cast .I64 s).val = if x.val < 0 then -1 else 0 := by rw [down64 s (by rw [es]; split <;> norm_num), es]
  generalize IScalar.cast .I64 s = t at es' ⊢
  have vm : (UScalar.cast .U128 (IScalar.hcast .U64 (core.num.I64.wrapping_sub (x ^^^ t) t))).val = x.val.natAbs := by
    rw [c128, IScalar.hcast_val_eq, core.num.I64.wrapping_sub_val_eq, sign_xor es', es']
    rw [show ∀ y : ℤ, y.bmod (2 ^ 64) % 2 ^ UScalarTy.U64.numBits = y % 2 ^ 64 from fun y =>
      (show _ % ((2 ^ 64 : ℕ) : ℤ) = _ from Int.bmod_emod)]
    split_ifs <;> omega
  generalize UScalar.cast .U128 (IScalar.hcast .U64 (core.num.I64.wrapping_sub (x ^^^ t) t)) = m at vm ⊢
  step as ⟨hi, lo, e⟩
  step as ⟨k, ek⟩
  have l := lt128 lo
  have near := guess_near m.val c d hd.1 (lt128 m)
  have eq := abs_tdiv (x.val * c) d (m.val * c) d (by rw [vm, abs_mul]; simp) (by simp)
  rw [eq] at hx
  have hq : m.val * c / d < 2 ^ 126 := by exact_mod_cast hx
  have vh : hi.val = m.val * (c % d * 2 ^ 128 / d) / 2 ^ 128 := by rw [← h4, ← e]; omega
  rw [← vh, ← h3] at near
  have gq : m.val * r.whole.val + hi.val ≤ m.val * c / d := (Nat.le_div_iff_mul_le hd.1).2 near.1
  have vg : (core.num.U128.wrapping_add (core.num.U128.wrapping_mul m r.whole) hi).val = m.val * r.whole.val + hi.val := by
    rw [core.num.U128.wrapping_add_val_eq, core.num.U128.wrapping_mul_val_eq, size128]; omega
  generalize core.num.U128.wrapping_add (core.num.U128.wrapping_mul m r.whole) hi = g at vg ek ⊢
  rw [← vg] at near gq
  have vq : (core.num.U128.wrapping_sub (core.num.U128.wrapping_add g 1#u128) k).val = m.val * c / d := by
    simp only [wsub, core.num.U128.wrapping_add_val_eq, core.num.U128.wrapping_mul_val_eq, size128, h1, h2, Nat.shiftRight_eq_div_pow,
      show (1#u128).val = 1 from rfl] at ek ⊢
    have e : k.val = if m.val * c < g.val * d + d then 1 else 0 := by
      dsimp only at near; generalize m.val * c = A at *; generalize g.val * d = B at *; split_ifs <;> omega
    rw [e]; split_ifs with c1
    · rw [Nat.div_eq_of_lt_le near.1 (by rw [Nat.add_mul]; omega)]; omega
    · rw [show m.val * c / d = g.val + 1 from Nat.div_eq_of_lt_le (by rw [Nat.add_mul]; omega) (by
        dsimp only at near; rw [Nat.add_mul, Nat.add_mul]; omega)] at hq ⊢; omega
  generalize core.num.U128.wrapping_sub (core.num.U128.wrapping_add g 1#u128) k = o at vq ⊢
  have vo : (UScalar.hcast .I128 o).val = (m.val * c / d : ℕ) := by rw [hcastI, vq]; exact bmod128 (by rw [Nat.abs_cast]; omega)
  have st : (IScalar.cast .I128 t).val = if x.val < 0 then -1 else 0 := by rw [up128, es']
  rw [wsub128 _ _ (by rw [sign_xor st, st, vo, abs_lt]; split_ifs <;> omega), sign_xor st, st, vo]
  split_ifs with n
  · rw [show x.val * c = -((m.val * c : ℕ) : ℤ) by rw [vm]; push_cast; rw [abs_of_neg n]; ring, Int.neg_tdiv,
      show ((m.val * c : ℕ) : ℤ).tdiv d = (m.val * c / d : ℕ) from rfl]; ring
  · rw [show x.val * c = ((m.val * c : ℕ) : ℤ) by rw [vm]; push_cast; rw [abs_of_nonneg (by omega)], sub_zero]; rfl

end Refine.GlazeJoined.Fast
