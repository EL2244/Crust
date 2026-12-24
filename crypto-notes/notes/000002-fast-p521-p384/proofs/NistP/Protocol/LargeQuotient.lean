import NistP.Protocol.Lattice
import NistP.Protocol.Ecdsa
import NistP.Protocol.UndecidedProb
import NistP.Protocol.SchnorrSecurity
import NistP.Spec.P384
import NistP.Spec.P521

/-!
# Challenges with a large quotient in Euclid's algorithm

A reduction that works on the top words of its numbers stalls at a large quotient. Such quotients are rare for a uniform challenge: each names a fraction with a small denominator that is
very near `e / n`. No theorem of this file speaks of the method's reduction, which can also miss by a number that is a bit too long.
-/
namespace NistP.Vartime
open Finset Curve Curve.Schnorr

/-- `v e` is `±r` modulo `n` for a number `r ≥ 2^l` whose product with `v` is at most `n / Q`. -/
def LargeQuotient (n e l Q : ℕ) : Prop :=
  ∃ v r : ℕ, 0 < v ∧ 2 ^ l ≤ r ∧ Q * r * v ≤ n ∧ (v * e ≡ r [MOD n] ∨ v * e + r ≡ 0 [MOD n])

/-- STATUS: If a state of Euclid's algorithm on `n` and `e` (one that has its invariant) divides by a remainder `r ≥ 2^l` with a
quotient of at least `Q`, then `v e = ±r` modulo `n` for some `v > 0` with `Q r v ≤ n`. -/
theorem Basis.Inv.largeQuotient {n e B l Q : ℕ} {r : Basis} (h : r.Inv n e B) (hb : 2 ^ l ≤ r.b)
    (hq : Q ≤ r.a / r.b) : LargeQuotient n e l Q := by
  obtain ⟨-, h2, -, -, σ, S, T, hσ, -, ht, -, hT, hn⟩ := h
  refine ⟨T, r.b, hT, hb, ?_, ?_⟩
  · have : Q * r.b ≤ r.a := (Nat.mul_le_mul_right _ hq).trans (Nat.div_mul_le_self _ _)
    nlinarith [Nat.zero_le (r.b * S)]
  · rw [ht] at h2
    rw [← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff]
    push_cast
    rcases hσ with rfl | rfl
    · exact .inl (by simpa using h2)
    · exact .inr (by simpa using h2.neg.add_right r.b)

variable {C : Curve}

/-- STATUS: For a uniform scalar `e` the chance is at most `2 (bits - q - l) / 2^q` that `v e = ±r` modulo `n` for some `v > 0` and
`r ≥ 2^l` with `2^q r v ≤ n`, as at a quotient from `2^q` on in Euclid's algorithm. -/
theorem pr_largeQuotient (l q : ℕ) :
    pr (fun e : C.S => LargeQuotient C.n e.val l (2 ^ q)) ≤ 2 * (C.bits - q - l : ℕ) / 2 ^ q := by
  classical
  let S := ((range (C.bits - q - l)).sigma fun j => Ico (2 ^ j) (2 ^ (j + 1)) ×ˢ Ioc 0 (C.n / (2 ^ q * 2 ^ j)) ×ˢ
    ({1, -1} : Finset C.S)).image fun x : Σ _ : ℕ, ℕ × ℕ × C.S => x.2.2.2 * x.2.2.1 * (x.2.1 : C.S)⁻¹
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_prime.pos
  refine (pr_le_of_subset (S := S) ?_).trans ?_
  · rintro e ⟨v, r, hv, hr, hle, he⟩
    have hr0 : 0 < r := (Nat.two_pow_pos l).trans_le hr
    have hlt : 2 ^ q * 2 ^ l * v < 2 ^ C.bits :=
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)).trans hle).trans_lt (C.n_lt_p.trans C.p_upper)
    have h1 := Nat.pow_log_le_self 2 hv.ne'
    have h2 := Nat.lt_pow_succ_log_self one_lt_two v
    generalize Nat.log 2 v = j at h1 h2
    have hj : q + l + j < C.bits := by
      rw [← Nat.pow_lt_pow_iff_right one_lt_two, pow_add, pow_add]
      exact (Nat.mul_le_mul_left _ h1).trans_lt hlt
    have hvn : v < C.n := by
      rcases (show v ≤ C.n from (Nat.le_mul_of_pos_left _ (by positivity)).trans hle).lt_or_eq with h | rfl
      · exact h
      · have h3 : 2 ^ q * r ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa using hle) hv
        obtain rfl : r = 1 := by have := Nat.two_pow_pos q; nlinarith
        have := C.two_lt_n
        simp only [Nat.ModEq, Nat.mul_mod_right, Nat.mul_add_mod, Nat.zero_mod, Nat.mod_eq_of_lt (show 1 < C.n by omega)] at he
        omega
    have hv0 : (v : C.S) ≠ 0 := (natCast_S_ne_zero_iff hvn).2 hv
    have mem (σ : C.S) (hσ : σ = 1 ∨ σ = -1) (h : (v : C.S) * e = σ * r) : e ∈ S :=
      mem_image.2 ⟨⟨j, v, r, σ⟩, by
        simp only [mem_sigma, mem_range, mem_product, mem_Ico, mem_Ioc, mem_insert, mem_singleton]
        refine ⟨by omega, ⟨h1, h2⟩, ⟨hr0, (Nat.le_div_iff_mul_le (by positivity)).2 (le_trans ?_ hle)⟩, hσ⟩
        rw [mul_left_comm, mul_assoc]; gcongr, by simp only; rw [← h]; field_simp⟩
    rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff] at he
    push_cast at he
    rw [ZMod.natCast_zmod_val] at he
    exact he.elim (fun h => mem 1 (.inl rfl) (by rw [h, one_mul])) fun h => mem (-1) (.inr rfl) (by linear_combination h)
  · rw [ZMod.card, div_le_div_iff₀ hn (by positivity)]
    have : #S * 2 ^ q ≤ 2 * (C.bits - q - l) * C.n := by
      refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
      rw [card_sigma, sum_mul]
      refine (sum_le_card_nsmul _ _ (2 * C.n) fun j _ => ?_).trans (by simp; ring_nf; rfl)
      have h2 : #({1, -1} : Finset C.S) ≤ 2 := card_le_two
      have := Nat.div_mul_le_self C.n (2 ^ q * 2 ^ j)
      rw [card_product, card_product, Nat.card_Ico, Nat.card_Ioc, pow_succ, Nat.mul_two, Nat.add_sub_cancel,
        Nat.sub_zero]
      calc _ ≤ 2 ^ j * (C.n / (2 ^ q * 2 ^ j) * 2) * 2 ^ q := by gcongr
        _ = 2 * (C.n / (2 ^ q * 2 ^ j) * (2 ^ q * 2 ^ j)) := by ring
        _ ≤ _ := by gcongr
    exact_mod_cast this

theorem pr_wide_le (p : C.S → Prop) : pr (fun c : Wide C => p c.val) ≤ pr p + 1 / 2 ^ 256 := by
  have h1 := pr_through_le (β := Unit) (fun c : Wide C => (c.val : C.S))
    (pr_natCast_eq (by positivity)) fun x => p x.1
  rw [← pr_equiv (Equiv.prodPUnit _).symm, ← pr_equiv (Equiv.prodPUnit _).symm fun x : C.S × Unit => p x.1] at h1
  refine le_trans h1 ?_
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_prime.pos
  have h2 := wide_loss_le (C := C)
  have h3 : (C.n : ℝ) / 256 ^ Exec.Schnorr.wide C.toParams ≤ 1 / 2 ^ 256 := le_trans (by gcongr; linarith) h2
  rw [ZMod.card, add_mul, one_div_mul_cancel hn.ne', add_mul, one_mul]
  push_cast
  rw [one_div_mul_eq_div]
  exact add_le_add_right ((mul_le_of_le_one_right (by positivity) (pr_le_one _)).trans h3) _

/-- STATUS: For `q` from 5 to 256 and a challenge `e` from a uniform hash value, the chance is at most `2^9 / 2^q` on both curves that
`v e = ±r` modulo `n` for some `v > 0` and `r` from `2^192` or `2^261` on with `2^q r v ≤ n`, as at a quotient from `2^q` on in the first half of
Euclid's algorithm. `NistP.Vartime.Lattice.Share` ties this to the reduction of `NistP.Vartime.Lattice`. -/
theorem pr_largeQuotient_nist {q : ℕ} (h5 : 5 ≤ q) (hq : q ≤ 256) :
    pr (fun c : Wide P384 => LargeQuotient P384.n (c.val : P384.S).val 192 (2 ^ q)) ≤ 2 ^ 9 / 2 ^ q ∧
    pr (fun c : Wide P521 => LargeQuotient P521.n (c.val : P521.S).val 261 (2 ^ q)) ≤ 2 ^ 9 / 2 ^ q :=
  have key {C : Curve} {l : ℕ} (hJ : C.bits - q - l ≤ 255) :
      pr (fun c : Wide C => LargeQuotient C.n (c.val : C.S).val l (2 ^ q)) ≤ 2 ^ 9 / 2 ^ q := by
    refine (pr_wide_le fun e => LargeQuotient C.n e.val l (2 ^ q)).trans
      ((add_le_add_left (pr_largeQuotient l q) _).trans ?_)
    have : ((C.bits - q - l : ℕ) : ℝ) ≤ 255 := by exact_mod_cast hJ
    calc _ ≤ 2 * 255 / 2 ^ q + 1 / 2 ^ q := by gcongr; exact one_le_two
      _ ≤ (_ : ℝ) := by rw [← add_div]; gcongr; norm_num
  ⟨key (show 384 - q - 192 ≤ 255 by omega), key (show 521 - q - 261 ≤ 255 by omega)⟩

/-- A challenge of 300 bits has a first quotient of 84 bits. -/
example : LargeQuotient P384.n (2 ^ 300) 192 (2 ^ 31) :=
  ⟨1, 2 ^ 300, one_pos, by decide +kernel, by decide +kernel, .inl (by rw [one_mul])⟩

end NistP.Vartime
